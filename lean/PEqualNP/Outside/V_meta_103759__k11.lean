import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_103759__k11.Core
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
    let q := fld page 10 (i % 64)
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

end PEqualNP.Outside.V_meta_103759__k11.Core

namespace PEqualNP.Outside.V_meta_103759__k11.Data
open PEqualNP.Outside.V_meta_103759__k11.Core PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def emptyCut (_ : Nat) (_ : List Nat) : Bool := false

def sampleRows : List Nat := [15, 21, 23, 25, 27, 29, 31, 39, 41, 43, 45, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]

def pagesC00 : List Nat := []

def pagesC01 : List Nat := []

def pagesC02 : List Nat := [0x5e817bdc110000000000bd02f4383e00000000014195ca7f80000000000282ab98ff0000000000050457bdfa00000000000a08ae7bfc0000000000139ce08bf800000000002731c157f000000000004e53832fe000000000009c8707dfc0]

def pagesC03 : List Nat := [0x2621394e0fbf800000004a56631c1f7f0000000094a707de31fe00000001294d8c707dfc00000002529739f8fbf800000004a52e73d1f7f0000000094a5ce783efc00000001294b9cef018280000002529739c0f3f000000004a52e61bc060f800000094a5c6783efe00000001294b8cf07df800000002529719c0f3f800000004a52e32c1f7f0000000094a5c6383efe00000001294a8cb07dfc0000000252941978fff800000004a52832b1eff0000000094a4e6383efe0000000129498cf07dfc00000002529318f8fbf800000004a52631e9f7f0000000094a4c6383efe0000000129498c707df800000002529318e0f3f800000004a52631c197f0000000094a4c63830fe0000000129498c7055fc00000002529318e0a3f800000004a52630c1f7f0000000094a4c4383efe0000000129418c707dfc0000000252831860fbf800000004a42731c1f7f000000009484c6383efe000000012109ce707dfc00000002233294e0fbf800000004256631c1f7f0000000080c0a53e3ffe0000000101418c7a7ffc0,
0x28326b5def7e800000005064d6bb9eff00000000a0aaf7bf73fe0000000141539cef7bf40000000282a739dcf7f8000000050457bdfbfff000000009ce707dfc0ff1800000139cb9cf055fc00000002739731e0fbf800000004e72d6bc197f000000009ce5ac783efe0000000139cb18f07dfc0000000273941160fbf800000004e6383efe07fac0000009cc5ad783efe00000001398b58f07dfc00000002731631e0fbf800000004e6282ac1f7f000000009ca707dfc0ff98000001394b9cf07dfc00000002729731e0fbf800000004e52c63c1f7f000000009ca506583efe00000001318e0fba53fc00000002631a94e0fbf800000004c62d6be9f7f0000000098c5ad793efe00000001318b5af07df8000000026316b5de030600000004c62d6b81e7e0000000098c5ac3780c1f0000001318b4af07dfc00000002631695e0fbf000000004c62d2b81e7f0000000098c5a5583efe00000001318b4a707dfc0000000263149560fbf800000004c6282ae9fff0000000098c505553dfe000000013189ca707dfc0,
0x2f7bbd0e0fbf800000005ee77bdc157f00000000bdcef5383efe000000017b5def7065fc00000002f6bbd8e0fbf800000005ec77bdc1f7f00000000bd02f7b83eff18000001739de0307dd290000002e73b94e0fbf800000005ce6f69bc060f8000000b5aef0183ef1880000016b5dcc707dfc00000002d6b7b8de0307c0000005ad6e73c1e7e00000000b5adce7780c1e00000016b5b9cef018300000002d6b739de030500000005ad6e7381e7e00000000b5adce383efc000000016b5b9c6f0183e0000002d6b738de030780000005ad6e70bc060f8000000b5adcc3780c1f00000016b5b8ce079f800000002d6b718e0fbf000000005ad6e31bc060f8000000b5a5ce783efc000000016b4b9cef0183e0000002d69739de030780000005ad2e71bc060f8000000b5a1ce7780c1f00000016b0b9cef0183e0000002d2b739c0f3f000000005a56e3381e7f00000000b4a5ce783efc00000001694b9cef0183e0000002d29718e0fbf8000000058c77bdc1f7d00000000b18ee7b83efe000000014195ef7ed7fc0,
0x17bddef7045fc0]

def pagesC04 : List Nat := [0x4a5263139ce0fbf8000094a4c00e73c1f7f000012949800c6383efe00002528739def707dfc00004a50e73bde60fbf800009485ce77bdc1f7f00001290b9cef6383efe00002500318b5af07dfc00004a00529318e0fbf800009085ef77bdc1f7f0000121094a4c6383efe00002280294b9cf07dfc00004466d6bbdee0fbf800008840a52e73c1f7f000010c018c5ad783efe0000212b739def707dfc000042106316b5e0fbf8000080fca52631c1f7f0000101835aef7be3ffe0000203029498c707dfc00004050e73bdef4fff8000080a0a52631c1f7f00000000b5adce7780c1e00000016b5b9ce079f800000002d6b738de0307c0000005ad2e73bc060f80000009ce58c783efe00000001398b5af07dfc00000002729739e0fbf800000004c6383ed6b7f0000000098c5ad783efc00000001318b5af07de400000002631695e0fbf800000004a5383ece77f0000000094a5ce783efc00000001294b9cf07dd400000002529719e0fbf800000004a52631c1f7f0000000094a4c627c1fe0000000101f94a4c6383e,
0x4a52e61bdee0fbf8000094a5c80e73bc060f8001294b8cf07dfbffe00002529719def707dfc00004a52e33739e0fbf8000094a5ad6e73c1f7e00001294b5adc6783efe000025296a039cef0183e0004a52832bdef9fff8000094a4f02e73c1f7f000012949ce5ce783efe00002529318e0fbf81ffe0004a52631c1f7f03ffa00094a4c6383efe07fcc00129498c707dfc0ff88002529318e0fbf81feb0004a52631c1f7f03fd200094a4c6383efdfff0000129498c707de7ffe00002529318e0fbc7ffc00004a52631c1f75fff8000094a4c6383ee9fff0000129498c707dad6fe00002529318e0fb39dfc00004a52631c0060fbf8000094a4c637bdc1f7f0000129498c6f0183efe00002529318ca5307dfc00004a526318c660fbf8000094a4c6303cc1f7f0000129498c5ef783efe00002529318b9cf07dfc00004a5263172060fbf8000094a4c62d6bc1f7f0000129498c5a8183efe00002529318b18f07dfc00004a5263142160fbf8000094a4c62832c1f7f0000129498c505583efe000025293189f0707dfc0,
0x4c627396b5e0fbf8000098c1ad77bdc1f7f0000131835aef7983efe000026216b5def707dfc00004c42d6bbd4e0fbf8000095adce77bdc1f7f000012b4b9cef7b83efe0000252b739def707dfc00004a537bdc1f79cff8000094a5ee77bdc1f7f00001294b9cf07dfbffe00002529739e0fbf7dfc00004a52e73c1f7ef7f8000094a5ce783efc07f00001294b9cf07df80fdf8002529739e0fbc7ffc00004a52e73c1f6afbf8000094a5ce77bfc1f7f00001294b9cef7bd3efe00002529739def707dfc00004a52e73bdee0fbf0000094a5ce77bdc1e7f00001294b9cef7b832fe00002529739def7055fc00004a52e73bdee0a3f8000094a5ce77bcc1f7f00001294b9cef6383efe00002529739dea707dfc00004a52e73bc060fbfd200094a5ce7780c1f7f00001294b9cef01800c1f0002529739d8f707dfc00004a52e739ce60fbf8000094a5ce72bfc1f7f00001294b9ce52983efe00002529739ca0307dfc00004a52e7381e7efff8000094a5ce57bdc1f7f00001294b9c6f7b83efe00002529731def707dfc0,
0x4c62d6bc1f7efff8000098c5ad783efdf7f00001318b5af07dfbdfe000026316b5e0fbf01fc00004c62d6bc1f7e03f7e00098c5ad783ee9fff00001318b5af07d9befe000026316b5deff07dfc00004c62d6bbdef8fbf8000098c5ad77bdc1f7f00001318b5aef7b83efc000026316b5def7079fc00004c62d6bbdee0cbf8000098c5ad77bdc187f00001318b5aef7b82afe000026316b5def307dfc00004c62d6bbd8e0fbf8000098c5ad77a9c1f7f00001318b5aef0183eff880026316b5de0307dfc00004c62d6bbc0600307c00098c5ad753dc1f7f00001318b5ae73983efe000026316b5c6ff07dfc00004c62d6b8c660fbf8000098c5ad7180c1f7f00001318b5ae079fbffe000026316b5b9cf07df800004c62d6b7205e0307c00098c5ad57bdc1f7f00001318b5a6f7b83efe000026316b1def707dfc00004c62d61bdee0fbf8000098c5a80d6bbc060f8001318b4af07dfbffe00002631695def707dfc00004c62d2b739e0fbf8000098c5a56d6bc1f7f00001318a0aaf7bd7ffe000026313c0b5af07dfc0,
0x5064d6bbdef903f80000a0c9ad77bdf1fff0000141935aec7b7bdfe0000282a7b9def707dfc00005054e73bdefdfff80000a0a9ce77bdebfff0000141539cef7bd7efe0000282a739def7ad7fc00005054e73bdef503f80000a0a9ce77bde9fff0000141539cea7b7bdfe0000282a6b5def7ce7fc00005044f7bbdee0fbf80000a089ce77bdebfff0000141135aef7be7ffe000027bd6b5b9cf07dfc00004f62d6b739e0fbf800009ea5ad6e73c1f7f0000139cb9cf07dfc0ff580027396b5e0fbf81ff30004e72d6b739e0fbf800009ce58c77bdc1f7f0000139cb18def783efe00002739631b9cf07dfc00004e72c636b5e0fbf800009ce5064d6bc1f7f0000139ca0a9ce783efe000027316b5def707dfc00004e62d6b7b9e0fbf800009cc5ad6e73c1f7f00001398b501ad783efe00002729739def707dfc00004e52e737b5e0fbf800009ca5c80e73c1f7f00001394b5adce783efe000026736b5def707dfc00004ce2d6bbdee0fbf8000098cdad77bdc1f7f00001318def707dd6bfe000026317b5def707dfc0,
0x5ad2e73bdee0f3f80000b5a5ce7780c1f7ff40016b4b9cef0183efe00002d69739de02f7b83e0005ad2e71bdee0fbf80000b5a5ad6e73bc060f80016b439cef7b83efe00002d63bdee0fbcfffc00005ac6f7bbdee0fbf80000b58dee77bdc1f7f000016b1b9cef7b83efe00002d63739def7065fc00005ac6e73bd8e0fbf80000b58dc817bdc1f7f000016b139cef7b83efe00002d61739def707dfc00005a80e73bdee0abf80000b501ce77a9c1f7f000016a0398ef7b83efe00002d2b739def707dfc00005a56e73bdee0fbf00000b4adce703cfdfff00001695b9ce0797bdfe00002d2b719def707dfc00005a54e73bdee0fbf80000b4a5ce783efdeff00001694b9cef7b83efe00002c63bdee0fbefffc000058c6f7bbdee0fbf80000b18dee77bdc1f7f00001631bdaef7b83efe00002c637a05ef707dfc00005464d6bbdee0fbf80000a4a9ce77bdc1f7f000014193daef7b83efe00002832739def7ad7fc00005064d6bbdefdfff80000a0c9ad77bdf3fff0000141935aef7be7efe000028326b5def7ce7fc0,
0x5ad6e73b9ee0fbf80000b5adce703cfdfff000016b5b9ce079fbefe00002d6b739c0f3f7bfc00005ad6e7381e7e03f80000b5adce703cfc07efc0016b5b9ce07983efc00002d6b739c0f2f7bf800005ad6e7381e5e03000000b5adce57bdc1f7f000016b5b9caf7b800fe00002d6b7395ef307dfc00005ad6e71c1f7efff80000b5adce37bdc1f7f000016b5b9c6f7b83cfe00002d6b738de0307dffd0005ad6e71bc060fbf80000b5adce3780bdee0f80016b5b9c5ce7780c1f0002d6b7385ef707dfc00005ad6e63bdee0fbf80000b5adcc77bdc157f000016b5b98ef5383efe00002d6b7315ef707dfc00005ad6e61bdee0fbf80000b5adc817bdc197f000016b5b902f6383efe00002d6b719def707dfc00005ad6e33bdee0fbf00000b5adc6703cfdfff000016b5b8ce0797bdfe00002d6b7195ef707dfc00005ad6e31c1f7ef7f80000b5adc637bdc1f7f000016b539cef7b83efe00002d6a739def7001fc00005ad4e73bde60fbf80000b5a9ce57bdc1f7f000016b4b9cf07dfbffe00002d69739def707dfc0,
0x5ad6e73c1f7ef7f80000b5adce783efc07ff40016b5b9cf07df80fde8002d6b739e0f3f7ffc00005ad6e73c1e7ef7f80000b5adce77bdf1f7f000016b5b9cef7bd3efe00002d6b739def747dfc00005ad6e73bdee4fbf80000b5adce77bdc1f7f000016b5b9cef7b83efc00002d6b739def707df400005ad6e73bdee0f3f80000b5adce77bdc1d7f000016b5b9cef7b836fe00002d6b739def7065fc00005ad6e73bdee0c3f80000b5adce77bdc177f000016b5b9cef7b82afe00002d6b739def7051fc00005ad6e73bdee08bf80000b5adce77bcc1f7f000016b5b9cef79800fe00002d6b739dee707dfc00005ad6e73bd8e0fbf80000b5adce77b1c197f000016b5b9cef6183efe00002d6b739dea707dfc00005ad6e73bd4e0abf80000b5adce77a8c1f7f000016b5b9cef4383efe00002d6b739de0307dffd0005ad6e73bc060fbff8000b5adce7780c1f7fc40016b5b9cef0183eff48002d6b739de0307dfbd0005ad6e73bc060f3ffa000b5adce7780c1e7f000016b5b9cef0183cc1f0002d6b739de02f7b83c,
0xdef707dd6bf39ff000017bddef707dfc0ff18002f73bdee0fbf81feb0005ed77bdc1f7f03fe6000b9cf07dd6bfdeff00001739def707df6bfe00002e73bdee0fbadffc00005ce77bdc1f75aff80000b9cef7b83ee94ff00001739def7055d7ffe00002e73bdee0abad7fc00005ce77a9c1f75fff80000b9cea537bdc1f7f00001739bdeef7b82afe00002e737bddea707dfc00005ce6f6bbdee0fbf80000b9cded37bdc1f7f00001731def707dd7ffe00002e637bddef707dfc00005cc6f6bbdee0fbf80000b5bdce77bdc1f7f000016b5e0fbce7fbdfe00002d6bbdee0fbee7fc00005ad77bdc1f79dff80000b5aef7b83ef39ff000016b5def707de31fe00002d6bbdee0cbcfffc00005ad77bdc1979cff80000b5aef6383ef3fff000016b5d8c6f7b83efe00002d6b7bddef7065fc00005ad6f7bbd8e0fbf80000b5adee77bdc1f7f000016b5bdc6f7b83efe00002d6b73bdef707dfc0]

def pagesC05 : List Nat := [0x4c63294bdee0fbf8000098c5ce7294c1f7f00001318b5af07dfbffe000026316b5e0fbcfffc00004c62d6bbdee0fbf8000098c5ad7780c1f7f00001318b5ae31983efe000026316b5b9cf07dfc00004c62d6b72060fbf8000098c58c6d6bc1f7f00001318a109ad783efe000026313e0b5aef7bfc00004c627c16b5b9cff8000094a63197bdc1f7f00001294b9cf07dfbffe00002529739e0fbafffc00004a52e73bdee0fbf8000094a5ce7780c1f7f00001294b9ce52983efe000025296b5c63307dfc00004a52d6b739e0fbf8000094a5a80e73c1f7f00001294b18dce783efe0000252942139cf07dfc00004a527c1739def7f8000094a4f82d6b739ff0000129498c6f7b83efe00002529318b9cf07dfc00004a526316b5e0fbf800009085ad6e73c1f7f0000101fb9ce5297bdc1f000203f6b5c632f7b83e000407ed6b739def707c00080fd084d6b739e0f800101f9f05ad6e73bde800203f318b5aef7b83e000407e6316b5b9cf07c00080fca52e73bdee0f800101f94a5ad6e73c1f000000129498c707dfc0,
0x5ad77bdc1f79cff80000b5aef7b83ece77f000016b5c632f7b83efe00002d6b7b9def707dfc00005ad6e73c1f7ef7f80000b5adce783ed6b7f000016b5b9cf07d9cefe00002d6b739def707dfc00005ad6e73bdee0fbf00000b5adce77bdc1f79000016b5b9cef7b83eea00002d6b739def7079fc00005ad6e73bdee0cbf80000b5adce77bdc157f000016b5b9cef7983efe00002d6b739dec707dfc00005ad6e73bd4e0fbf80000b5adce7780c1f7ff40016b5b9cec7b83efe00002d6b739d4f707dfc00005ad6e7381e7efff80000b5adce57bdc1f7f000016b5b9c6f7b83efe00002d6b731def707dfc00005ad6e33bdee0fbf80000b5a9ce77bdc1f7f000016b4b9cef7b83efe00002d63739def707dfc00005a56e73bdee0fbf80000b18def77bdc1f7f0000142139ce52983efe000028426b5c63307dfc00005084d6b739e0fbf80000a0c9ad77bdf3fff0000141539cef7bd7ffe000027c1739ca52f7bfc00004f82d6b8c65ef7f800009f05ad6e73bdeff000013e0a109ad6e73fe000027396b5b9cf07dfc0,
0x94a5ad6e7394a60fbf81294b501ce77bdc1f7f02529631b9cef7b83efe04a52842739def707dfc094a5064e73bdee0fbf81294a0a9ce77bdc1f7f025293e0b9cef7b83efe04a52631739def707dfc094a4c62d6bbdee0fbf8129498c5ad6e73c1f7f025006b5b9cef7b83efe04a00529739def707dfc09085ad6e73bdee0fbf8121098c5ad77bdc1f7f02421294b9cef7b83efe04500d6b739def707dfc08841ad6e73bdee0fbf810c035adce77bdc1f7f021086b5b9cef7b83efe04080d6b739def707dfc080fdad6e73bdee0fbf8101f98c5ad77bdc1f7f0203f294b9cef7b83efe0407cd6b739def707dfc080f5ad6e73bdee0fbf81019b5adce77bdc1f7f020306b5b9cef7b83efe040606316b5def707dfc080adad6e73bdee0fbf8101435adce77bdc1f7f02028294b9cef7b83efe04028d6b739def707dfc08031ad6e73bdee0fbf8100135adce77bdc1f7f020016b5b9cef7b83efe0000318c94a5ef707dfc00005ce77bdc1f75aff80000b9cef7b83ed6b7f00001739ca52f7b83efe00002e737b5def707dfc0,
0x98c5ad77bdc0060fbf81318b5aef017bdc1f7f026316b5ca52f7b83efe04c62d6b8c65ef707dfc098c5ad703cbdee0fbf81318b5adef77bdc1f7f026316b5b9cf07dfbffe04c62d6b739def707dfc098c5ad6e73bc060fbf81318b5adce718cc1f7f026316b5b902f7b83efe04c62d406b5def707dfc098c58c6d6bbdee0fbf81318a109ad77bdc1f7f0263141935aef7b83efe04c6282a6b5def707dfc098c4f82d6bbdee0fbf8130035adce77bdc1f7f02600318b5aef7b83efe04a82d6b739def707dfc094a5ce77bdc1f7f03ffd294b9cef7b83efe07ff6529739def707dfc0ff9ca52e73bdee0fbf81feb94a5ce77bdc1f7f03fd3294b9cef7b83efdfff02529739def707de7ffe04a52e73bdee0fbafffc094a5ce77bdc1f74fff81294b9cef7b83ed6b7f02529739def700183efe04a52e73bc05ef707dfc094a5ce7294bdee0fbf81294b9ce3197bdc1f7f02529739c0f2f7b83efe04a52e737bddef707dfc094a5c80e73bdee0fbf81294b5adce783efdfff025296b5b9cef7b83efe04a52d6b739de0307dfc0,
0xa1fdad6e73bdee0fbf8142135adce77bdc1f7f028406b5b9cef7b83efe05074d6b739def707dfc0a0c9ad77bdc1f79fff8141935adef77bdc1f7f028326b5b9cef7be7ffe05064d6b739def7afffc0a0c9ad6e73bdee0fbf8141935adce77bdc007f028326b5b9ce0797bdfe05064d6b7205ef707dfc0a0a9ce77bdc1f75fff8141539cdef77bdc1f7f0282a6b5b9cef7be7ffe05054d6b739def7afffc0a0a9ad6e73bdee0fbf8141535adce77bdc007f0282a6b5b9ce0797bdfe05054d40739def707dfc0a089ad6e73bdee0fbf8140135adce77bdc1f7f028006b5b9cef7b83efe04ffed6b739def707dfc09f05ad6e73bdee0fbf813e035adce77bdc1f7f027816b5b9cef7b83efe04e72d6b739def707dfc09ce5ad6e737bde0fbf81320b5adce77bdc1f7f026316b5def707dfc0fff4c62d6bbdee0fbf81ffd98c5ad77bdc1f7f03fe7318b5aef7b83efe07fc66316b5def707dfc0ff5cc62d6bbdee0fbf7ffc098c5ad77bdc1f79fff81318b5aef7b83ef1fff026316b5def707dd7ffe04c62d6bbdee0fb39dfc0,
0xb5adce6f73bdee0fbf816b5b9cded77bdc1f7f02d6b739bd02f7b83efe05ad6e7373fdef707dfc0b5adce6e7bbdee0fbf816b5b9caf7b83efe07ffad6b73939cef7b83efe05ad6e71bdee0fbf81ffdb5adce2e73bdee0fbf816b5b98ef7b83efe07faed6b731b9cef7b83efe05ad6e40bdee0fbf81ff3b5adc80e73bdee0fbf816b5b901ce7780bdee0fad6b719def707dfbffe05ad6e33739def707dfc0b5adafee73bdee0fbf816b5b5edce77bdc1f7f02d6a739def707dfc0fff5ad4d6b739def707dfc0b5a5ce77bdc1f7f03ffb6b4b5adce77bdc1f7f02d63739def707dfc0ff9dac6d6b739def707dfc0b501ce77bdc1f7f03fd76a035adee77bdc1f7f02d406b5b9cef7b83efe05a80d6b739de02f7b83eb4adce77bdc1f7efff81695b5adce77bdc1f7f02c736b5b9cef7b83efe058d6d6b739def707dfc0b18dce77bdc1f75fff81631b9cdef77bdc1f7f02c636b5def707de7ffe058c6d6b7bddef707dfc0b18dad6e73bdee0fbf81631b5adc817bdc1f7f02c636a039cef7b83efe05880d6b739def707dfc0,
0xb5adce77bdc157f03fd76b5b9cef7b82ac1f7f02d6b739def7001fc0fff5ad6e73bdee00307dfc0b5adce77bdbfee0fbf816b5b9cef7b7d5c1f7f02d6b739def6f9b83efe05ad6e73bdedeff07dfc0b5adce77bcc1f7f03ffd6b5b9cef797bdc1f7f02d6b739dec707dfc0ff9dad6e73bd8def707dfc0b5adce77a9c1f7f03fd76b5b9cef537bdc1f7f02d6b739de0307dfc0ffedad6e73bc05ef707dffdb5adce7780bdee0fbf816b5b9cef017bdc0060fad6b739d8f6f7b83efe05ad6e73a9edef707dfc0b5adce739cbdee0fbf816b5b9ce57f7bdc1f7f02d6b739ca52f7b83efe05ad6e739405ef707dfc0b5adce71bfbdee0fbf816b5b9ce3197bdc1f7f02d6b739c602f7b83efe05ad6e738425ef707dfc0b5adce703cc1f7efff816b5b9ce0797bdfdfff02d6b739c0f2f7b83efe05ad6e7381e5ef7001fc0b5adce703cbc060fbf816b5b9ce0297bdc1f7f02d6b739c032f7b83efe05ad6e738005ef707dfc0b5adce6ff3bdee0fbf816b5b9cdfd77bdc1f7f02d6b739bf0ef7b83efe05ad6e737bddef707dfc0,
0xb5adce77bdc1f7f03fe76b5b9cef7b83efe07fcad6b739def707dfc0ff8dad6e73bdee0fbf81febb5adce77bdc1f7f03fd56b5b9cef7b83efe07fa6d6b739def707dfc0ff1dad6e73bdee0fbf81fd4b5adce77bdc1f7f03f996b5b9cef7b83efe07f0ad6b739def707dfc0fe0dad6e73bdee0fbf7ffc0b5adce77bdc1f7efbf816b5b9cef7b83efdeff02d6b739def707df80fe05ad6e73bdee0fbf01fbfb5adce77bdc1f7dfff816b5b9cef7b83ef7bff02d6b739def707de7ffe05ad6e73bdee0fbcfdfc0b5adce77bdc1f79cff816b5b9cef7b83ef207f02d6b739def707de3ffe05ad6e73bdee0fbbdffc0b5adce77bdc1f75fff816b5b9cef7b83eebf7f02d6b739def707dd6bfe05ad6e73bdee0fba81fc0b5adce77bdc1f74fff816b5b9cef7b83ee3fff02d6b739def707dad6fe05ad6e73bdee0fb57dfc0b5adce77bdc1f673bf816b5b9cef7b83ecdf7f02d6b739def707d87efe05ad6e73bdee0fb07ffc0b5adce77bdc1e7f03ffb6b5b9cef7b83cc1f7f02d6b739def7065fc0ff9dad6e73bdee0cb07dfc0,
0x5ce77bdc1f75fff81febb9cef7b800c1f75aff81739bdeef7b83efe07faee40739bdaef7b83efe05ad77bdc1f79fff81ff3b5aef7b800c1f79cff816b5bdeef7b83efe07fced6b739e0fbf7ffc0ffedad6e73c0060fbf7bfc0b5adce77bdc1f7f03ffd6b5b9cef7b83efe07ff6d6b739def707dfc0ffe5ad6e73bdee0fbf81ffb]

def pagesC06 : List Nat := [0x5ad6e73bdee0fbf81ffeb5adce77bdc1f7f03ffb6b5b9cef7b83efe07fced6b739def707dfc0ff5dad6e73bdee0fbf7ffc0b5adce77bdc1f79fff816b5b9cef7b83eebfff02d6b739def700183efe05ad6e73bc05ef707dfc0b5adce7294bdee0fbf816b5b9ce3197bdc1f7f02d6b739c0f2f7b83efe05ad6e737bddef707dfc0b5adc80e73bdee0fbf816a035adce77bdc1f7f02c636b5b9cef7b83efe05084d6b739def707dfc0a0c9ad6e73bdee0fbf8141535adce77bdc1f7f027c16b5b9cef7b83efe04c62d6b739def707dfc094a5ad6e73bdee0fbf8101fb5adce77bdc1f7f00001739ca52f7b83efe00002d6b8c65ef707dfc00005ad6e73bdee0fbf80000a109ad6e73c1f7f000013e0b5adce77bdfe000026316b5def707dfc00004c62d6b739e0fbf8000094a5ce77bdc1f7f00001294b5adce783efe0000203f6b5b9cef7b83e]

def pagesC07 : List Nat := [0x2d6b739def707dfc0]

def hashC00 : List Nat := []
def hashC01 : List Nat := []
def hashC02 : List Nat := [0xa0040901c0600c000000000800000000000002000000040000500000000000000000000]
def hashC03 : List Nat := [0x430006100c001180c0000013c310843c1400500000000421e40000045024001883517c380c812178300981000000000000580008c3f1ac5c00000000000000010400000000b029000000000000037,
0x380000001000000f81e0a83d094780ec711cc1a00000000001b00013400124180000000000000000006d06c080e80000000034000005700000194600b80000000000000000000069198000640002806,
0x151d0481c0000080014800190001bc4705c0000000000000002d1640014c000003916004000000bc000000000000000000001d0000000036000001b8760000018c0000024100751585107c4b0a027,
0x44000ac1c04c5b0d0000004e0000b0005a000000000000033000071c8001a8000000000000000000004a000001a0140000000000110000000019c0000022000001dc5d000001544c00000150200000f]
def hashC04 : List Nat := [0x14300000000000a8000004a000000008e000004940000000000000000000069358000dc0010000000004400000000000000000000000418f8194643a40000000000000000000000000000000023c3b,
0x124000005054047c1b2c0001dccd000670000000000000db00000001290651700000000005341c41c000f40000000000002f8004d810000000011c000000000054c9400000000ef00074,
0x3240000132224601500000000000000e80000000001482f48c2ac9f1fc59000ea00000000000004400000428e810c00000000000000145189353806f0006d1a0004d000000002f000000000980000000,
0x18d600000015c0012c00000000000000000050000c818108000009e000f500000000710d80000082000000d00055c00000004ec002cc0000000000c80000030c00000000000000000000000000000000,
0x12a0013c000b4228311d52002079000000005c1380d00000001620380000000000000000008439000b10000028400448950240000000000fc00000000003ccfb00000000291ec00000d700048,
0x12c2b8004a000184074055e3c40000000000000000000000408ac0011d0004f48cba00000000000540020c0050930000cf000a8000000054c00000000000000011c00000000010b3f8004b40000000,
0xe0004605009000000ce0000026400000000000046d1a000000006c07c000000000000000000002345800510000007816cfd0004c0000000000000000000000000000723440000000000003c0cb,
0x1d8000000000154000af0003f00000000000000000000000000000000000000ff16841134000000055413000003b40000000000bf0011e00006000000000f00000000002e400001093505f,
0x15f24800544000000043c0000000570fa0000029000000004e40044400000550007c0000b40c00000000009600000000000002d26c000008032800000000014a45400000aa3b12e00000,
0x1240000000240040000c0000000126484000002c144000000001400000003640000000000d300000000e1000002700000093000004380000000414000010d0bc000000000000000000000000000,
0xdf53cf409c000000021c002c825000002205300000001143dc30000001cd58330c42d402000000f1133b93f0006b0000000000000000000049ce6078c205c00000000000000000000000000000000,
0x13e068da000a9000000a000000000000005800000000009a5192f4ac2e048000000000000000001b800000000000038c00000ad000000011904485000bb000841f8000013300163000000ac0000000,
0xe72614b0000000097000e5000002888b21800000004e0004c4f200000540000000a000000000300000000dd001560005211800000000005e000000000000000354000000000035000000015d56c00,
0x100000000000000147001520cc00294a30000000000000004e93d000000000000161000000007d4dcc5000f600000075220000031cc12445600000000001740000045000000000000000000002d800,
0x14e00000000e22dd0452400000005640000000000de0000000000000003600000000000000010827400000003000000000000000002000000160004308d1a8eb000660000031800000a00000000000,
0xf91c000000000000029c00000001e8002e00000000000002980000000000000015a00000000000000000000000d2088d000000000000003e0000000000370000008139000]
def hashC05 : List Nat := [0x3344d000a70006400000000003300000000000fb10000018000013e00000000ed0000003800000004a8fc230800000000000000003f4e90000000018000000000000000000fa40000000000000000000,
0x10d188ae000000004c320000000000000000000000000117000002ac1b000000003c00000000e23b0f51b40000000000000000000000120000000000000000000000000000448d10f8001fc00,
0x40c00464005200008000000001c400000000000000000000b04e87000000000000000036c5f2b40000000000000000049000000000012f454001f8000000000000114000000000027000000000000118,
0x10141ce6000000001f00000000000011d000c943cd20000000076000000000000000000004300000000000004887a04000000c64440000000374004a0000b80000000000002d000338001cc0000000,
0xb8095441950e3c0d30a40d00c6e0000000000000000000000068000662d4b7000000000000000001324811f364c318c0f000a50c89f000000000000000000000000035c00000000c4da1a80000000,
0x8e1040000106000000d9353414d4e000000000000000000000000000000000000000000000000000e100000000000000000141000000000038c000000000000000094283a160000000000000,
0x2a48200000470ef224c21e45e000000006b000000001c0000000000000000000000000000a200098000002d80005c38000000000000000000863d81300000154000000000000000002502f,
0x5145800001400008100000000004dcf2000000014b1808400000078000009700000000000000011c0000000000e80005b00000410f722c2b000000002a2ec00000e40cc00,
0x2800000000051ec000014349d0b0ec9d0b45c1513900000000000008f0000000000000000000028419020b300000000000000000000000000000000000000004d8001480002800000004c44302c00,
0x13c00001424b40000000000000fc000000000085000c5420003e40000000000000008d00000000df32d452686900000000000013b000000000052800030000000014c00000000000000000,
0x4d05d00000000001f400000de0013f088070009e000040000015c000012e000000511a19c0000000000002547c244000006c42400000000000000035000002800000000000000000000000000c4,
0xd548c0000000000bf000002a0564940000000000002e84a000000005910800000d820c0000000068000000000000000000000041400000aa0000000000240740440031d300b0004080000000000eb,
0x5000000000240000000000290dc000001d4000004e270440000000000000f1380b92f8010000039c34000ea000003fc12000c00000200000000000540033c00000000004600021000ee4ac3d,
0x450a326c0000000000003d0ca394a651c00000000000000113124000003700000000000000000000000160000000000000004a46100110000004cc001c80046c00,
0x51800000880c0003e0390000000000000f32f000000000000049800000000000000000000000004b0011e0000021c0052477304000000000000000000000008c6f000930000000000350260009200096,
0x121358004f05a26400000b100000000000000000000000000014c0000000000000ac000b20001d3f88a4f400000004b00000000000001e0bd2bc0000000]
def hashC06 : List Nat := [0x3c0001c0b0840500000048000000008000000000380900000000000001c0000000800054000000000400000000000005c000001006800000030000000000000000281600000000040000000000,
0x1d0001f0000004c0000000034000640000000000000000000000020000000000000030000000000000000000001e06c0000000000060440000000060000001400000]
def hashC07 : List Nat := [0x400]

def cachedPagesC0 : List Nat := [0x34d34d34d34003f000fff000c6534d34d34d34003f00003f000c6134d34d34d34003f000000000c6034d34d34d34000000003f000c4130c30c30c300000000000000c002cb2cb2cb2c0fc0fc0fff000ad52cb2cb2cb2c0fc0fc003f000ad128a28a28a280fc000003f000a812cb2cb2cb2c0000fc0fff000a552cb2cb2cb2c0000fc003f000a512cb2cb2cb2c0000fc0000000a502cb2cb2cb2c000000003f000a4128a28a28a280000000000000a0024924924924000000003f00084110410410413f00000000000050014514514514003f000fff00046510410410410003f0000000004200820820820bf0000000000003000c30c30c30c0000fc0fff000255082082082080000fc0000000210000000000000fc000000000008004104104104003fffffff00007d04104104104003fffffc000007c04104104104003ffff03f00007904104104104003f000fff00006504104104104003f000000000060041041041040000fc0fff000055041041041040000fc000000005000000000000003f03f000000028000000000000000fff000000018000000000000000000fc000000400000000000000000003f000001,
0x6db6db6db6c0000fc0fff040a556db6db6db6c0000fc0fc0040a546db6db6db6c0000fc003f040a51659659659640fff000fff0408e5659659659640fc0fc0fff0408d5659659659640fc0000fff0408c5618618618600fc000000004088055555555554003f000fc00404644d34d34d34c0000fc0fc0040254451451451440fffffffff0400fd410410410400fc0000fc0040084410410410400fc000000004008045145145144003ffc0fc004007445145145144003f000fc0040064451451451440000fc0fc0040054451451451440000000fc0040044410410410400000000fc00400044104104104000000000000400003cf3cf3cf3fffffffffff000ffd38e38e38e3bffc000003f000f8138e38e38e3bffc0000000000f803cf3cf3cf3ff03ffff03f000f793cf3cf3cf3ff03f00003f000f613cf3cf3cf3ff000fc003f000f5138e38e38e3bf00000003f000f013cf3cf3cf3c003ffc003f000e713cf3cf3cf3c003f00003f000e613cf3cf3cf3c0000fc003f000e513cf3cf3cf3c000000003f000e4134d34d34d340fff000fff000ce534d34d34d340fff00003f000ce130c30c30c300fc000003f000c81,
0x7df7df7df7c0ffffc0fff040ef57df7df7df7c0fff000fff040ee57df7df7df7c0fff00003f040ee17df7df7df7c0fc0fc0fff040ed57df7df7df7c0fc0fc003f040ed17df7df7df7c0fc0000fff040ec579e79e79e780fc0000000040e8075d75d75d740fffffffff040cfd75d75d75d740ffffc0fff040cf575d75d75d740fff03ffff040ced75d75d75d740fff000fff040ce575d75d75d740fff000fc0040ce475d75d75d740fff00003f040ce175d75d75d740fff000000040ce075d75d75d740fc0000fff040cc575d75d75d740fc0000fc0040cc475d75d75d740fc000003f040cc171c71c71c700fc0000000040c8075d75d75d74003f000fff040c6575d75d75d74003f000fc0040c6475d75d75d74003f00003f040c616db6db6db6c0fffffffff040afd6db6db6db6c0ffffc0fff040af56db6db6db6c0fc0ffffff040add6db6db6db6c0fc0fc0fff040ad56db6db6db6c0fc0fc0fc0040ad46db6db6db6c0fc0fc003f040ad16db6db6db6c0fc0fc0000040ad06db6db6db6c0fc0000fff040ac56db6db6db6c0fc0000fc0040ac46db6db6db6c0fc000003f040ac169a69a69a680fc0000000040a80,
0xbefbefbefbff03fffffff100f7dbefbefbefbff03ffff03f100f79befbefbefbff03ffff000100f78befbefbefbff03ffc003f100f71befbefbefbff03f00003f100f61befbefbefbff03f000000100f60befbefbefbff000fc003f100f51befbefbefbff000fc0000100f50befbefbefbff00000003f100f41baebaebaebbf000000000100f00befbefbefbc003ffff03f100e79befbefbefbc003f00003f100e61befbefbefbc0000fc003f100e51b6db6db6db4003ffff03f100c79b6db6db6db4003f00003f100c61aebaebaebac003ffff03f100a79aebaebaebac0000fc003f100a519a69a69a69bf03ffff00010073896596596597f03fffffff10057d92492492493f03f03f00010052892492492493f0000000001005008e38e38e38ff03fffffff10037d8a28a28a28bf000fff0001003188a28a28a28bf00000000010030082082082083f00003f00010010886186186184003ffff00010007882082082080003f03f000100028820820820800000fff0001000188208208208000000000001000007df7df7df7fffff000fff040fe57df7df7df7fffc0fc0fff040fd579e79e79e7bffc0000fff040f85,
0xefbefbefbefffc0ffffff140bddefbefbefbec0fffffffff140afdefbefbefbec0fffffffc0140afcefbefbefbec0fc0ffffff140addefbefbefbec0fc0fc0fff140ad5ebaebaebae80fc0000000140a80efbefbefbec003fffffff140a7defbefbefbec003fffffc0140a7cefbefbefbec0000fc003f140a51e79e79e79e40fffffffff1408fdd34d34d34d3ffff03ffc01405acd75d75d75d7f03fffffc014057cd75d75d75d4003fffffc014047ccb2cb2cb2cbffc0ffffc014039ccf3cf3cf3cff03fffffc014037ccf3cf3cf3cc003fffffc014027cc71c71c71c40fffffffc01400fcc71c71c71c4003fffffff14007dc71c71c71c4003fffffc014007cc71c71c71c4003ffff000140078c71c71c71c4003ffc0fc0140074c71c71c71c4003f03ffc014006cc71c71c71c4003f000fc0140064c71c71c71c4003f000000140060c71c71c71c40000ffffc014005cc71c71c71c40000fc0fc0140054c71c71c71c40000fc0000140050c71c71c71c40000000fc0140044c30c30c30c00000000000140000befbefbefbffffffff03f100ff9baebaebaebbffff03f03f100fa9baebaebaebbffc0fff03f100f99,
0xffffffffffffffffff03f140ff9ffffffffffffffffff000140ff8ffffffffffffffffc0fff140ff5fffffffffffffff000fff140fe5fffffffffffffff000fc0140fe4fffffffffffffff00003f140fe1fffffffffffffc0fc0fff140fd5fffffffffffffc0fc0fc0140fd4fffffffffffffc0fc003f140fd1fffffffffffffc0000fff140fc5fbefbefbefbffff03f000140fa8fbefbefbefbffc0fff000140f98fbefbefbefbffc0000fc0140f84fbefbefbefbffc000003f140f81fbefbefbefbffc0000000140f80ffffffffffff03fffffff140f7dffffffffffff03fffffc0140f7cffffffffffff03ffff03f140f79fbefbefbefbf000000000140f00ffffffffffc0fffffffff140efdffffffffffc0fff000fff140ee5ffffffffffc0fc0fc0fff140ed5fbefbefbef80fc0000000140e80f7df7df7df7ffff03ffff140dedf7df7df7df40fffffffff140cfdf7df7df7df40fffffffc0140cfcf7df7df7df40fff03ffff140cedf7df7df7df40fff000fff140ce5f3cf3cf3cf00fc0000000140c80f7df7df7df4003fffffff140c7df7df7df7df4003fffffc0140c7cf7df7df7df4003f00003f140c61,
0xfffffffffffffffffffc0140ffc]

def C0 : Certificate :=
  ⟨[0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 20], 1314368, [264917, 265445, 1052537, 1310844, 1314688], [(0, 6), (0, 9), (0, 10), (0, 11), (0, 18), (0, 20), (2, 6), (2, 9), (2, 10), (2, 11), (2, 18), (2, 20), (3, 6), (3, 9), (3, 10), (3, 11), (3, 18), (3, 20), (4, 6), (4, 9), (4, 10), (4, 11), (4, 18), (4, 20), (5, 6), (5, 9), (5, 10), (5, 11), (5, 18), (5, 20), (7, 6), (7, 9), (7, 10), (7, 11), (7, 18), (7, 20), (8, 6), (8, 9), (8, 10), (8, 11), (8, 18), (8, 20)],
    [0, 0, 10, 121, 355, 333, 33, 1], [pagesC00, pagesC01, pagesC02, pagesC03, pagesC04, pagesC05, pagesC06, pagesC07], 79, 13, 1314813, false, [1, 1, 32, 256, 1024, 1024, 128, 2], [hashC00, hashC01, hashC02, hashC03, hashC04, hashC05, hashC06, hashC07], 24, 42, 193, cachedPagesC0⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC00 : ∀ j, 0 ≤ j → j < 24 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC024 : ∀ j, 24 ≤ j → j < 48 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC048 : ∀ j, 48 ≤ j → j < 72 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC072 : ∀ j, 72 ≤ j → j < 96 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC096 : ∀ j, 96 ≤ j → j < 120 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC0120 : ∀ j, 120 ≤ j → j < 144 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC0144 : ∀ j, 144 ≤ j → j < 168 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC0168 : ∀ j, 168 ≤ j → j < 192 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC0192 : ∀ j, 192 ≤ j → j < 193 → cacheTest C0 j = true :=
  span_ok (by decide +kernel : span (cacheTest C0) 1 192 = true)

theorem cachedOKC0 (i : Nat) (hi : i < C0.cacheCount) : cacheTest C0 i = true :=
  (range_split (range_split (range_split (range_split cacheProofC00 cacheProofC024) (range_split cacheProofC048 cacheProofC072)) (range_split (range_split cacheProofC096 cacheProofC0120) (range_split cacheProofC0144 cacheProofC0168))) cacheProofC0192) i (Nat.zero_le i) hi

def pagesC10 : List Nat := []

def pagesC11 : List Nat := []

def pagesC12 : List Nat := [0x2ed6d0031ffc000000000000172b4841affe0000000000000b20b695c7ff0000000000000580535aebff80000000000002ad65c039ffc00000000000010412f2bcffe0]

def pagesC13 : List Nat := [0xab5fb00a400c7ff00000000055acb9f7fe073ff8000000002a57eedc10e37f0280000000152bf76e08712f81c00000000a95fb26b6bd07c0c0000000054afd935a1c63ea8000000002a57ec9ad0031ff400000000152bf64d4871bfaa000000000a95fb2696bd07c0e0000000054afd925a0063ff8000000002a57ec82d0031ffc00000000152bf64148018ffe000000000a95fb209400c7ff00000000054afd80521c6ffb8000000002a57ec0290c37ffc00000000152bf6014841affe000000000a95fb00a420c7ff00000000054afd8052104bff8000000002a540c9ad0e31f0000000000152a064d68700f81800000000a950326b400c7f800000000054a8193521c6fe00000000002a540c9a50e01f0380000000152a064c0871bf81400000000a950326043897c0e0000000054a81905a0063ff8000000002a540c0290e37f9800000000152a06014841affe0000000008209795ffc0e7ff0000000004104b8073caffff80000000020824e57f0031ffc00000000104126014d2bfffe00000000082092b5ff00e7ff000000000410494affdf83e070000000020824a57fe039ffc000000001041252bfe01cffe0000000008209295ff00c7ff000000000410494aff8053ff80000000020824a541cf81f03800000001041252a0e01cffe0,
0x5dbdb5eefeaf3ff8000000002ededaf77f039ffc00000000176f6871bfabcffe000000000bb5b438dfc0e7ff0000000005cad21c6ff37bff8000000002c9adaf77f579ffc00000000164d6d6baf81cffe000000000b26b695c7f8ffff0000000005935a1c6fcaf3ff8000000002c9aced7f0031ffc00000000164168018d2bfffe000000000b20b3b5fc00c7ff000000000580521c6f5affff8000000002c0290835ad7fffc000000001601472bf841affe0]

def pagesC14 : List Nat := [0xa950326b438dd6a07c0e000054a81935a1c6ea073ff800002a540c9ad0e31f039ffc0000152a064d68712f81cffe00000a950326b43807c0e7ffd800054a81935a146fe073ff800002a540c9ad0835f039ffc0000152a064d68018ff1fffe00000a950326a438dfc0e7ff0000054a81934a1c6fe073ff800002a540c9810e37f039ffec000152a06416871bf81cffe00000a950300a438dfe6f7ff00000491594afe1c6fe073ff80000248aca5410e37f039ffc00001245252bf871bf81cffe000008955b26b438dfc0e7ff0000041049dbff5effe073ff8000020824e57f0e37f039ffc00001041264d6d2bff81cffe0000082092b5ff3effc0e7ff00000410494affdfffe073ff8000020824a57fcfbff039ffc00001041252bfe7dbf81cffe000008209295ff3eb7c0e7ff00000410494aff9f03e073ff8000020824a57fce3ff039ffc00001041252bfe4def81cffe000008209295ff00e7c0e7ff00000410494aff80739f7fff8000020824a57f0e37c039ffc00001041252bf64d6e01cffe000008209295fb00a400c7ff00000410494a839f7fe073ff8000000002ededaf77f039ffc00000000176f6871bfabcffe000000000b26b6bddfd5e7ff00000000054afd905a0063ff8000000002a57ec0290835ffc000000001041252bfe01cffe0,
0xa95db26b438dfc0c7ff0000054aed935a1c03e073ff800002a576c9a50e37f039ffc0000152b864d6871bf81cffe00000a95b3b7fc38dfc0e7ff0000054ad9dbda1c6fe073ff800002a56cc9ad0e37f039ffc0000152b664d6871bf814ffe00000a95b326b43897c0e7ff0000054ad993021c6fe073ff800002a568c9ad0e37f039ffc0000152b264d6871bf81cffe00000a956b26b438dfc0e7ff0000054aa5935a1c6fe073ff800002a54ec9ad0e37f039ffc0000152a464d6871bf81cffe00000a951b26b438dfc0e7ff0000054a81dbdb5eefe073ff800002a540eded0e37f579ffc0000152a076f6871bf81cffe00000a9503b7b438dd6a07c0e000054a81d35a1c6fe073ff800002a540cdad0e37f039ffc0000152a064d6d7bbfabcffe00000a950326b6bddfc0e7ff0000054a81935b5c6fe073ff800002a540c9ad8f37f039ffc0000152a064d6ad40d7bbf81c0000a950326b438dfd5e7ff0000054a81935a1c6fe873ff800002a540c9ad0e37f139ffc0000152a064d6871bf81cffe00000a950326b438dfc0e7f80000054a81935a1c6fe073f3000002a540c9ad0e37f031ffc0000152a064d6871bf814ffe00000a950326b438dfc007ffe000054a81935a1c6f9f03e0700002a540c9ad0e37c039ffc0000152a064d6871bad40fabc,
0xa95fb26a438dfc0e7ff0000054afd93521c6fe003ff800002a57ec9a90e31f039ffc0000152bf64d2d7bff81cffe00000a95fb269438dfc0e7ff0000054afd934a1c6fe063ff800002a57ec9a50e01f039ffc0000152bf64d0871bf81cffe00000a95fb260438dfc0a7ff0000054afd93021c4be073ff800002a57ec92d0e37f039ffc0000152bf6454871bf81cffe00000a95fb20b438dfc0e7ff0000054afd905a0063fc7fff800002a57ec82d0031f039ffc0000152bf64168018871bffe00000a95fb20b326b400c7ff0000054afd90521c6fe073ff800002a57ec8250e37f039ffc0000152bf6014871bfeffffe00000a95fb00a438dfe6f7ff0000054afd80521c6ff373ff800002a57ec0290e37f9adffc0000152bf6014871bfcc0ffe00000a95fb00a438dfe0f7ff0000054afd80521c6f937bff800002a57ec0290835f9bdffc0000152bf6014841af81cffe00000a95fb00a420d438dfff0000054afd8051935a106bff800002a57cc9ad0e37f039ffc0000152bc64d6871bfabfffe00000a95e326b438dfd5e7ff0000054af1935a1c6fe073ff800002a578c9ad0e37f001ffc0000152bc64d68718f81cffe00000a95e326a438dfc0e7ff0000054aed935b5effe073ff800002a576c9adaf77f039ffc0000152bb64d6871bf81cffe0,
0xa95fb26b438dfc1e7ff0000054afd935a1c6fe077ff800002a57ec9ad0e37f039ffe0000152bf64d6871bf81cffe00000a95fb26b438dfc0e7fd0000054afd935a1c6fe073fb800002a57ec9ad0e37f031ffc0000152bf64d6871bf814ffe00000a95fb26b438dfc087ff0000054afd935a1c6fdf83e0700002a57ec9ad0e37e039ffc0000152bf64d6871be814ffe00000a95fb26b438df00e7ff0000054afd935a1c6f8063ff800002a57ec9ad0e37c029ffc0000152bf64d6871ba81cffe00000a95fb26b438dd40c7ff0000054afd935a1c6be073ff800002a57ec9ad0e31f57fffc0000152bf64d68718f81cffe00000a95fb26b438c7c007ff0000054afd935a1c4be073ff800002a57ec9ad0e25f029ffc0000152bf64d68710f81cffe00000a95fb26b43807c0c7ff0000054afd935a186fe073ff800002a57ec9ad0a37f039ffc0000152bf64d68518f81cffe00000a95fb26b42897c0e7ff0000054afd935a106be073ff800002a57ec9ad0831f039ffc0000152bf64d68412f81cffe00000a95fb26b400c7fdffff0000054afd935a0063fc7fff800002a57ec9ad0031fe39ffc0000152bf64d68018ff1bffe00000a95fb26b400c7f807ff0000054afd935a0063f07bff800002a57ec9ad0031ce3fffc0000152bf64d4871bfabfffe0,
0xb26b3950438dfc0e7ff0000059059dafe1c6fe073ff800002c028edff0e37f57fffc00001601472bf871bfcdeffe00000b00a326b438de95ffff0000055afd935a1c6fe073ff800002ad7ec9ad0031f039ffc0000156bf6014871bf81cffe00000ab59326b438dfc0e7ff0000055a81935a1c6fe073ff800002a57f0e37c9adf039ffc0000152bf76ff871bf814ffe00000a95fbb7fc3897c0e7ff0000054afddbdb5eefe073ff800002a57eeded0e37f579ffc0000152bf76f6871bf81cffe00000a95fbb70438dfc0e7ffb000054afdd3da1c6fe073ff800002a57ee9ad0e37f039ffc0000152bf66f7871bf81cffe00000a95fb36b438dfc0e7ff0000054afd93da1c6fe073ff800002a57ec9af0e37f039ffc0000152bf64d6e71bf81cffe00000a95fb26b6bdffc0c7ff0000054afd935b5eefeaf3ff800002a57ec9adaf77f039ffc0000152bf64d6d7a0f81cfffb0000a95fb26b6b8dfc0e7ff0000054afd935b1e6fe073ff800002a57ec9ad2e77f039ffc0000152bf64d687bbf81cffe00000a95fb26b439dfc0e7ff0000054afd935a1c6ff073ff800002a57ec9ad0e37f579ffc0000152bf64d6871bfaa0fffc0000a95fb26b438dfd1efff0000054afd935a1c6fe873ff800002a57ec9ad0e37f179ffc0000152bf64d6871bf89cffe0,
0x176f6871bf81cfabfffe00000bb7b438dfc0e7d5e7ff000005dbda1c6f5effe073ff800002eded0e37af77f039ffc0000164d6d7bbf81cfabfffe00000b26b6bddfc0e7d5e7ff000005935a1c6fcaffe073ff800002c9ad0e37c039e57fffc0000164d6871bd7bffabcffe00000b26b438debddfd5e7ff000005935a1c6f5affe073ff800002c9ad0e37a57ff039ffc0000164d6871bd2b8f81cffe00000b26b438de9507c0e7ff000005935a106b5affe073ff800002c9ad0031af7ff57fffc0000164d68018d2bfff1fffe00000b26b3b7febddfc0e7ff0000059359dbfe1c6feaf3ff800002c9acededaf77f039ffc0000164d676f6871bfabcffe00000b26b3b5fc38dfc0e7ff0000059359cafe1c6fe073ff800002c9ace57f00310e37ffc0000164d672b4871bf81cffe0]

def pagesC15 : List Nat := [0xa95fb26b438dd6affc0e000054afd935a1c63e073ff800002a57ec9ad0e25f039ffc0000152bf64d6841af81cffe00000a95fb26b400c7f8ffff0000054afd9359e393e073ff800002a57ec9acedc10e37f038000152bf64d4871bf81cffe00000a95fb269438dfc0e7ff0000054afd905a1c6fe073ff800002a57ec0290e37f9bdffc0000152bc64d6871bf81cffe00000a95db26b438dfc0e7ff0000054ad9935a1c6fe073ff800002a5410e373653f039ffc0000152a076f6871bf81cffe00000a950326b6bddfc0e7ff0000054a81935a1c6feaf3ff800002a540c9ad0e37f039ffc0000152a064d6871bad40f81c0000a950326b3c727c0e7ff0000054a814afe1c6e6ca7e0700002a540a57eeded0e37f038000152a052bf64d6d7bbf81c0000a950295fb26b438dfd5e000054a814afd935a1c6fe0700002a540a57ec9acf1c9f038000107e364d6871bad40ffe0000083f1a95fc38dcd94fff0000041f8d4afd935a1c6fff8000020fc6a57ec9acf1c9ffc0000107e352a064d6871bffe0000083f1a950295fb26b438d8000410494aff9f7fe073ff800002003ec9ad0e375a81f0380001001f52bf871b9b29f81c0000800fa95fb26b438dfc0e00004007d4afd9359e393e0700002003ea540c9ad0e37f0380001001f07e352bf64d6871b,
0x810da95fb26b6bdffc0e7ff04086d4afd935a1c6fe073ff820436a57ec9ad0e01f039ffc1021b52a064d6871bf81cffe08100295fb26b438dfc0e7ff0408014a81935a1c6fe073ff8201c0a57ec9ad0e37f039ffc1001f52bf64d6871bf81cffe0800fa950326b438dfc0e7ff0400714afd935a1c6fe073ff820036a57ec9ad0e37f039ffc1001852bf64d6871bf81cffe0800b295fb26b438dfc0e7ff0400494afd935a1c6fe073ff820020a57ec9ad0e37f039ffc1000952bf64d6871bf81cffe08002295fb26b438dfc0e7ff04000d4afd935a1c6fe073ff8000030e3736535a81f039ffc0000164d6871bd2bff81cffe00000b26b438dd6affc0e7ff000005935a1c6eb503e073ff800002c9acf1c95a81f039ffc0000164d672bf871bf81cffe00000ab5fb26b438dfc0e7ff0000054afe1c6e6ca7e073ff800002a57ef1c93653f039ffc0000152bf76f6871bf81cffe00000a95fb26b6bddfc0e7ff0000054afd935a1c6feaf3ff800002a57ec9ad0e37f039fff0000152bf64d6871bf81cfff20000a95fb26b438dfc0e7ff0000054afd935a1c6fe073fc000002a57ec9ad0e37f039f540000152bf64d6871bf818ffe00000a95fb26b438dfc0a7ff0000054afd935a1c6f9f03e0700002a57ec9ad0e37c039ffc0000152bf64d6871bd7a0f81c,
0xa80e295fb26b438dfc0e7ff0540714afd935a1c6fe003ff82a038a540c9ad0e37f039ffc1500052bf64d6871bf81cffe0a8002950326b438dfc0e7ff0512594afd935a1c6fe073ff82853ea57ec9ad0e37f039ffc1409652bf76ff871bf81cffe0a04b295fb26b438dfc0e7ff0502594afd93021c6fe073ff82812ca540c9ad0e37f039ffc1408052bf64d6871bf81cffe0a0402950326b438dfc0e7ff0500514afd935a1c6fe073ff825080a57ec9ad0e37f039ffc1244052bf64d6871bf81cffe08c10295fb26b438dfc0e7ff0448a54afd935a1c6fe073ff820ffea57ec9ad0e37f039ffc107e352bf64d6871bf81cffe083f1a950326b438dfc0e7ff041f814afd935a1c6fe073ff820e06a57ec9ad0e37f039ffc1061b52bf64d6871bf81cffe082a0295fb26b438dfc0e7ff0413094afd935a1c6fe073ff820824ad7ec9ad0e37f039ffc1041252bf871be7dff81cffe08209295fbb7fc38dfc0e7ff0410494afd935b9f7fe073ff820824a57ec9adaf7ff039ffc1041252bf64d6871bf81cffe08209295fb26b43807c0e7ff0410494afd935a0063e073ff820824a57ec9810e37f039ffc1041252bf6014871bf81cffe082092950326b438dfc0e7ff0410014afd935a1c6fe073ff820642a57ec9ad0e37f039ffc102a352bf64d6871bf81cffe0,
0xa95fb00a3260438dfc0e7ff054afd8001935a1c6fe073ff82a57eaffec9ad0e37f039ffc152bf56bf64d6871bf81cffe0a95e326b438dfc0e7ff07ffe54af14afd935a1c6fe073ff82a576c9ad0e37f039ffc1fff752bb52bf64d6871bf81cffe0a95b326b438dfc0e7ff07ffb54ad94afd935a1c6fe073ff82a540c9ad0e37f039ffc1fff952a064d6871bf81cffe0fffba950326b438dfc0e7ff07ffb54a81935a1c6fe073fc7fff82a540c9ad0e37f039f9bdffc152a064d6871bf81cfabfffe0a950326b438dfc0e7d5e7ff054a81935a1c6fe003e073ff82a540c9ad0e37cfbff039ffc152a064d6871bd7bff81cffe0a950326b438debddfc0e7ff054a81935a1c6eb57fe073ff82a540c9ad0e375a81f039ffc152a064d6871b9b29f81cffe0a950326b4380438dfc0e7ff054a81935a00621c6fe073ff82a540c9acf1c90e37f039ffc152a064d676ff871bf81cffe0a950326b3b7b438dfc0e7ff054a819301935a1c6fe073ff82a540c028c9ad0e37f039ffc152a052bf76f6871bf81cffe0a950295fb26b6bddfc0e7ff054a814afd935a1c6feaf3ff82a540a57ec9ad0e37f039ffc152a052bf64d6871bad40f81ca90fa95fb26b438dfc0e7ff0542914afd935a1c6fe073ff82a13ca57ec9ad0e37f039ffc1501c52bf64d6871bfabfffe0,
0xa95fb26b400c6bdffc0e7ff054afd935a00621c6ffc7fff82a57ec9ad00310e37f57fffc152bf64d68018871bf81cffe0a95fb26b400c438dfc007ff054afd935a00621c03e073ff82a57ec9ad00010e37f039ffc152bf64d67fe7871bf81cffe0a95fb26b3e7b438dfc0e7ff054afd9359ebfe1c6fe073ff82a57ec9acf1ff0e37f039ffc152bf64d678e4871bf81cffe0a95fb26b3c70438dfc0e7ff054afd9359e0121c6fe073ff82a57ec9acedff0e37f039ffc152bf64d676f6871bf81cffe0a95fb26b3b70438dfc0e7ff054afd9359d37a1c6fe073ff82a57ec9ace57f0e37f039ffc152bf64d6701c871bf81cffe0a95fb26b33fbc38dfc0e7ff054afd93599b7e1c6fe073ff82a57ec9acc9bf0e37f039ffc152bf64d4871bf81cffe0fffca95fb26a326b438dfc0e7ff054afd934a1c6fe073ff83ffeea57ec9a4c9ad0e37f039ffc152bf64c0871bf81cffe0fff6a95fb260326b438dfc0e7ff054afd905a1c6fe073fc7fff82a57ec82cc9ad0e37f039ffc152bf60c464d6871bf81cffe0a95fb04b326b438dfc0e7ff054afd80521c6fe073f37bff82a57ec028edff0e37f039ffc152bf601464d6871bfcdeffe0a95fb00a326b438dfd5ffff054afd8051935a1c6fe073ff82a57ec028c9ad0e37f001ffc152bf601464d68018871bffe0,
0xa95fb26b438df3e07c0e7ff054afd935a1c6f9c7fe073ff82a57ec9ad0e37c9bdf039ffc152bf64d6871be01cf81cffe0a95fb26b438df00e73effff054afd935a1c6f6effe073ff82a57ec9ad0e37af7ff039ffc152bf64d6871bd7bbf81cffe0a95fb26b438debd07c0e7ff054afd935a1c6f5c7fe073ff82a57ec9ad0e37a57ff039ffc152bf64d6871bd01cf81cffe0a95fb26b438de3cffc0e7ff054afd935a1c6efda7e073ff82a57ec9ad0e375fc7f039ffc152bf64d6871baf5bf81cffe0a95fb26b438dd6affc0e7ff054afd935a1c6eb503e073ff82a57ec9ad0e375001f039ffc152bf64d6871b9febf81cffe0a95fb26b438dcf9dfc0e7ff054afd935a1c6e6cffe073ff82a57ec9ad0e373653f039ffc152bf64d6871b9b20f81cffe0a95fb26b438dcc047c0e7ff054afd935a1c6e2403e073ff82a57ec9ad0e370ff7f039ffc152bf64d6871b871ff81cffe0a95fb26b438c7c0e7ff07ffe54afd935a1c621c6fe073ff82a57ec9ad0e25f039ffc1ffed52bf64d68712871bf81cffe0a95fb26b43807c0e7ff07ffdd4afd935a1c021c6fe073ff82a57ec9ad0a010e37f039ffc152bf64d6841af81cfcdeffe0a95fb26b420d438dfc0e7ff054afd935a0c261c6fe073ff82a57ec9ad04370e37f039ffc152bf64d68018f81cff1fffe0,
0xa95fb26b438dfc0e7ff07ffb54afd935a1c6fe073ff83ffd2a57ec9ad0e37f039ffc1ffe552bf64d6871bf81cffe0ffe9a95fb26b438dfc0e7ff07ff254afd935a1c6fe073ff83ff8ea57ec9ad0e37f039ffbfffc152bf64d6871bf81cffbfffe0a95fb26b438dfc0e7f8ffff054afd935a1c6fe073fc73ff82a57ec9ad0e37f039fe37ffc152bf64d6871bf81cff00ffe0a95fb26b438dfc0e7f7ffff054afd935a1c6fe073f793ff82a57ec9ad0e37f039fab9ffc152bf64d6871bf81cfcdeffe0a95fb26b438dfc0e7e6e7ff054afd935a1c6fe073f35bff82a57ec9ad0e37f039f981ffc152bf64d6871bf81cfc1effe0a95fb26b438dfc0e7df6fff054afd935a1c6fe073ecf7ff82a57ec9ad0e37f039f57fffc152bf64d6871bf81cfabcffe0a95fb26b438dfc0e7d507ff054afd935a1c6fe073e87fff82a57ec9ad0e37f039f1f9ffc152bf64d6871bf81cf89effe0a95fb26b438dfc0e7c0ffff054afd935a1c6fe063ff83ffeea57ec9ad0e37f031f039ffc152bf64d6871bf814ffe0fff6a95fb26b438dfc0a7c0e7ff054afd935a1c6fe003ff83fff2a57ec9ad0e37f001f039ffc152bf64d6871bf7fff81cffe0a95fb26b438df6eb7c0e7ff054afd935a1c6f9f7fe073ff82a57ec9ad0e37cfb7f039ffc152bf64d6871be7d6f81cffe0,
0xb26b438debdffc0e7d5ffff05935a00621c6f4affe073ff82c9acedff0e37f039f57fffc164d676ff871bd7bff81cffe0b00a326b395fc38dfc0e7ff054afddbfe1c6fe073ff83ffdaa57ec9adaf7ff039ffc1fff752bf64d6871bfabfffe0fffca95fb26b438dfc0e7ff07fff54afd935a1c6fe073ff83fff2a57ec9ad0e37f039ffc1fff752bf64d6871bf81cffe0fff8]

def pagesC16 : List Nat := [0xa95fb26b438dfc0e7ff07ffe54afd935a1c6fe073ff83ffeea57ec9ad0e37f039ffc1ffed52bf64d6871bf81cff1fffe0a95fb26b438dfc0e7e6f7ff054afd935a1c6fe073eaffff82a57ec9ad0e37f001f039ffc152bf64d6871be7dff81cffe0a95fb26b438debdffc0e7ff054afd935a1c6eb503e073ff82a57ec9ad0e373653f039ffc152bf64d68700871bf81cffe0a95fb26b400c438dfc0e7ff054afd9359e3921c6fe073ff82a57ec9acedff0e37f039ffc152bf64c064d6871bf81cffe0a95fb00a326b438dfc0e7ff054a814afd935a1c6fe073ff82a038a57ec9ad0e37f039ffc1409652bf64d6871bf81cffe083f1a95fb26b438dfc0e7ff0410494afd935a1c6fe073ff820436a57ec9ad0e37f039ffc1001f52bf64d6871bf81cffe00000b26b438dd6a07c0e7ff0000054afe1c6e6ca7e073ff800002a57ec9ad0e37f039ffc0000152bf64d678e4f81cffe00000a950326b438dfc0e7ff0000054a814afd935a1c6fe07000020fc6a57ec9ad0e37ffc00001001f52bf64d6871bf81c]

def pagesC17 : List Nat := [0x152bf64d6871bf81cffe0]

def hashC10 : List Nat := []
def hashC11 : List Nat := []
def hashC12 : List Nat := [0x40001402000000000000c00018000100000000]
def hashC13 : List Nat := [0x4c08090000000000037000000001d00000088160d8210540d000200001b014000c400000010000000000000000000f0001f000000c0290700008c100000000000000000a00602c000302700026,
0x2c0600a010000b400000000d0000a819000000000005c0e0bc000002500c1e00000000000002b06800000000442e000000cc000d4000c81400000000000000004809000070080000000]
def hashC14 : List Nat := [0x2dc000008200000374000000000021000002b05500000000000e80006000120000000000000000000880000000000000806231c78150be1bc3220400000800003b0000800084000000002e0000e03ccd,
0x2a41e180530bc6a1cce100000000003080000000000002d44e000e028c1c044b91a4000004a030310000000089134000000000000000000009d01487000000005f254000003d00000000710004b00051,
0xad29c090a0000000035caa2584f2601f000002cc0030c4719c0d11000004650000031400000680007f1dc001680000016054d00b479000000003700000000de318b42bc91214631b02b0e042,
0x304a500000000563383932c6b1985c0901711410118021b400000000000028000000a2098002909e1b81a000750000001cc90000034cb82687a06c520104c000ab0000000000000000000033c00000a1,
0xd9000940000000000000000c0002b800000bd0000000000000000000000000000000000000000000000002a0000000000000000000000000050002f0db00000000d8000a60000023400000430007c,
0x8e184000002307429000000000b20cc02c45d000c40480000000000000008c27c000000300000000d600000000cc1400027000000002407e3680024c88000000000000000000001d0000000000000,
0x2800264d1100003280000000000000000004c723700026c2c10406000350008a000000000000000000861d85e000252c08b1ec000000000000000000000023c00000002d8a816c70190580000032000,
0x2fc0009c0000000124d5000000000000000000001f4970000000000000360000000000000002c80000000350340f83c00000000001640000000000d20000037c3f000920cc0006400000bb2e85700000]
def hashC15 : List Nat := [0x3ec000010a000000005110000000000000000000000000000000000000000000032c6713021000004500000000000c71f056000000000000000000000000002400,
0x8000005d1287a33082000002b837000ee00400000ea00000000000003f00000000000000006c162f4002ec0015c000009f00103000000000000000000000000000000000000000000000000001781c,
0x26c000005004c0000000000000003e0000000000000603f45b00038000da0000033400148000012144c000011500000000000000000000000b6260490000000074000000012040000000000000006099,
0x3ac4e00000000001100000000000000c80000000000000e4000001a00000000000008700000000001fc00424d41f8661644800000000ba11c0000000000bc10400000000000000000000000000000000,
0x4000190e0014000007d000003c4000d00000000000000002e000000880000000000002cc0030c00214000000000000444c900000000002580000000000000000000000290d82a000000760000036c00,
0x3a4be420000940000028000c601c0000073000d51c80000000000f0240003443d000002542b00000000001709c000004180000000000360000000000000a00811c1dc0000000,
0xb0a90000000000000860000000000404e1489190000027400000003386e000000000000000000000008c000f50ec93098dc001243e11f37c4f2c4e3000002d40000000228001b41e1600000000,
0xef00000000040000000000000000000000061000170000000000000000000046cc43740025c00000ac0000039800000000000037800134bf,
0x1d4452480000078000000000000000000d0194d7000000000000000000000005f00000000b9000000000000000000000000000000000000000000062000ff00000250290000000000000000011605000,
0x230000033c00000003880000000000000000000000034000000020000364350000000000000f904800000d2000000000000000000000c00c00000000003a00000000000190000029400000ad00069,
0x1540010c003b400054000000000000000000000041c0000000000003d82f000000000029c0000000000000000009000000000009e20c0000000000000000000000308000c40028c00000912100e07c00,
0x31400000001c00000000000000010d298002051a394003d000000000000030000000000000000110000000000002800000002c8000002d32000000f2000001e400000ab00000000003906f,
0x2e02a00054000ca00000304000010b234a2000000010f000000010e0000000000000001b00000003000fc1a00000000000000000000000000000180034c000000822c330000009c00000e700000,
0xfe00000000000003a000000005a108000000000000000000000012c000000000071000000000000000000002849a03c0000000000000011d000002d000358af00000000000000000000,
0x14c00000003e8000000000000000000f00011800000001a8002dc00000000000000117000001ad0c00000000000006348c7b000002380000000000f300000,
0x224000011800000000002c0aa3b00b000000000047800000000000000000000000008800000415020008f001043dc0004400000000000000000000000001d00112]
def hashC16 : List Nat := [0x5000150500e000000340000007000000301e000180001f06816008010000000000000000000404c000741c03c0b020000001b00c12080060280905c0000011000000000004000000000001900000]
def hashC17 : List Nat := [0x1]

def cachedPagesC1 : List Nat := [0x40a05028140a0502000000001ff000010001408040201008040207fc01ff00000000028200028944a25128944a200007fc01ffff800888150a25128944a2512880001ff00003fe0022204428140a05028140a000007fc0000000008880004422110884422117fc0000000000000181000170b85c2e170b85c0000003fe00ffffc454098542a150a8542a150000000ff80001ff1110220f87c3e1f0f87c3e00fffffffffffffc0fc1d83c1e0f0783c1e0f003ffff00003ffff03f0060f0783c1e0f0783c00ffffc0000000000fc00030180c06030180c003fe0000003ffff0380060c86432190c864320000003fe00ffffc0c0198201008040201008003ffff00000000002a0000a05028140a0502800007fc0000ff800098010221108844221108800000000003fe0002004408040201008040200000000000000000080000140a05028140a05003fe000000001ff019002070381c0e070381c00000000000ffffc0540181209048241209048000000ff803ffff010066040201008040201000000000000000000400000c06030180c060300001ff00000000000700000804020100804020000003ffffffffc0001d80201008040201008000000ffffc000000007000804020100804020000003fe00ffffc0001980201008040201008000000ff80000000000600080402010080402000000001ffff800000150020100804020100800000000003fe00000044008040201008040200000000000000000001000000000000000000000000ff80001ff0000220000000000000000000000001ff00000000040000000000000000000000000003ffff000006,
0x68b45a2d168b45a200000000000ff80188011188c46231188c46200001ff007fc000060601062b158ac562b158a000000001ffff80181015182c160b0582c1608000000007fc00006000506030180c0603018000000000000000018000017ebf5fafd7ebf5f803fffffffffffff53f0765fafd7ebf5fafd7e0000003ffffffffd4d41d97ebf5fafd7ebf5f800000000003fe005350445f2f97cbe5f2f97c00000000000000014d40015eaf57abd5eaf578000000fffffffff51507657abd5eaf57abd5e0000003ffffff8014541d15eaf57abd5eaf578000000ffffc000051507057abd5eaf57abd5e0000003fe00ffffd4541995eaf57abd5eaf578000000ff800000051506057abd5eaf57abd5e000000001ffff8014541515eaf57abd5eaf578000000007fc000051505057abd5eaf57abd5e00000000000ff8014541115cae572b95cae570000000ffffc01ff515032572b95cae572b95c0000003fe00007fd4540895cae572b95cae570000000007ffffff515016572b95cae572b95c000000001ff000014540415cae572b95cae57000000000003ffff515006572b95cae572b95c000000000000000145400152a954aa552a9548000000fffffffff510076532994ca6532994c000000001ff000014140414aa552a954aa5528000000ffffffe0050407450a8542a150a85420000003ffff000014001c140a05028140a05000000000000000005000004aa552a954aa552a000000001ffff8010901511a8d46a351a8d468000000fffffffff41407642a150a8542a150a000000001ffff8010101510884422110884420000000000000000404000,
0x73b9dcee773b9dcfff007ffffffffffde1c1d9cce673399cce6737fc01ff007fc000078701073399cce673399cdff007fc000000001e1c001c0e070381c0e0707fc0000007fc00007800107fbfdfeff7fbfdfe00007ffffffffffdcdc1d9feff7fbfdfeff7f80001ff007fffe007370547f3f9fcfe7f3f9fc00007fc000000001cdc001feff7fbfdfeff7f8000000fffffffff7350767fbfdfeff7fbfdfe000000001ffff801cd4151eef77bbddeef77b80001ff007fffe007270547abd5eaf57abd5ea00007ffffffff801c981d1eaf57abd5eaf57a80001ff007fffe0072605477bbddeef77bbdde0000003ffffffffdc541d9deef77bbddeef778000000007fc0000715050773b9dcee773b9dc0000000000000001c54001c2e170b85c2e1708000000ffffc00007000706fb7dbedf6fb7dbe00ffffc01ffffffd8fc159bedf6fb7dbedf6f80001ff007ffffff6370566eb75badd6eb75ba00007ffffffffffd8d81d9badd6eb75badd6e80001ff007fffe006360546bb5daed76bb5dae00007fc01ffff80189c151aad56ab55aad56a80001fffffffffff6260766ab55aad56ab55aa00007fc01ffffffd898159aad56ab55aad56a80001ff007fffe006260546ab55aad56ab55aa00007fc01ff00001898141aad56ab55aad56a80001ff00003fe006260446ab55aad56ab55aa00007fc000000001898101a8d46a351a8d46a00001ff0000000006260006ab55aad56ab55aa000000001ffff801890151a2d168b45a2d16880001ff007fc000062205068b45a2d168b45a2000000001ffff801880151a2d168b45a2d1688000000007fc0000620050,
0x9dcee773b9dcee77ffff803fe00ffffe6e419a572b95cae572b95ffffe00fffffffff999076954aa552a954aa55ffff803fe00007fe66408a552a954aa552a957fffe000000000009990009048241209048241ff00003fe0000002600082773b9dcee773b9d803fe00ff803ffff9390668040201008040201ffff8000000000022200023f1f8fc7e3f1f8f803ffffff803ffff83f0668fc7e3f1f8fc7e3e00ff803fe00ffffe0f419a371b8dc6e371b8d803fe00ff803ffff8390668cc6633198cc663200ff803ffffffffe0e01da33198cc6633198c803fe00ff803ffff8380668cc6633198cc663200ff803fe00ff8020e019233198cc6633198c803fe00ff80000008380608cc6633198cc663200ff8000000ff8020e011233198cc6633198c803fe000000000008380408c46231188c4623000ff8000000000020e000233198cc6633198c8000000ff803ffff83006688c46231188c462200ff803fe00ffffe0a019a231188c46231188803fe00ff800000082806088c46231188c462200ff8000000ff8020a0112211088442211088003fe0000000000082800088c46231188c46220000003fe00ff802080192231188c462311888000000ff800000082006088c46231188c462200000000000ff802080112110884422110884003fe00ff80001ff81802284c26130984c26120000003fe00ffffe04019a030180c060301808000000ff800000080006080402010080402000000000000000002000001fcfe7f3f9fcfe7f7ffffff007ffffff7bf0167bbddeef77bbddefff007fc01ffff801e9c151deef77bbddeef77ffc01fffffffffff797076,
0xeef77bbddeef77ba00ffffc01ffff8038f8153b9dcee773b9dcee003ffff000000000e3e000ecf67b3d9ecf67b200ff803fffffffff8e01dbb3d9ecf67b3d9ec803fe00ff803ffffe38066eaf57abd5eaf57aa00007ffffffff8038981d3abd5eaf57abd5ea80001ff007fffe00e26054e0f0783c1e0f07820000003ffff000038001c383c1e0f0783c1e08000000ff8000000e00060e0f0783c1e0f0782000000001ff000038001435fafd7ebf5fafd7ffffe00fffffffffd9d076dfeff7fbfdfeff7e00ff803fffffffff4f41db7fbfdfeff7fbfdf803fe00ff803ffffd3d066df6fb7dbedf6fb7c00ff8000000000034f400373b9dcee773b9dc803fe00fffffffffd38076dcee773b9dcee77200ff803fe00fffff4e019b7fbfdfeff7fbfdf8000000fffffffffd35076dfeff7fbfdfeff7e0000003fe00ff8034d41935fafd7ebf5fafd78000000fffffffffd15076d7ebf5fafd7ebf5e0000003fe00000034541835daed76bb5daed70000000000000000d15000d0e8743a1d0e87420000003ffff000034001c33b9dcee773b9dce803fe00fffffffffc3c076cee773b9dcee773a00ff803fe00fffff0f019af57abd5eaf57abd7ffffffff80001ffbbb022af57abd5eaf57abdffffffc0000ffffeafc01ab359acd66b359acfffffffff803ffffaba066a8d46a351a8d46a3fffffffffffffffeaa81daa150a8542a150a87ffffff000000000aaa000a0d068341a0d0683ff00003ffff00002a001c28341a0d068341a0ffc0000ff8000000a80060a05028140a050281ff00000000000002a000027d3e9f4fa7d3e9f7ffffffff803ffff9bf026,
0xfa7d3e9f4fa7d3e9ff007fc000000003e98003e3f1f8fc7e3f1f8ffc0000ffffffe00fa0074f8fc7e3f1f8fc7e3ff00003ffff00003e801c3ddeef77bbddeef77ffffffffffc01fff9f032f5fafd7ebf5fafd7ffff803ffff007ffe641cbdfeff7fbfdfeff7ffc0000ffffffffff95076f7fbfdfeff7fbfdfff00003ffff00003e541c3ddeef77bbddeef77fc0000000000000f95000f5fafd7ebf5fafd7ff00003ffff007ffe441cbd3e9f4fa7d3e9f4ffc0000ffffffffff90076f4fa7d3e9f4fa7d3ff00003ffff00003e401c3cfe7f3f9fcfe7f3ffc01ffffffc0000f87070f3f9fcfe7f3f9fcfff00003ffff00003e141c3cbe5f2f97cbe5f2ffc0000ffffffe00f84074f2f97cbe5f2f97cbff00003ffff00003e101c3c7e3f1f8fc7e3f1ffc0000ffffc0000f81070f0f87c3e1f0f87c3ff00003fffffffffe001dbc3e1f0f87c3e1f0ffc0000ffffc01fff80072f0f87c3e1f0f87c3ff00003ffff00003e001c3c3e1f0f87c3e1f0ffc0000ff8000000f80060f0f87c3e1f0f87c3ff0000001ff00003e00143c3e1f0f87c3e1f0ffc0000000000000f80040f0783c1e0f0783c1ff00000000000003e00003fffffffffffffff803ffffffffffffff3f076ff7fbfdfeff7fbfc00ffffc000000003cfc003dfeff7fbfdfeff78000000ffffffffff15076f7fbfdfeff7fbfde0000003ffff00003c541c3c3e1f0f87c3e1f08000000ffffc0000f00070eaf57abd5eaf57abffffffc01ffff803ab815383c1e0f0783c1e0ffc0000007fc0000e80050eef77bbddeef77ba00ffffffffffffff8f81dbbbddeef77bbddee803ffffff803ffffe3e066,
0xfffffffffffffffffffffffffffff803efc1d3ffffffffffffffffffffffffffc0000fbf070ffffffffffffffffffffffffe00fffffefc19bffffffffffffffffffffffff8000000fbf060ffffffffffffffffffffffc01ffff803efc153ffffffffffffffffffffff007fc0000fbf050ffffffffffffffffffffffc0000ff803efc113ffffffffffffffffffffff000000000fbf040ff7fbfdfeff7fbfdffffffffe00007ffefc08bfdfeff7fbfdfeff7ffffff007fc0000fbf010ff7fbfdfeff7fbfdffffffc0000fffffefc01bfdfeff7fbfdfeff7ffffff000000000fbf000feff7fbfdfeff7fbffffffffffffffffef81dbfffffffffffffffffffe00ffffffffffbd076ff7fbfdfeff7fbfdffff800000000003ef4003f3f9fcfe7f3f9fcffffe00ffffffffffb8076fcfe7f3f9fcfe7f3ffff803ffff00003ee01c3f3f9fcfe7f3f9fcffffe00ff803fffffb8066fc7e3f1f8fc7e3f1ffff800000000003ee0003fffffffffffffffffc01ffffffffffffb7076ff7fbfdfeff7fbfdff007fc000000003edc003edf6fb7dbedf6fb7ffffff007fc0000faf010f8fc7e3f1f8fc7e3fffffffffff00003ea81c3ebf5fafd7ebf5faffc01ffffffffe00fa6074fafd7ebf5fafd7ebff007ffffff00003e981c3ebf5fafd7ebf5faffc01ff007fffe00fa6054]

def C1 : Certificate :=
  ⟨[1, 2, 4, 5, 6, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23], 15945792, [5329014, 6447188, 8618086, 16253040, 16510976], [(1, 6), (1, 12), (1, 14), (1, 16), (1, 17), (1, 20), (1, 21), (1, 22), (1, 23), (2, 6), (2, 12), (2, 14), (2, 16), (2, 17), (2, 20), (2, 21), (2, 22), (2, 23), (4, 6), (4, 12), (4, 14), (4, 16), (4, 17), (4, 20), (4, 21), (4, 22), (4, 23), (5, 6), (5, 12), (5, 14), (5, 16), (5, 17), (5, 20), (5, 21), (5, 22), (5, 23), (13, 6), (13, 12), (13, 14), (13, 16), (13, 17), (13, 20), (13, 21), (13, 22), (13, 23), (15, 6), (15, 12), (15, 14), (15, 16), (15, 17), (15, 20), (15, 21), (15, 22), (15, 23), (19, 6), (19, 12), (19, 14), (19, 16), (19, 17), (19, 20), (19, 21), (19, 22), (19, 23)],
    [0, 0, 6, 55, 225, 292, 32, 1], [pagesC10, pagesC11, pagesC12, pagesC13, pagesC14, pagesC15, pagesC16, pagesC17], 97, 16, 16511094, false, [1, 1, 16, 128, 512, 1024, 64, 2], [hashC10, hashC11, hashC12, hashC13, hashC14, hashC15, hashC16, hashC17], 24, 63, 218, cachedPagesC1⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC10 : ∀ j, 0 ≤ j → j < 24 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC124 : ∀ j, 24 ≤ j → j < 48 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC148 : ∀ j, 48 ≤ j → j < 72 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC172 : ∀ j, 72 ≤ j → j < 96 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC196 : ∀ j, 96 ≤ j → j < 120 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC1120 : ∀ j, 120 ≤ j → j < 144 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC1144 : ∀ j, 144 ≤ j → j < 168 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC1168 : ∀ j, 168 ≤ j → j < 192 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC1192 : ∀ j, 192 ≤ j → j < 216 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofC1216 : ∀ j, 216 ≤ j → j < 218 → cacheTest C1 j = true :=
  span_ok (by decide +kernel : span (cacheTest C1) 2 216 = true)

theorem cachedOKC1 (i : Nat) (hi : i < C1.cacheCount) : cacheTest C1 i = true :=
  (range_split (range_split (range_split (range_split cacheProofC10 cacheProofC124) (range_split cacheProofC148 cacheProofC172)) (range_split (range_split cacheProofC196 cacheProofC1120) (range_split cacheProofC1144 cacheProofC1168))) (range_split cacheProofC1192 cacheProofC1216)) i (Nat.zero_le i) hi

def pagesParent0 : List Nat := []

def pagesParent1 : List Nat := []

def pagesParent2 : List Nat := [0x1575f80e00e71fff044000000000000000000000000000000abafc0700720fff83f00000000000000000000000000000055d41fb803907fffe00000000000000000000000000000002aea089effd01f01ef2000000000000000000000000000001575044f00e71ffff80000000000000000000000000000000aba822700738ffffc000000000000000000000000000000055d4113803987fffe00000000000000000000000000000002aea089c01ca3ffff0000000000000000000000000000000117504ee00e71ffff80]

def pagesParent3 : List Nat := [0xbbbfeaebe833700738ffffc00000000000000000000000005ddc1535f7f9f8039c7fffe00000000000000000000000002aebfffc01ce3ffe089ffff00000000000000000000000001575fffe00e41fff07effff80000000000000000000000000abafe2f00738fff83f7fffc000000000000000000000000055d7f17803987ffc1fbfffe00000000000000000000000002aebf8bc01ca3ffe0fdffff00000000000000000000000001575f80e7eef7f80f79fff044000000000000000000000000abafc073f77bfc07a0fff83f00000000000000000000000055d7e039fbb17e03de7ffc1f8000000000000000000000002aebf01c01ce3ffe0fdffff8a00000000000000000000000157507ee7eef7f80f41ffff80000000000000000000000000aba83f73f762fc07bcffffc000000000000000000000000055d41fb8039c7fffe03ffff14000000000000000000000002aea0fd0f19cfc01ca3ffff0000000000000000000000000157507e666ad5e00e61ffff80000000000000000000000000aba8227bff7bfc07bcffffc000000000000000000000000055d41139fbbdfe03de7fffe00000000000000000000000002aea089cfddcff01ef3ffff00000000000000000000000001575044e7eed5f80f79ffff80000000000000000000000000aba82273f7407c07bcffffc000000000000000000000000055d41139e3bdfe03de7fffe00000000000000000000000002aea089ccddebf01ef3ffff00000000000000000000000001575044e00e71fff07effff80000000000000000000000000aba822700738fc07bcffffc000000000000000000000000055d41138039c79fbbdffffe00000000000000000000000002aea0890f19cfc01ce3ffff00000000000000000000000001575044666ad5e00e71ffff80000000000000000000000000aba822300528c00630ffffc000000000000000000000000055d41115d7f178039c7fffe00000000000000000000000002aabf00aea089cfdd01f01ef2000000000000000000000001555f80575044e00e71ffff800000000000000000000000008bace7f00738fff83f7fffc000000000000000000000000041823155d41fb803987fffe000000000000000000000000020c118aaea0fdc01ca3ffff000000000000000000000000010608c5575044e00e71ffff800000000000000000000000008300222aa83f700730ffffc000000000000000000000000041801115541fb803947fffe00000000000000000000000002001082aea0fdc01ce3ffff00000000000000000000000000000001575044e00e71ffff80]

def pagesParent4 : List Nat := [0xaaa82a33356ac3c632fc07bcffffc00000000000000000005192b55557fff803987ffc1fbfffe000000000000000000028c958aaabf01cfdd01f01ef3ffe0fc000000000000000001464ac5555f80e00e71fff07effff80000000000000000000838673aaaffff00728fff83f7fffc000000000000000000041c3315557e039fba03e03de7ffc1f80000000000000000020e198aaabf01c01ce3ffe0fdffff000000000000000000010608c5e00e71f55ff1fff07effff80000000000000000000830462f00730faaffffff83f7fffc00000000000000000004182317803947d57fffffc1fbfffe000000000000000000020c118aaebfffc01cc3ffe0fdffff000000000000000000010608c5575fffe00e51fff07effff80000000000000000000830462abafe2f00738fff83f7fffc000000000000000000041823155d41139fbbdfe03de7fffe000000000000000000020c118aaabfffc01ce3ffe0f1ffff000000000000000000010608c5555fffe00e71fff070ffff80000000000000000000830462aaaffff00738fff8337fffc00000000000000000004182315557fff8039c7ffc153fffe000000000000000000020c118aaabfffc01ce3ffe089ffff000000000000000000010608c5555fffe00e61fff07effff80000000000000000000830462aaaffff00728fff83f7fffc00000000000000000004182315557fff803907ffc1fbfffe000000000000000000020c118aaabff3c01ce3ffe0fdffff000000000000000000010608c5555ff1e00e71fff07effff80000000000000000000830462aaaff3f00738fff83f7fffc00000000000000000004182315557f578039c7ffc1fbfffe000000000000000000020c118aaabf8bc01ce3ffe0fdffff000000000000000000010608c5555f80e00e71e7ee80fff07e000000000000000000830462aaafc0700730fff83f7fffc00000000000000000004182315557e03803947ffc1fbfffe000000000000000000020c118aaaa0fdc01cc3ffe0fdffff000000000000000000010608c555507ee00e51fff07effff80000000000000000000830462a8ab9d700738fff83f7fffc0000000000000000000418231455463b8039c7ffc1fbfffe000000000000000000020c1182aabfffc01ce3ffe0fdffff00000000000000000001060044555fffe00e61fff07effff800000000000000000008300222aaffff00728fff83f7fffc000000000000000000040021055d7fff8039c7ffc1fbfffe00000000000000000000000002aebf8bc01ce3ffe0fdffff00000000000000000000000001575044e7eef7f80f79ffff80,
0xaaafffb3056af00730fff83f7fffc00000000000000000005557ffd982b178039c7ffc1fbfffe00000000000000000002aabf00eee0a98f9dcff01ef3ffff00000000000000000001555f80777054878ce7e7ee80f80f79000000000000000000aaafc03bb82a43c673f00738ffffc00000000000000000005557e019dbb575f419be03de7fffe00000000000000000002aabf00ccd5abafa0cdcfdd01f01ef2000000000000000001555f80666ad5d7d066e00e71ffff80000000000000000000aaafc033356ac3c673fc07bcfff8200000000000000000005557e0199ab561e339fe03c03ffc180000000000000000002aabf00ccd5ab0f19cff01e01ffe0a0000000000000000001555f80666ad5878ce1f80f00fff078000000000000000000aaafc033356ac3c660fc07807ff83f0000000000000000005557e0199ab561e3203e03de7ffc180000000000000000002aabf00ccd5ab0f1901f01ef3ffe088000000000000000001555f80666ad5878c80f80f61fff066000000000000000000aaafc033356ac3c6407c07a0fff83f0000000000000000005557e0199ab561e3203803987ffc1f8000000000000000002aabf00ccd5a30f19cff01e01ffe0f0000000000000000001555f80666ad1878ce1f80f00fff07e000000000000000000aaafc0333562c3c6407c07bcfff8330000000000000000005557e0199ab161e3203e03d87ffc1f8000000000000000002aabf00ccd5830f19cff01e01ffe0fc000000000000000001555f80666ac1878c80f80f79fff07e000000000000000000aaafc033354043c673fc07bcfff8280000000000000000005557e0199aa021e339fe03de7ffc110000000000000000002aabf00ccd5010f19cff01ea3ffe0a8000000000000000001555f80666a80878ce7f80f41fff07e000000000000000000aaafc033354043c673f00728fff83f0000000000000000005557e0199aa021e3317e03de7ffc150000000000000000002aabf00ccd5010f198bf01ea3ffe0fc000000000000000001555f80666a80878cc1f80f79fff07e000000000000000000aaafc02bafe2f3f7407c07bcfff83f0000000000000000005557e015d7f178039c7ffc1fbfffe00000000000000000002aabf00aea089cfddeff01ef3ffff0000000000000000000155507e666ad5878066e00e61ffff80000000000000000000aaa83f33356ac3c033700728ffffc000000000000000000055541f99981521e339f803987fffe00000000000000000002aaa0fcccc0a90f19cfc01ca3ffff00000000000000000001555078666ad5878ce7fd5f00fff078,
0xb3356abaafc043c673fc07bcfff828000000000000000000599ab55d57e021e3307e03de7ffc1f8000000000000000002ccd5830f19cfaabf01f01ef3ffe0fc000000000000000001575fffe7eef7f80f79fff044ffff80000000000000000000abaffff3f77bfc07a0fff83f7fffc000000000000000000055d7fff9fbb17e03de7ffc1fbfffe00000000000000000002aebfffc01ce3ffe0fdffff01ffff8a000000000000000001575fff878ce7e00e51fff07effff80000000000000000000abafffb3356af00730fff83f7fffc000000000000000000055d7f179fbb9fe03de7ffc1fbfffe00000000000000000002aebf8bcfddabf01ef3ffe0fdffff00000000000000000001575fc5e7ee80f80f79fff07effff80000000000000000000abafe2f00738fc07bcfff83f7fffc000000000000000000055d7f178039c79fbbdfffc1fbfffe00000000000000000002aebf8b0f19cfc01ce3ffe0fdffff00000000000000000001575fc5666ad5e00e71fff07effff80000000000000000000abafe2b00528c00630fff83f7fffc000000000000000000055d7e0199ab561e339fe03de7ffc110000000000000000002aebf00ccd5ab0f19cff01e83ffe0fc00000000000000000157507e666ad5878ce7f80f41ffff80000000000000000000aba82273f77bfc07bcfff83f7fffc000000000000000000055d41121e339f9fbbdfe03de7fffe00000000000000000002aea088eef5ab0f19cff01ef3ffff00000000000000000001575044666ad5e7eef7f80f79ffff80000000000000000000aba82233356aebee73fc07bcffffc000000000000000000055d411199ab561e339fe03de7fffe00000000000000000002aea088ccd5ab0f1901f01ef3ffff00000000000000000001575044666ad5800c61f80f79ffff80000000000000000000aba82233354043c673fc07bcffffc000000000000000000055d41118029461e339fe03de7fffe00000000000000000002aea088aebf8bcfddeff01ef3ffff00000000000000000001555fffe60ec5f80f79fff07effff80000000000000000000aaaffff00738f30762fff83f7fffc00000000000000000005557ffe183397803947ffc1fbfffe00000000000000000002aabfff0c198bc01ce3ffe0fdffff00000000000000000001555fff777f80878ce7e00e51fff07e000000000000000000aaafffbbb83f43c673f00728ffffc00000000000000000005557ffd99ab575f7e03803987ffc1f8000000000000000002aabffeccd5abafa0fdc01cc3ffff00000000000000000001555fff666ad5878ce7f80f00fff040,
0xbbbfeaebeff3f00738fff83f7fffc00000000000000000005ddff575f419b9fbbdfe03de7fffe00000000000000000002eee0a9afbfcfcfddeff01ef3ffff00000000000000000001666ad5878ce7d55f80f80f79fff060]

def pagesParent5 : List Nat := [0x830462aaafc073f74073f77bfc07bcfff83f0000000000004182315557e038039c7e03de7ffc1fbfffe000000000000020c118aaabf01c01ce3cfddefffe0fdffff000000000000010608c5555f80878ce7e7ee80f80f79fff07e000000000000830462aaafc043c673f00738fff83f7fffc00000000000004182315557e0199ab579fba03e03de7ffc1f80000000000020c118aaabf00ccd5abc01ce3ffe0fdffff000000000000010608c5555f80666a80878c80f80f79fff07e000000000000830462aaafc0300528c00630fff83f7fffc00000000000004182315455ceb9fbbdfe03de7ffc1fbfffe000000000000020c118a3fe31caabfffc01ce3ffe0fdffff000000000000010608c5181108555fffe00e71fff07effff8000000000000083046283f8432aaffff00738fff83f7fffc00000000000004182305557fff9fbbdfe03de7ffc1fbfffe000000000000020c1182aabfffcfddebf01ef3ffe0fdffff00000000000001060880555fff878ce7e00e51fff07effff800000000000008304402aafffb3356af00730fff83f7fffc00000000000004182201557ffd802946003187ffc1fbfffe000000000000020c11000c118aaabfffc01ce3ffe0fdffff00000000000001050c80555f80666ad5d7d066f80f79ffff80000000000000800420830462aaaffff00738fff83f7fffc000000000000040001fc182315557fff8039c7ffc1fbfffe00000000000000000002aebf8bcfddeff01ef3ffe0fdffff00000000000000000001575044666ad5878ce7f80f79ffff80000000000000000000aaaffff00738fcfb9d7ff83f7fffc00000000000000000005557e0199ab561e339fe03c03ffc1e0000000000000000002aabf00ccd5ab0f19c3f01e01ffe0fc000000000000000001555f80666ad5878c80f80f79fff066000000000000000000aaafc033356ac3c6407c07b0fff83f0000000000000000005557e0199ab461e339fe03c03ffc1f8000000000000000002aabf00ccd58b0f1901f01ef3ffe0fc000000000000000001555f80666a80878ce7f80f79fff054000000000000000000aaafc033354043c673fc07a8fff83f0000000000000000005557e0199aa021e3317e03de7ffc1f80000000000000000020c118aaabfffc01cc3ffe0fdffff000000000000000000010608c5555fffe00e51fff07effff80000000000000000000830462aaafc073f7407c07bcfff83f0000000000000000004182315557e038039c7ffc1fbfffe000000000000000000020c118a3fe31caabfffffe0fdffff0000000000000000000100007f0608c5555fffe00e71fff07e,
0x830462aaaffff3f778fc07bcfff83f7fffc00000000000004182315557fff9fbb17e03de7ffc1fbfffe000000000000020c118aaabfffcf1da3f01ef3ffe0fdffff000000000000010608c5555fffe66ee1f80f79fff07effff80000000000000830462aaaffff0f3197c07bcfff83f7fffc00000000000004182315557fff8039c7ffc1fbfffe03ffffe40000000000020c118aaabfffc01ce3ffe0fdffff01ffffe20000000000010608c5555fffe00e71fff07effff80ffffe7000000000000830462aaaffff00738fff83f7fffc07fffea8000000000004182315557fff8039c7ffc1fbfffe03ffff140000000000020c118aaabfffc01ce3f3ee75ffe0fdffff000000000000010608c5555fffe00e71f80f00fff07effff80000000000000830462aaaffff00738f3f7407ff83f7fffc00000000000004182315557fff803987e03de7ffc1fbfffe000000000000020c118aaabfffc01cc3cfddcfffe0fdffff000000000000010608c5555fffe00e51f80f79fff07effff80000000000000830462aaaffff00728f3f76afff83f7fffc00000000000004182315557fff803803e03de7ffc1fbfffe000000000000020c118aaabfffc01c01c01ce3ffe0fdffff000000000000010608c5555fff99952ae00e71fff07effff80000000000000830462aaafffc3c673f00730fff83f7fffc00000000000004182315557ffe1e339f803947ffc1fbfffe000000000000020c118aaabfff0f1901c01ce3ffe0fdffff000000000000010608c5555fff878c80e00e51fff07effff80000000000000830462aaafffc00630f00738fff83f7fffc00000000000004182315557ffde1cc638039c7ffc1fbfffe000000000000020c118aaabffeccd5abc01cc3ffe0fdffff000000000000010608c5555fff666ad5e00e51fff07effff80000000000000830462aaafffb33540700738fff83f7fffc00000000000004182315557ffd99aa03803987ffc1fbfffe000000000000020c118aaabffec014a3c01ce3ffe0fdffff000000000000010608c5555fff600a51800c00fff07effff80000000000000830462aaafffb00500400630fff83f7fffc00000000000004182315557fe79fbbdfe03de7ffc1fbfffe000000000000020c118aaabfcfcfddeff01ef3ffe0fdffff000000000000010608c5555fd5e7eef7f80f79fff07effff80000000000000830462aaafe2f3f77bfc07bcfff83f7fffc00000000000004182315557e039fbb9fe03de7ffc1fbfffe000000000000020c118aaabf01cfddabf01ef3ffe0fdffff000000000000010608c5555f80e7ee80f80f79fff07effff80,
0xaaa83333356ac3c6407c07bcfff8337fffc0000000000000555419999ab161e339fe03de7ffc19bfffe00000000000002aaa0ccccc088ccd5ab0f19cff01ef3ffff00000000000001555060666ad5878ce7f80f79fff07effff80000000000000aaa83033356ac3c673fc07bcfff8307fffc00000000000005554151ddeb561e339fe03de7ffc153fffe00000000000002aaa0a8ccd5ab0f19cff01ef3fffefbffff00000000000001555054666ad5878ce7f80f51fff054ffff80000000000000aaa82a33356ac3c673d550157c07bcffffc0000000000000555415199ab561e3317e03de7ffc153fffe00000000000002aaa0a8ccd5ab0f00890f19cff01ef3ffff00000000000001555054666a80878ce7f80f79fff054ffff80000000000000aaa82833356ac3c673fc07bcfff83f7fffc0000000000000555414199ab561e339fe03de7ffc143fffe00000000000002aaa088ccd5ab0f19cff01ef3ffe0fdffff00000000000001555044666ad5878ce7f80f79fff044ffff80000000000000aaa81533356ac3c673fc07bcfff83f7fffc0000000000000555407999ab561e339fe03de7ffc1fbfffe00000000000002aaa030ccd5ab0f19cff01ef3ffe0fdffff00000000000001555006666ad5878ce7f80f79fff07effff80000000000000a8a81d33356ac3c673fc07bcfff83f7fffc00000000000005192b15557e039fbbdfe03de7ffc1fbfffe00000000000002889500aabf00eee0a90f19cff01ef3ffff000000000000011e19cd555fffe7eef7f80f79fff07effff800000000000008aaaffb3356ac3c673fc07bcfff83f7fffc0000000000000455560199ab561e339fe03de7ffc1fbfffe000000000000022aa31cccd5ab0f19cff01ef3ffe0fdffff0000000000000115518e666ad5878ce7e00e71fff07effff800000000000008aa81733356ac3c673fc07bcfff83f7fffc000000000000041fc219557ffd99ab561e339fe03c03ffc1e00000000000020e198aaabf01cfddeff01ef3ffe0fdffff000000000000010608c5575fc5e7eef7f80f79fff07effff80000000000000830462aba82233356ac3c673fc07bcffffc00000000000004182315557fff9fbbdfe03de7ffc1e3fffe000000000000020c118aaabfffcfddeff01ef3ffe0cdffff000000000000010608c5555fffe7eef7f80f79fff054ffff80000000000000830462aaaffff3f77bfc07bcfff8227fffc00000000000004182315557fff9fbbdfe03d87ffc1fbfffe000000000000020c118aaabfffcfddeff01ea3ffe0fdffff000000000000010608c5555fffe7eef7f80f41fff07effff80,
0xaaafc0333562b3356ac3c6407c07bcfff83f0000000000005557e0199ab061e339fe03de7ffc1fbfffe00000000000002aabf00ccd5010f19cff01ef3ffe0fdffffa2000000000001555f80666a80878ce7f80f79fff07effffc5000000000000aaafc033354043c673fc07bcfff82a7fffea8000000000005557e0199aa021e339fe03de7ffc153fffe00000000000002aabf00ccd5010f19cff01ea3ffe0fdffffaa000000000001555f80666a80878ce7f80f51fff07effff80000000000000aaafc033354043c673fc07a8fc07bcfff83f0000000000005557e0199aa021e339f9fbb57e03de7ffc1f8000000000002aabf00ccd5010f198bf01ef3ffe0fdffffaa000000000001555f80666a80878cc5f80f79fff07effff80000000000000aaafc033354043c662c3c673fc07bcfff83f0000000000005557e0199aa01ddc1521e339fe03de7fffe00000000000002aabf00ccd500ccd5ab0f19cff01ef3ffe0a8000000000001555f80666a80666ad5878ce7f80f51fff07e000000000000aaafc033354033356ac3c662fc07bcfff83f0000000000005557e0188a9561e339fe03de7ffc1fbfffe00000000000002aabf00c014a2eee0a90f19cff01ef3ffff00000000000001555f80600a51666a80878ce7f80f00fff07e000000000000aaafc02bafe2f3f77bfc07bcfff83f7fffc00000000000005557e015d411199ab561e339fe03de7fffe00000000000002aabefaccd5ab0f19cff01ef3ffe0a9ffff00000000000001555afd666ad5878ce7f80f79fff078ffff80000000000000aaabdf33356ac3c673fc07bcfff83f7fffc000000000000055541f999ab561e339fe03d07ffc1fbfffe00000000000002aaa0fcccd5ab0f19cfc01cc3ffe0fdffff0000000000000155507e666ad5878ce7e00e51fff07effff80000000000000aaa83f33356ac3c660fc07bcfff83f7fffc000000000000055541f999ab061e339fe03de7ffc1fbfffe00000000000002aaa0f0ccd5ab0f19cffabef3ffe0f1ffff00000000000001555078666ad5878ce7f80f00fff078ffff80000000000000aaa83c33356ac3c673d550037c07bcffffc000000000000055541e199ab561e3387e03de7ffc1e3fffe00000000000002aaa0f0ccd5ab0f00c10f19cff01ef3ffff00000000000001555078666ad1878ce7f80f79fff078ffff80000000000000aaa83c33302833356ac3c673fc07bcffffc0000000000000555419999ab575f739fe03de7ffc19bfffe00000000000002aaa0ccccd5ab0f19cff01ec3ffe0cdffff00000000000001555066666ad5878ce7aaa018f80f79ffff80,
0xaaafc033356ac3c673fc07807ff83c7ffffc8000000000005557e0199ab561e339fe03c03ffc1e3fffe00000000000002aabf00ccd5ab0f19cff01e01f01ef3ffe0f0000000000001555f80666ad5878ce7f7f076f80f79ffff80000000000000aaafc033356ac3c673f807b8fff83f7fffc00000000000005557e0199ab561e339f8039c79fba03ffc1f8000000000002aabf00ccd5ab0f19cfc01cc3ffe0fdffff00000000000001555f80666ad5878ce7e00e51fff07effff80000000000000aaafc033356ac3c670fc07bcfff83c7fffc00000000000005557e0199ab561e3387e03c03ffc1fbffffe4000000000002aabf00ccd5ab0f19c3f01e01ffe0fdffff00000000000001555f80666ad5878ce1f80f00f80f79fff07e000000000000aaafc033356ac3c670c3c673fc07807ff83f0000000000005557e0199ab561e3317e03de7ffc153fffe00000000000002aabf00ccd5ab0f198bf01ea3ffe0fdffff00000000000001555f80666ad5878cc1f80f79fff07effff80000000000000aaafc033356ac3c6407c07bcfff83f7ffff08000000000005557e0199ab561e3203e03de7ffc1fbffff14000000000002aabf00ccd5ab0f1901f01ef3ffe0cdffffce000000000001555f80666ad5878c80f80f79fff066ffff80000000000000aaafc033356ac3c6407c07b0fff83f7ffff38000000000005557e0199ab561e3203e03d87ffc1fbfffe00000000000002aabf00ccd5ab0f1901f01ec3f01ef3ffe0fc000000000001555f80666ad5878c80e7eee7f80f79fff07e000000000000aaafc033356ac3c6406be8337c07bcffffc00000000000005557e0199ab561e32021e339fe03de7ffc198000000000002aabf00ccd5ab0f19010f19cff01ec3ffe0fc000000000001555f80666ad5800c61d7d066f80f79ffff80000000000000aaafc033356ac00630c3c6407c07807ff83f0000000000005557e0199ab461e339fe03de7ffc1e3fffe00000000000002aabf00ccd5a30f19cff01e01ffe0fdfffff2000000000001555f80666ad1878ce7f80f00fff07effff80000000000000aaafc0333568c3c673fc07807c07bcfff83f0000000000005557e0199ab461e3387e03de7ffc1fbfffe00000000000002aabf00ccd5a2ccd5ab0f19cff01e01ffe0fc000000000001555f80666ac5878ce7f80f79fff066ffff80000000000000aaafc0333562c3c673fc07b0fff83f7fffc00000000000005557e0199ab161e3203e03de7ffc1fbffff9c000000000002aabf00ccd58b0f1901f01ef3ffe0fdffff00000000000001555f80666ac5878c80878ce7f80f79fff07e,
0xaaafeab3356ac3c662fc07a8fff83f7fffc00000000000005557f5599ab461e339fe03de7ffc1fbfffe00000000000002aabfaaccd58b0f19cff01ef3ffe0fdffff00000000000001555fd5666a80878ce7f80f79fff054ffff80000000000000aaafeab3354043c673fc07a8fff83f7fffc00000000000005557f5599aa021e3317e03de7ffc1fbfffe00000000000002aabfa2ccd5ab0f19cff01ef3ffe0a1ffff00000000000001555fd1666ad5878ce7f80f51fff07effff80000000000000aaafe8b3356ac3c673fc07807ff83f7fffc00000000000005557f4599ab561e3307e03de7ffc1fbfffe00000000000002aabfa2ccd5a30f19cff01ef3ffe0fdffff00000000000001555fd1666a80878ce7f80f79fff07effff80000000000000aaafe2b3356ac3c673fc07bcfff8227fffc00000000000005557f1599ab561e339fe03d07ffc1fbfffe00000000000002aabf8accd5ab0f198bf01ef3ffe0fdffff00000000000001555fc5666ad5878c80f80f79fff07effff80000000000000aaafe2b33562c3c673fc07bcfff83f7fffc00000000000005557f1599aa021e339fe03de7ffc1fbfffe00000000000002aabf82ccd5ab0f19cff01ef3ffe0fdffff00000000000001555fba666ad5878ce7f80f79fff07effff80000000000000aaafd733356ac3c673fc07bcfff83f7fffc00000000000005557e7999ab561e339fe03de7ffc1fbfffe00000000000002aabf0cccd5ab0f19cff01ef3ffe001ffe0fc000000000001555f80777fd5c7cee7f80f79fff07effff80000000000000aaafc03bbfeac3c673f3f7407c07bcfff83f0000000000005557e01ddff561e339f8039c7ffc1fbfffe00000000000002aabf00eee0a90f19cfcfddeff01ef3ffff00000000000001555f80676ed5d7dfe7f80f79fff07effff80000000000000aaafc033356aebeff3f3f7407c07bcfff83f0000000000005557e0199ab575f7f9f8039c7ffc1fbfffe00000000000002aabf00ccd5abafa0cdcfddeff01ef3ffff00000000000001555f80666ad5878ce7f80f79fff07effffc1000000000000aaafc033356ac3c673fc07bcfff8307fffc00000000000005557e0199ab561e339fe03de7ffc143fffe00000000000002aabf00ccd5ab0f19cff01ef3ffe089ffff00000000000001555f80666ad5878ce7f80f61fff066ffff80000000000000aaafc033356ac3c673fc07a8fff82a7fffc00000000000005557e0199ab561e339fe03d07ffc1fbfffe00000000000002aabf00ccd5ab0f19cff01e01ffe0fdffffc2000000000001555f80666ad5878ce7f80f00fff07effffd1,
0xaaaffcb3356ac3c670fc07bcfff83c7fffc00000000000005557fe599ab561e3387e03c03ffc1fbfffe00000000000002aabff2ccd5ab0f198bf01ef3ffe0fdffff00000000000001555ff9666ad1878ce7f80f79fff078ffff80000000000000aaaffcb33568c3c673fc07807ff83f7fffc00000000000005557fe599ab461e3387e03de7ffc1fbfffe00000000000002aabff2ccd58b0f19cff01ef3ffe0fdffff00000000000001555ff1666ad5878ce7e00e71fff07effff80000000000000aaaff3b3356ae3e773fc07bcfff83f7fffc00000000000005557f9d99ab561e33ffe03de7ffc1fbfffe00000000000002aabfceccd5ab0f19cff01ef3ffe0f1ffff00000000000001555fe7666ad5878ce7f80f79fff054ffff80000000000000aaaff3b3356ac3c673fc07b0fff8337fffc00000000000005557f9d99ab561e339fe03d47ffc1fbfffe00000000000002aabfceccd5ab0f19cfc01ce3ffe0fdffff00000000000001555fe7666ad5878ce1f80f79fff07effff80000000000000aaaff3b3356ac3c662fc07bcfff83f7fffc00000000000005557f9d99ab561e3203e03de7ffc19bfffe00000000000002aabfceccd5ab0f1901f01ec3ffe0fdffff00000000000001555fe7666ad5777076878ce7f80f79ffff80000000000000aaaff3b33568c3c673fc07bcfff83f7fffc00000000000005557f9d99ab161e339fe03de7ffc19bfffe00000000000002aabfceccd58b0f19cff01ec3ffe0fdffff00000000000001555fe7666ac5878c80f80f79fff07effff80000000000000aaaff0b3356ac3c673fc07bcfff8307fffc00000000000005557f8599ab561e339fe03d87ffc1fbfffe00000000000002aabfc2ccd5ab0f19cff01e01ffe0fdffff00000000000001555fe1666ad5878ce1f80f79fff07effff80000000000000aaaff0b3356ac3c6407c07bcfff83f7fffc00000000000005557f8599ab061e339fe03de7ffc1fbfffe00000000000002aabfaaceddab0f19cff01ef3ffe0fdffff00000000000001555fd5666aff878ce7f80f79fff07effff80000000000000aaafeab3356ac3c673fc07bcfff83c7fffc00000000000005557f5599ab561e339fe03de7ffc19bfffe00000000000002aabfaaccd5ab0f19cff01ec3ffe0fdffff00000000000001555fd5666ad5878ce7f80f51fff054ffff80000000000000aaafeab3356ac3c673f00738fff83f7fffc00000000000005557f5599ab561e339f5f41dbe03de7fffe00000000000002aabfaaccd5ab0f19c3f01ef3ffe0fdffff00000000000001555fd5666ad5878cc5f80f79fff054ffff80,
0xaaafffb33562c3c67ffc07bcfff83f7fffc00000000000005557ffd99ab161e339fe03de7ffc1e3fffe00000000000002aabffeccd58b0f19cff01ef3ffe0a9ffff00000000000001555fff666ac5878ce7f80f79fff044ffff80000000000000aaafffb33562c3c673fc07b0fff8337fffc00000000000005557ffd99ab161e339fe03d47ffc1fbfffe00000000000002aabffeccd58b0f19cff01e83ffe0fdffff00000000000001555fff666ac5878ce7e00e71fff07effff80000000000000aaafffb33562c3c673f00730fff83f7fffc00000000000005557ffd99ab161e3387e03de7ffc1fbfffe00000000000002aabffeccd58b0f198bf01ef3ffe0fdffff00000000000001555fff666ac5878c80f80f79fff066ffff80000000000000aaafffb33562c3c6407c07b0fff83f7fffc00000000000005557ffd99ab061e339fe03de7ffc1fbfffe00000000000002aabffeccd5830f19cff01ef3ffe0c1ffff00000000000001555fff666ac1878ce7f80f61fff07effff80000000000000aaafffb33560c3c673fc07807ff83f7fffc00000000000005557ffd99ab061e3387e03de7ffc1fbfffe00000000000002aabffeccd5830f1901f01ef3ffe0fdffff00000000000001555fff666a80878ce7f80f79fff050ffff80000000000000aaafffb3354043c673fc07bcfff8227fffc00000000000005557ffd99aa021e339fe03d47ffc153fffe00000000000002aabffeccd5010f19cff01e83ffe0fdffff00000000000001555fff666a80878ce7e00e51fff07effff80000000000000aaafffb3354043c662fc07bcfff82a7fffc00000000000005557ffd99aa021e3317e03d47ffc1fbfffe00000000000002aabffeccd5010f1983f01ef3ffe0fdffff00000000000001555fff666054878ce7e00e61fff07effff80000000000000aaafffb3302a43c673f00728fff83f7fffc00000000000005557ffd982b16003187e03c03ffc1fbfffe00000000000002aabffecc158b001801f01ef3ffe0fdffff00000000000001555fff600a51860cc5f80f00fff07effff80000000000000aaafffb00500430662fc07bcfff83f7fffc00000000000005557fe599ab561e339fe03dffffc1fbfffe00000000000002aabff2ccd5ab0f19cff01ef3ffe0cdffff00000000000001555ff9666ad5878ce7f80f79fff054ffff80000000000000aaaffcb3356ac3c673fc07b0fff83f7fffc00000000000005557fe599ab561e339fe03d47ffc1fbfffe00000000000002aabff2ccd5ab0f19cff01e01ffe0f1ffff00000000000001555ff9666ad5878ce7e00e71fff07effff80,
0xaaafffb3356ac3c670fc07bffff83f7fffc00000000000005557ffd99ab561e3387e03de7ffc19bfffe00000000000002aabffeccd5ab0f19c3f01ef3ffe0c1ffff00000000000001555fff666ad5878ce1f80f79fff054ffff80000000000000aaafffb3356ac3c670fc07b0fff83f7fffc00000000000005557ffd99ab561e3387e03d47ffc1fbfffe00000000000002aabffeccd5ab0f19c3f01e01ffe0f1ffff00000000000001555fff666ad5878ce1e00e71fff07effff80000000000000aaafffb3356ac3c662fc07bcfff83c7fffc00000000000005557ffd99ab561e3317e03de7ffc19bfffe00000000000002aabffeccd5ab0f198bf01ef3ffe089ffff00000000000001555fff666ad5878cc5f80f61fff07effff80000000000000aaafffb3356ac3c662fc07a8fff82a7fffc00000000000005557ffd99ab561e3317e03d07ffc1fbfffe00000000000002aabffeccd5ab0f198bc01ce3ffe0fdffff00000000000001555fff666ad5878cc5e00e51fff07effff80000000000000aaafffb3356ac3c660fc07bcfff83f7fffc00000000000005557ffd99ab561e3307e03de7ffc143fffe00000000000002aabffeccd5ab0f1983f01ea3ffe0fdffff00000000000001555fff666ad5878cc1f80f00fff07effff80000000000000aaafffb3356ac3c6407c07bcfff8307fffc00000000000005557ffd99ab561e3203e03de7ffc113fffe00000000000002aabffeccd5ab0f1901f01ec3ffe0cdffff00000000000001555fff666ad5878c80f80f41fff07effff80000000000000aaafffb3356ac3c640700730fff83f7fffc00000000000005557ffd99ab561e3197e03de7ffc153fffe00000000000002aabffeccd5ab0f00cdc01cc3ffe0fdffff00000000000001555fff666ad5878066e00e51fff07effff80000000000000aaafffb33568c3c673fc07bffff83f7fffc00000000000005557ffd99ab461e339fe03de7ffc19bfffe00000000000002aabffeccd5a30f19cff01ef3ffe0a9ffff00000000000001555fff666ad1878ce7f80f79fff050ffff80000000000000aaafffb33568c3c673fc07b0fff83f7fffc00000000000005557ffd99ab461e339fe03d47ffc1fbfffe00000000000002aabffeccd5a30f19cff01e01ffe0f1ffff00000000000001555fff666ad1878ce7e00e71fff07effff80000000000000aaafffb33568c3c670fc07bcfff83c7fffc00000000000005557ffd99ab461e3387e03c03ffc1fbfffe00000000000002aabffeccd5a30f198bf01ef3ffe0fdffff00000000000001555fff666ad1878cc1f80f79fff07effff80,
0xaba82233356ac3c673fc07bcfff83f7fffc000000000000055d41115d7f1599ab561e339fe03de7fffe00000000000002aabfff0f19cfccddabf01ef3fff8fdffff00000000000001555fff878ce7e66ed5f80f51fff07effff80000000000000aaafffc3c673f00738f3376afff83f7fffc00000000000005557ffe1e339f803947f9bff7ffc1fbfffe00000000000002aabffefcf7bb0f19cfc01ce3ffe0fdffff00000000000001555fff777fff878ce7e00e51fff07effff80000000000000aaafffb3357fc3c673fc07bcfff82a7fffc00000000000005557ffd99abfe1e339fe03d47ffc1fbfffe00000000000002aabffeccd5ff0f198bf01ef3ffe0fdffff00000000000001555fff666adf878ce7f80f79fff07effff80000000000000aaafffb3356af3c773fc07bcfffd3f7fffc00000000000005557ffd99ab579e3b9fe03d87ffc1fbfffe00000000000002aabffeccd5abc01ce3cf1dcfffe0fdffff00000000000001555fff666ad5e00e61ff8ffffff07effff80000000000000aaafffb3356aebeffff00730fff83f7fffc00000000000005557ffd99ab567e77bf8039c7ffc1fbfffe00000000000002aabffeccd5ab0f19fff01ef3ffe0cdffff00000000000001555fff666ad5878cfff80f61fff07effff80000000000000aaafffb3356ac3c673fc07bffff83c7fffc00000000000005557ffd99ab561e339fe03de7ffc1e3fffe18000000000002aabffeccd5ab0f19cff01ef3ffe081ffff00000000000001555fff666ad5878ce7f80f61fff078ffff80000000000000aaafffb3356ac3c673fc07b0fff8307fffc00000000000005557ffd99ab561e339fe03d87ffc153fffe00000000000002aabffeccd5ab0f19cff01ea3ffe0f1ffff00000000000001555fff666ad5878ce7f80f51fff066ffff80000000000000aaafffb3356ac3c673fc07a8fff8287fffc00000000000005557ffd99ab561e339fe03d07ffc1fbfffe00000000000002aabffeccd5ab0f19cff01e83ffe089ffff00000000000001555fff666ad5878ce7f80f00fff07effffc1000000000000aaafffb3356ac3c673fc07807ff8307fffc00000000000005557ffd99ab561e339fe03c03ffc143fffe00000000000002aabffeccd5ab0f19cfc01ce3ffe0f1ffff00000000000001555fff666ad5878ce7e00e71fff070ffff80000000000000aaafffb3356ac3c673f00738fff8337fffc00000000000005557ffd99ab561e339f8039c7ffc153fffe00000000000002aabffeccd5ab0f19cfc01cc3ffe0fdffff00000000000001555fff666ad5878ce7e00e51fff07effff80,
0x5ddff575f7f9f9fbbdfe03de7ffc1fbfffe00000000000002ccd5ab0f19cfeabfe3f01ef3ffe0fdffff00000000000001666ad5878ce7e00e71f55ff1fff07effff80000000000000b3356ac3c673f00730faaffffff83f7fffc0000000000000599ab561e339f803947d57fffffc1fbfffe00000000000002ccd5ab0f19cfafa0cdf01ef3fabff3ffff00000000000001666ad5878ce7d55ffff80f79fff060ffff80000000000000b3356ac3c673eaaff0fc07807ff83f7fffc0000000000000599ab561e339f554183e03de7ffc1fbfffe00000000000002ccd5ab0f1901aabfc3f01ef3ffe0fdffff00000000000001666ad5777fd5878ce7d7d066f80f79ffff80000000000000b3356abbb82a43c673fc07bcfeaffcffffc0000000000000599ab55ddc1521e339f5f7f9fe03de7fffe00000000000002ccd5aaeabfff0f19cff01ef3ffe0a1ffff00000000000001666ad5755fff878cc1f80f79fff07effff80000000000000b3356abaafe8c3c673fc07807ff83f7fffc0000000000000599ab55d541421e339fe03de7ffc1fbfffe00000000000002ccd5830f19cfaabffff01ef3ffe0fdffff00000000000001666a80755fd1878ce7f80f79fff07effff80000000000000abafffb3356ac3c673fc07bcfff8227fffc000000000000055d7ffd99ab561e339fe03d07ffc1fbfffe00000000000002aebf8b0f19cfcfddeff01ef3ffe0fdffff00000000000001575fc5666ad5e7eef7f80f79fff07effff80000000000000abafe2b3356ac3c6407c07bcfff83f7fffc000000000000055d7f1599ab56003187e03de7ffc1fbfffe00000000000002aebf8accd5010f19cff01ef3ffe0fdffff00000000000001575fc5600a51878ce7f80f79fff07effff80]

def pagesParent6 : List Nat := [0x83f8432aafc043c673ccca957ff83f7fffc000000000000041fc219557e0199ab55e1cc63ffc1fbfffe000000000000020fe100aabffeccd5ab0f19cfffe0fdffff0c0000000000010608c5555fffe7eee7f80f79fff07effff80000000000000830462aaaffff3f76afc07bcfff83f7fffc00000000000004182315557fff9fba03e03de7ffc1fbfffe000000000000020c118aaabfffc01ce3f01ef3ffe0fdffff000000000000010608c5555fffe00e71e7eef7fff07effff80000000000000830462aaafffc3c673f00738fff83f7fffc00000000000004182315557ffd99ab578039c7ffc1fbfffe000000000000020c118aaabffec014a30018c3ffe0fdffff000000000000010608c5555f80e7eef7f80f79fff07effff800000000000008304628c08842aaffffc07bcfff83f7fffc000000000000041823141fc219557fff9fbbdfffc1fbfffe00000000000002001f56aabffeccd5ab0f19cff01ef3ffff00000000000001000f99555fff666ad5878ce7f80f79ffff800000000000008007c3aaafffb3356ac3c673fc07bcffffc000000000000040001fd557ffde1cc626654abe03de7ffc1f80000000000020000feaabffeccd5ab0f19cff01ef3ffe0f000000000000100007f555fff666ad5878ce7f80f79fff06600000000000080003faaafffb3356ac3c673fc07bcfff82a00000000000040001fd557ffd99ab561e339fe03d87ffc1f80000000000020000feaabffeccd5ab0f19cff01ea3ffe0fc00000000000100007f555fff666ad5878ce7e00e71fff07e00000000000080003faaafffb3356ac3c670fc07bcfff83f00000000000040001fd557ffd99ab561e3317e03de7ffc1f80000000000020000feaabffeccd5a30f19cff01ef3ffe0fc00000000000100007f555fff666ac5878ce7f80f79fff07e00000000000080003faaaffcb3356ac3c673fc07bcfff83f00000000000040001fd557f9d99ab561e339fe03de7ffc1f80000000000020000feaabfaaccd5ab0f19cff01ef3ffe0fc00000000000100007f555f80878ce799952af80f79fff07e00000000000080003faaafc033356abc398c7c07bcfff83f00000000000040001fc1fc219557ffe1e339e6654abffc1f80000000000020000fe0fe10caabffeccd5aaf0e631ffe0fc00000000000100007f07f086555f80666ad5878ce7fff07e00000000000080003f830462aaaffff3f77bfc07bcfff83f00000000000040001e5557ffd99ab561e339fe03dffffc1f80000000000020000ceaabffeccd5ab0f19fff01ef3ffe0fc0000000000000000010608c5555fffe00e71fff07effff80,
0xaaafc033356ac3c673fc07bcfff82a7fffc00000000000005557e0199ab561e339fe03de7f541e3fffe00000000000002aabf00ccd5ab0f19cff01ec3ffe0fdffff00000000000001555f80666ad5878ce7f80f51fff07effff80000000000000aaafc033356ac3c673fc07807ff83f7ffffc8000000000005557e0199ab561e339f9fba03e03de7ffc1f8000000000002aabf00ccd5ab0f19cfc01ce3ffe0fdffff00000000000001555f80666ad5878ce7d7d066f80f79ffff80000000000000aaafc033356ac3c670fc07bcfff83f7fffc00000000000005557e0199ab561e3317e03de7ffc1fbfffe00000000000002aabf00ccd5ab0f1901f01ef3ffe0fdffffce000000000001555f80666ad5777054878ce7f80f79ffff80000000000000aaafc0333568c3c673fc07bcfff83f7fffc00000000000005557e0199ab161e339fe03de7ffc1fbfffe00000000000002aabf00ccd5010f19cff01ef3ffe0fdffffaa00000000000155539e666ad5878ce7f80f79fff07effff80000000000000aaa83c33356ac3c673fc07bcfff83c7fffc000000000000055541e1557fe599ab561e339fe03de7fffe00000000000002aaa0ccccd5ab0f19cff01ef3ffe0cdffff00000000000001555066555fe7666ad5878ce7f80f79ffff80000000000000aaa82a33356ac3c673fc07bcfff82a7fffc00000000000005554151557f5599ab561e339fe03de7fffe00000000000002a2ae74ccd5ab0f19cff01ef3ffe0fdffff000000000000011ff18e555fff666ad5878ce7fff07effff800000000000008aaad733356ac3c673fc07bcfff83f7fffc000000000000041fc2b9557ffd99ab561e339fffc1fbfffe000000000000020fe13caabffeccd5ab0f19cfffe0fdffff0000000000000107f086666ad5878ce7aaa07ffff07effff8000000000000083f8432aafffbc398c4cca957ff83f7fffc000000000000041fc219557ffd99ab561e339fffc1e3fffe000000000000020fe10caabffeccd5ab0f19cfffe0cdffff0000000000000107f086555fff666ad5878ce7fff054ffff8000000000000083f8432aafffb3356ac3c670fff83f7fffc000000000000041fc219557ffd99ab561e3317ffc1fbfffe000000000000020fe10caabffeccd5a30f19cfffe0fdffff0000000000000107f086555fff666ac5878ce7fff07effff8000000000000083f8432aaffcb3356ac3c673fff83f7fffc000000000000041fc219557f9d99ab561e339fffc1fbfffe000000000000020fe10caabfaaccd5ab0f19cfffe0fdffff0000000000000107f086555f86666ad5878ce7fff07effff80,
0xaaafffb33568bc398c7c07bcfff83f7fffc00000000000005557ffd99ab161e339fe03de7ffc19bfffe00000000000002aabffeccd58b0f19cff01ec3ffe0fdffff00000000000001555fff666ac5878c80f80f79fff07effff80000000000000aaafffb33562bc398c7c07bcfff83f7fffc00000000000005557ffd99ab061e339fe03de7ffc1fbfffe00000000000002aabffeccd5010f19cff01ef3ffe0a9ffff00000000000001555fff666a80878ce7f80f51fff07effff80000000000000aaafffb3354043c662fc07bcfff83f7fffc00000000000005557fe61e339e6654abe03de7ffc1fbfffe00000000000002aabff2ccd5ab0f19cff01ef3ffe0f1ffff00000000000001555ff9666ad5878ce7f80f00fff07effff80000000000000aaaffcb3356ac3c670fc07bcfff83f7fffc00000000000005557fe599ab55e1cc63e03de7ffc1fbfffe00000000000002aabff2ccd5a30f19cff01ef3ffe0fdffff00000000000001555fe7878ce799952af80f79fff07effff80000000000000aaaff3b3356ac3c673fc07bcfff8337fffc00000000000005557f9d99ab561e339fe03d87ffc1fbfffe00000000000002aabfceccd5ab0f1901f01ef3ffe0fdffff00000000000001555fe7666ad5787318f80f79fff07effff80000000000000aaaff3b33562c3c673fc07bcfff83f7fffc00000000000005557f8599ab561e339fe03de7ffc1fbfffe00000000000002aabfab0f19cf332a55f01ef3ffe0fdffff00000000000001555fd5666ad5878ce7f80f79fff054ffff80000000000000aaafeab3356ac3c673fc07a8fff83f7fffc00000000000005557f5599ab561e3317e03de7ffc1fbfffe00000000000002aabfaaccd5aaf0e631f01ef3ffe0fdffff00000000000001555fd5666a80878ce7f80f79fff07effff80000000000000aaafe8b3356ac3c673fc07bcfff83f7fffc00000000000005557f1599ab561e339fe03de7ffc1fbfffe00000000000002aabf550f19cf332a55f01ef3ffe0fdffff00000000000001555faa666ad5878ce7f80f79fff07effff80000000000000aaafcc33356ac3c673fc07bcfff83f7fffc00000000000005557e6199ab55e1cc63e03de7ffc1fbfffe00000000000002aabf0cccd5ab0f19cff01ef3ffe0fdffff00000000000001555f8078731899952af80f79fff07effff80000000000000aaafc033b76ac3c673fc07bcfff83f7fffc00000000000005557e0199ab571f3b9fe03de7ffc1fbfffe00000000000002aabf00ccd5ab0f19cff01ef3ffe0f1ffff00000000000001555f80666ad5878ce7f80f79fff066ffff80,
0xaaafffc3c673ccca957c07bcfff8337fffc00000000000005557ffe1e339e6654abe03de7ffc153fffe00000000000002aabfff0f19cf332a55f01ec3ffe0fdffff00000000000001555fff878ce799952af80f51fff07effff80000000000000aaafffc3c673ccca95700738fff83f7fffc00000000000005557ffe1e339e6654aa7e41bbe03de7fffe00000000000002aabfff0f19c3332a55f01ef3ffe0fdffff00000000000001555fff878cc599952af80f79fff07effff80000000000000aaafffb3356ac3c673fc07bcfff8307fffc00000000000005557ffd99ab561e339fe03de7ffc143fffe00000000000002aabffeccd5ab0f19cff01ef3ffe089ffff00000000000001555fff666ad5878ce7f80f61fff066ffff80000000000000aaafffb3356ac3c673fc07a8fff82a7fffc00000000000005557ffd99ab561e339fe03d07ffc1fbfffe00000000000002aabffeccd5ab0f19cff01e01ffe0f1ffff00000000000001555fff666ad5878ce7f80f00f80f79fff078000000000000aaafffb3356ac3c673f00730fff83f7fffc00000000000005557ffd99ab561e339f803947ffc1fbfffe00000000000002aabffeccd5ab0f19cf3f20ddf01ef3ffff00000000000001555fff666ad5878ce1f80f79fff078ffff80000000000000aaafffb3356ac3c670fc07807ff83f7fffc00000000000005557ffd99ab561e3317e03de7ffc153fffe00000000000002aabffeccd5ab0f198bf01ea3ffe0fdffff00000000000001555fff666ad5878cc1f80f79fff07effff80000000000000aaafffb3356ac3c6407c07bcfff8337fffc00000000000005557ffd99ab561e3203e03d87ffc1fbfffe00000000000002aabffeccd5aafce0b90f19cff01ef3ffff00000000000001555fff666ad578733af80f79fff07effff80000000000000aaafffb3356abc398f7c07bcfff83f7fffc00000000000005557ffd99ab55e1cc63e03de7ffc1e3fffe00000000000002aabffeccd5aaf0e631f01ef3ffe0cdffff00000000000001555fff666ad5787318f80f79fff054ffff80000000000000aaafffb3356abc398c7c07b0fff83f7fffc00000000000005557ffd99ab55e1cc63e03d47ffc1fbfffe00000000000002aabffeccd5aaf0e631c01ce3ffe0fdffff00000000000001555fff666ad57873187e705cf80f79ffff80000000000000aaafffb3356abc39807c07bcfff83f7fffcc0000000000005557ffd99ab461e339fe03de7ffc1e3fffe00000000000002aabffeccd5a30f19cff01e01ffe0fdffff00000000000001555fff666ad1878ce1f80f79fff07effff80,
0x80003caaafffb3356ac3c673fc07bffff83f7fffc000000040001e5557ffd99ab561e339fe03c03ffc1fbfffe000000020000f2aabf00ccd5ab0f19cff01ef3ffe0fdffff00000001000067555fff666ad5878cfff80f79fff07effff80000000800033aaafffb3356ac3c6407c07bcfff83f7fffc0000000400019d557e0199ab561e339fe03de7ffc1fbfffe000000020000aaaabffeccd5ff0f19cff01ef3ffe0fdffff00000001000055555fff666a80878ce7f80f79fff07effff8000000080002aaaafc033356ac3c673fc07bcfff83f7fffc00000004000145557ffd99ab561e339fe03de7ffc1fbfffe00000002000074aabffeccd5ab0f19cff01ef3ffe0fdffff0000000100002e555fff666ad5878ce7f80f79fff07effff800000008000152aafffb3356ac3c673fc07bcfff82a7fffc000000040000a9557ffd99ab561e339fe03d47ffc1fbfffe00000002000054aabffeccd5ab0f198bf01ef3ffe0fdffff0000000100002a555fd5666ad5878ce7f80f79fff07effff800000008000152aafc033356ac3c673fc07bcfff83f7fffc00000004000079557ffd99ab561e339fe03de7ffc1fbfffe00000002000030aabffeccd5ab0f19cff01ef3ffe0cdffff00000001000018555fff666ad5878ce7f80f61fff07effff8000000080000c2aafffb33562c3c673fc07bcfff83f7fffc00000004000061557f9d99ab561e339fe03de7ffc1fbfffe00000002000030aabf00ccd5ab0f19cff01ef3ffe0fdffff00000001000006555fff666ad5878ce7f80f79fff078ffff800000008000032aafffb3356ac3c670fc07bcfff83f7fffc00000004000019557ffd99ab461e339fe03de7ffc1fbfffe0000000200000caabff2ccd5ab0f19cff01ef3ffe0fdffff00000001000006555f80666ad5878ce7f80f79fff07effff80000000000000c3c673ccca9555503ffc07bcfff83f7fffc0000000000000599ab561e339f557f87e03de7ffc1fbfffe00000000000002ccd5ab0f19cf554055f01ef3ffe0fdffff00000000000001666ad5878ce7aaa018f80f79fff07effff80000000000000b3356ac3c673d550037c07bcfff83f7fffc0000000000000599ab55e1cc62aa81ffe03de7ffc1fbfffe00000000000002ccd5aaeabfa30f19cff01ef3ffe0fdffff00000000000001575fc5666ad5878ce7f80f79fff07effff80000000000000aaaffff3f77bfc07bcfcfb9d7ff83f7fffc00000000000005557ffe1e339e6654ebe03de7ffc1fbfffe00000000000002aabfff0f19cf332a5df01ef3ffe0fdffff00000000000001555fff878ce799952af80f79fff078ffff80,
0x83046283f8432aaffff3f77bfc07bcfff83f7fffc00000004182305557ffd99ab561e339fe03de7ffc1fbfffe000000020c1182aabffeccd5ab0f19c3f01ef3ffe0fdffff000000010608c1555fff666ad1878ce7f80f79fff07effff800000008304402aafffc3c673f3f76afc07bcfff83f7fffc00000004182201557ffd99ab579fbb9fe03de7ffc1fbfffe000000020c1100aabffeccd5ab0018c3f01ef3ffe0fdffff00000001060880555fff600a51878ce7f80f79fff07effff800000008304402aafc033356ac3c673fc07bcfff83f7fffc00000004182200182315557fff9fbbdfe03de7ffc1fbfffe000000020aa100aabf00ccd5ab0f19cff01ef3ffe0fdffff00000001050ce1555ff9666ad5878ce7f80f79fff07effff80000000828662aaafeab3356ac3c673fc07bcfff83f7fffc00000004143201557e019dbb561e339fe03de7ffc1fbfffe000000020a1900aabf00ccd5abafbfcff01ef3ffe0fdffff0000000102a006555f80666ad5878ce7f80f79fff07effff800000008007d5aaafffb3356ac3c673fc07bcfff82a7fffc00000004003e65557ffd99ab561e339fe03de7ffc19bfffe00000002001f0eaabffeccd5ab0f19cff01ef3ffe0f1ffff00000001000841555fff878ce7e66ef5f80f79fff07effff80000000800420aaafffb3356af3c77bfc07bcfff83f7fffc00000004002105557ffd99ab561e339fe03c03ffc1fbfffe00000002001082aabffeccd5ab0f1901f01ef3ffe0fdffff00000001000841555fff666a80878ce7f80f79fff07effff80000000800420aaafc033356ac3c673fc07bcfff83f7fffc00000004002104182315557fff9fbbdfe03de7ffc1fbfffe000000020000feaabffeccd5ab0f19cff01ef3ffe0f1ffff0000000100007f555fff666ad5878ce7f80f79fff066ffff8000000080003faaafffb3356ac3c673fc07bcfff82a7fffc000000040001fd557ffd99ab561e339fe03d87ffc1fbfffe000000020000feaabffeccd5ab0f19cff01ea3ffe0fdffff0000000100007f555fff666ad5878ce7e00e71fff07effff8000000080003faaafffb3356ac3c670fc07bcfff83f7fffc000000040001fd557ffd99ab561e3317e03de7ffc1fbfffe000000020000feaabffeccd5a30f19cff01ef3ffe0fdffff0000000100007f555fff666ac5878ce7f80f79fff07effff8000000080003faaaffcb3356ac3c673fc07bcfff83f7fffc000000040001fd557f9d99ab561e339fe03de7ffc1fbfffe000000020000feaabfaaccd5ab0f19cff01ef3ffe0fdffff0000000100007f0608c5555fffe7eef7f80f79fff07effff80,
0x830462aaafffb3356ac3c673fc07bcfff83c7fffc00000004182315557ffd99ab561e339fe03de7ffc19bfffe000000020c118aaabffeccd5ab0f19cff01ef3ffe0a9ffff000000010608c5555fff666ad5878ce7f80f79fff044ffff80000000830462aaafffb3356ac3c673fc07b0fff83f7fffc00000004182315557ffd99ab561e339fe03d47ffc1fbfffe000000020c118aaabffeccd5ab0f19cff01e83ffe0fdffff000000010608c5555fff666ad5878ce7e00e71fff07effff80000000830462aaafffb3356ac3c670fc07bcfff83f7fffc00000004182315557ffd99ab561e3317e03de7ffc1fbfffe000000020c118aaabffeccd5ab030845f01ef3ffe0fdffff000000010608c5555fff666ad5800c61f80f00fff07effff80000000830462aaafffb3356ac006007c07bcfff83f7fffc00000004182315557ffd99ab461e339fe03de7ffc1fbfffe000000020c118aaabffeccd58b0f19cff01ef3ffe0fdffff000000010608c5555fff666a80e7eef7f80f79fff07effff80000000830462aaafffb3354073f773fc07bcfff83f7fffc00000004182315557ffd99aa021e3203e03de7ffc1fbfffe000000020c118aaabffeccd5010018c3f01ef3ffe0fdffff000000010608c5555fff606210878ce7f80f79fff07effff80000000830462aaafffb00528f3f77bfc07bcfff83f7fffc00000004182315557ffd8029479e3bdfe03de7ffc1fbfffe000000020c118aaabffec014a30f19cff01e01ffe0fdffff000000010608c5555fff600a51878c80f80f79fff07effff80000000830462aaafffb00528c00630fc07bcfff83f7fffc00000004182315557ffd8029460031861e339fffc1fbfffe000000020c118aaabffec014a2ccd5ab0018c3ffe0fdffff000000010608c5555fff600a00878ce7f80f79fff07effff80000000830462aaaffcb3356ac3c673fc07bcfff83f7fffc00000004182315557f9d99ab561e339fe03de7ffc1fbfffe000000020c118aaabfaaccd5ab0f19cff01ef3ffe0fdffff000000010608c5555fc5666ad5878ce7f80f79fff07effff80000000830462aaafc043c673f3f77bfc07bcfff83f7fffc00000004182315557e0199ab579fbbdfe03de7ffc1fbfffe000000020c118aaabf00ccd5ab0f1901f01ef3ffe0fdffff000000010608c5555f80666ad5800c61f80f79fff07effff80000000830462aaafc033354043c673fc07bcfff83f7fffc00000004182315557e018029461e339fe03de7ffc1fbfffe000000020c118aa2ae74ccd5ab0f19cff01ef3ffe0fdffff000000010608c5181108555fffe7eef7f80f79fff07effff80,
0x83f8432aafffb33568c3c673fc07bcfff83f7fffc000000041fc219557ffd99ab161e339fe03de7ffc1fbfffe000000020fe10caabff2ccd5ab0f19cff01ef3ffe0fdffff0000000107f086555fe7666ad5878ce7f80f79fff07effff8000000083f8432aafeab3356ac3c673fc07bcfff83f7fffc000000041fc219557e1999ab561e339fe03de7ffc1fbfffe000000020fe100aabffeccd5ab0f19cff01ef3ffe0fdffff0c00000107f080555fff666ad5878ce7f80f00f80f79fff07e00000083f8402aafc033356ac3c673fc07bcfff83f7fffc000000041e039d557ffd99ab561e339fe03de7ffc1fbfffe000000020e198aaabf00ccd5ab0f19cff01ef3ffe0fdffff000000010660d5555fff666ad5878ce7f80f79fff07effff8000000083047faaafffb3356ac3c673fc07bcfff83f7fffc000000041823155d7f1599ab561e339fe03de7ffc1fbfffe000000020c118aaabfffcfddeff01ef3ffe0fdffff01fffff20000010608c5555fffe7eef7f80f79fff07effff80ffffe7000000830462aaaffff3f77bfc07bcfff83f7fffc07fffea8000004182315557fff9fbbdfe03de7ffc1fbfffe03ffff140000020c118aaabfffcfddeff01ef3f3ee75ffe0fdffff000000010608c5555fffe7eef7f80f00f80f79fff07effff80000000830462aaaffff3f74073f77bfc07bcfff83f7fffc00000004182315557fff8039c79fbbdfe03de7ffc1fbfffe000000020c118aaabfff332a55cfddeff01ef3ffe0fdffff000000010608c5555fff878ce7e7eee7f80f79fff07effff80000000830462aaafffc3c673f3f76afc07bcfff83f7fffc00000004182315557ffe1e339f9fba03e03de7ffc1fbfffe000000020c118aaabfff0f19cfc01ce3f01ef3ffe0fdffff000000010608c5555fff878ce7e00e71e7eef7fff07effff80000000830462aaafffc3c64073f77bfc07bcfff83f7fffc00000004182315557ffe1e32039fbb57e03de7ffc1fbfffe000000020c118aaabfff0018c3cfddeff01ef3ffe0fdffff000000010608c5555fff800c61e66ef5f80f79fff07effff80000000830462aaafffbc398c73f77bfc07bcfff83f7fffc00000004182315557ffd99abfe1e339fe03de7ffc1fbfffe000000020c118aaabffeccd5abcfddcff01ef3ffe0fdffff000000010608c5555fff666ad5e7eed5f80f79fff07effff80000000830462aaafffb3356af3f7407c07bcfff83f7fffc00000004182315557ffd99ab578039c7e03de7ffc1fbfffe000000020c118aaabffeccd5abc01ce3cfddefffe0fdffff000000010608c5555fff666ad5878cfff80f79fff07effff80,
0xaaa83333356ac3c673fc07bcfff8337fffc07ffff3800000555415199ab561e339fe03de7ffc153fffe03ffff54000002a2ae74ccd5ab0f19cff01ef3f3ee75ffe0fdffff00000001505300555f80666ad5878ce7f80f79fff07effff80000000a807b0aaaff3b3356ac3c673fc07bcfff83f7fffc00000005403d45557f5599ab561e339fe03de7ffc1fbfffe00000002a01e00aabf00ccd5ab0f19cffabff3ffe0fdffff00000001464ac5555f80666ad5878ce7f80f79fff07effff80000000a2a7402aafc033356ac3c673fc07bcfff83f7fffc00000005112b45557fe599ab561e339fe03de7ffc1fbfffe0000000288958aaabfceccd5ab0f19cff01ef3ffe0fdffff00000001444a80555f80777fd5878ce7f80f79fff07effff80000000a225402aafc033356ae3e773fc07bcfff83f7fffc00000005002801557e0199ab561e339fe03de7ffc1fbfffe00000002504030aabf00ccd5ab0f19cff01ef3ffe0fdffff00000001222055555f80666ad5878ce7f80f79fff07effff800000008ff8c72aafffb3356ac3c673fc07bcfff83f7fffc000000047fc639557ffd99ab561e339f8039c7ffc1fbfffe000000023022feaabffeccd5ab0f19cff01ef3ffe0fdffff0000000118112a555fff666ad5878ce7f80f79fff07effff800000008c088c2aafffb3356ac3c673fc07bcfff83f7fffc00000004604421557ffd99ab561e339f8039c7ffc1fbfffe00000002302210aabf00ccd5ab0f19cff01ef3ffe0fdffff000000011555ae666ad5878ce79ff5aef80f79fff07effff800000008aaad7300528b3356ac3c673fc07bcfff83f7fffc00000004445401557e0199ab561e339fe03de7ffc1fbfffe000000020fe1feaabf00ccd5ab0f19cff01ef3ffe0fdffff0000000107f0ae555fff666ad5878ce7f80f79fff07effff8000000083f8572aafffb3356ac3c673fc07a8fff83f7fffc000000041fc279557ffd99ab561e339fe03de7ffc1fbfffe000000020fe13caabffeccd5ab0f19cff01ec3ffe0fdffff0000000107f086555fff666ad5878ce7f80f79fff078ffff8000000083f8432aafffb3356ac3c673fc07bcfff8337fffc000000041fc219557ffd99ab561e339fe03de7ffc153fffe000000020fe10caabffeccd5ab0f19cff01ec3ffe0fdffff0000000107f086555fff666ad5878ce7f80f51fff07effff8000000083f8432aafffb3356ac3c673fc07807ff83f7ffffc80000041fc219557ffd99ab561e339f8039c7ffc1fbfffe000000020fe10caabffeccd5ab0f19c3f01ef3ffe0fdffff0000000107f086555fff666ad5878cc5f80f79fff07effff80,
0xaaafc033356ac3c64043c673fc07bcfff83f7ffff38000005557e0199ab561e32021e339fe03c03e03de7ffc1f8000002aabf00ccd5ab0a19c30f19cff01ef3ffe0fdffff00000001555f80666ad5828067878ce7f80f79fff07effff80000000aaafc033356ac0c21143c673fc07bcfff83f7fffc00000005557e0199ab560031875f7f9fe03de7ffc1fbfffe00000002aabf00ccd5ab0018c30f19cff01e01ffe0fdffff00000001555f80666ad5800c61878c80f80f79fff07effff80000000aaafc033356ac0060043c673fc07bcfff83f7fffc00000005557e0199ab55ffce7a1e339fe03de7ffc1fbfffe00000002aabf00ccd5aafcf7bb0f19cff01ef3ffe0fdffff00000001555f80666ad57d7f98878ce7f80f79fff07effff80000000aaafc033356abc39bfc3c673fc07bcfff83f7fffc00000005557e0199ab55e1cc021e339fe03de7ffc1fbfffe00000002aabf00ccd5aaeee0a8eeffab0f19cff01ef3ffff00000001555f80666ad5755fd1878ce7f80f79fff07effff80000000aaafc033356ab807a8c3c673fc07bcfff83f7fffc00000005557e0199ab559dbb561e339fe03de7ffc1fbfffe00000002aabf00ccd5aaccd5ff0f19cff01ef3ffe0fdffff00000001555f80666ad1878ce7f80f79fff07effff80fffff9000000aaafc0333568b3356ac3c673fc07bcfff83f7fffc00000005557e0199ab161e339fe03de7ffc1fbfffe03ffff9c000002aabf00ccd58accd5ab0f19cff01ef3ffe0fdffff00000001555f80666a80878ce7f80f79fff07effff80ffffd5000000aaafc03335403bbfeac3c673fc07bcfff83f7fffc00000005557e0199aa0199ab561e339fe03de7ffc1fbffff54000002aabf00ccd500ccd5ab0f19cff01e01f01ef3ffe0fc000001555f80666a80666ad5878c80878ce7f80f79fff07e000000aaafc0322568b3356ac3c673fc07bcfff83f7fffc00000005557e0181884199ab561e339fe03de7ffc1fbfffe00000002aabf00c014a2eeffab0f19cff01ef3ffe0fdffff00000001555f80600a51666ad5878ce7f80f00fff07effff80000000aaafc0300528b3356ac00630c3c673fff83f7fffc00000005557e0180294599aa021e339fe03de7ffc1fbfffe00000002aabf00c01400ccd5ab0f19cff01ef3ffe0fdffff00000001555f8057ff86666ad5878ce7f80f79fff07effff80000000aaafc02bafe2b3356ac3c673fc07bcfff83f7fffc00000005554e7999ab560031861e339fe03de7ffc1fbfffe00000002aaa73cccd5aaffe73d0f19cff01ef3ffe0fdffff00000001555078666ad5878ce7f80f79fff078ffff80fffff9,
0xaaafc033356ac3c673fc07bcfd79bffff83f7fffc00000005557e0199ab561e339fe03de7eabdffffc1fbfffe00000002aabf00ccd5ab0f19cff01ef3f3ee75ffe0fdffff00000001555f80666ad5878ce7f80f79f80f7ffff07effff80000000aaafc033356ac3c673fc07b0fff83f7fffc07ffff38000005557e0199ab561e339fe03d87e03de7ffc1fbfffe00000002aabf00ccd5ab0f19cff01ea3ffe0fdffff01ffffaa000001555f80666ad5878ce7f80f51f80f79fff07effff80000000aaafc033356ac3c673fc07807ff83f7fffc07ffffc8000005557e0199ab561e339fe03c03f57fe7ffc1fbfffe00000002aabf00ccd5ab0f19cff01e01f01ef3ffe0fdfffff2000001555f80666ad5878ce7f7fff7f80f79fff07effff80000000aaafc033356ac3c673f7757ffc07bcfff83f7fffc00000005557e0199ab561e339f9fbb9fe03de7ffc1fbfffe00000002aabf00ccd5ab0f19cfcfddabf01ef3ffe0fdffff00000001555f80666ad5878ce7e7ee80f80f79fff07effff80000000aaafc033356ac3c673f3f74073f77bfc07bcfff83f0000005557e0199ab561e339f8039c7e03de7ffc1fbfffe00000002aabf00ccd5ab0f19cfc01ce3cfddefffe0fdffff00000001555f80666ad5878ce7dddfaaf80f79fff07effff80000000aaafc033356ac3c673ebe8336beff3fc07bcffffc00000005557e0199ab561e339f557f87e03de7ffc1fbfffe00000002aabf00ccd5ab0f19cfa01ec3f01ef3ffe0fdffff00000001555f80666ad5878ce7c7cee7f80f79fff07effff80000000aaafc033356ac3c673dddabffc07bcfff83f7fffc00000005557e0199ab561e339ebfc3ffe03de7ffc1fbfffe00000002aabf00ccd5ab0f19cf5f59fff01ef3ffe0fdffff00000001555f80666ad5878ce7a80079f80f79fff07effff80000000aaafc033356ac3c673cffad77c07bcfff83f7fffc00000005557e0199ab561e339e7e77bfe03de7ffc1fbfffe00000002aabf00ccd5ab0f19cf332afff01ef3ffe0fdffff00000001555f80666ad5878ce7999500f80f79fff07effff80000000aaafc033356ac3c673c440157c07bcfff83f7fffc00000005557e0199ab561e339e1e33ffe03de7ffc1fbfffe00000002aabf00ccd5ab0f19c3f01ef3ffe0fdffff01fffff2000001555f80666ad5878ce1878ce7f80f79fff07effff80000000aaafc033356ac3c662fc07bcfff83f7fffc07fffea8000005557e0199ab561e33161e339fe03de7ffc1fbfffe00000002aabf00ccd5ab0f1901f01ef3ffe0fdffff01ffffce000001555f80666ad5878c80d7dfe7f80f79fff07effff80,
0xaaaff3b00528b3356ac3c673fc07bcfff83f7fffc00000005557f8599ab561e339fe03de7ffc1fbfffe03ffff84000002aabfc2ccd5ab0018c30f19cff01ef3ffe0fdffff00000001555fd5666ad5878ce7f80f79fff07effff80fffff9000000aaafeab3356ac3c673fc07bcfff83f7fffc07ffff38000005557f5599ab561e339fe03de7ffc153fffe03ffff54000002aabfaaccd5ab0f19cff01ea3ffe0fdffff01ffffaa000001555fd5666ad5878ce7f80f51f80f79fff07effff80000000aaafeab3356ac3c673fc07807c07bcfff83f7fffc00000005557f5599ab561e339f9fbbdfe03de7ffc1fbfffe00000002aabfaaccd5ab0f19cfafbfeff01ef3ffe0fdffff00000001555fd5666ad5878ce7aaa02af80f79fff07effff80000000aaafeab3356ac3c673ccca957c07bcfff83f7fffc00000005557f5599ab561e3317e03de7ffc1fbfffe03ffff54000002aabfaaccd5ab0f198b0f19cff01ef3ffe0fdffff00000001555fd5666ad5878c80878ce7f80f79fff07effff80000000aaafeab3356ac00630c3c673fc07bcfff83f7fffc00000005557f5599ab55e1cc621e339fe03de7ffc1fbfffe00000002aabfaaccd5010f19cff01ef3ffe0fdffff01ffffaa000001555fd5666a80666ad5878ce7f80f79fff07effff80000000aaafeab00528b3356ac3c673fc07bcfff83f7fffc00000005557f4599ab561e339fe03de7ffc1fbfffe03ffff44000002aabfa2c014a2ccd5ab0f19cff01ef3ffe0fdffff00000001555fc5666ad5878ce7f80f79fff07effff80ffffc5000000aaafd533356ac3c673fc07bcfff83f7fffc07fffd50000005557ea999ab561e339e6654abe03de7ffc1fbfffe00000002aabf30ccd5ab0f19cff01ef3ffe0fdffff01ffff30000001555f98666ad5787318878ce7f80f79fff07effff80000000aaafc333356ac3c673fc07bcfff83f7fffc07fffc30000005557e01ddff561e339f9fbbdfe03de7ffc1fbfffe00000002aabf00ccd5abafbfcfcfddeff01ef3ffe0fdffff00000001555f80666ad5878ce7f80f79fff07effff80ffffe1000000aaafc033356ac3c673fc07bcfff83f7fffc07fffe88000005557e0199ab561e339fe03de7ffc1fbfffe03ffff14000002aabf00ccd5ab0f19cff01ef3ffe0fdffff01ffff54000001555f80666ad5878ce7f80f79fff07effff80ffff98000000aaafc033356ac3c673fc07bcfff83f7fffc07fffc30000005557e0199ab561e339fe03de7ffc1e3fffe03ffffe4000002aabf00ccd5ab0f19cff01ef3ffe0cdffff01ffffce000001555f80666ad5878ce7f80f79fff054ffff80ffffd5,
0xaaafffb00520b3356ac3c673fc07bcfff83f7fffc00000005557ffd80290599ab561e339fe03d87ffc1fbfffe00000002aabffec01482ccd58b0f19cff01ef3ffe0fdffff00000001555fff600a00878ce7f80f79fe6fd5fff07effff80000000aaafffb0050033356af3c773fc07bcfff83f7fffc00000005557ffd80280199ab560031861e339fffc1fbfffe00000002aabff2ccd5ab0f19cff01ef3ffe0fdffff01ffffce000001555ff9666ad5878ce7f80f79fff07effff80ffffd5000000aaaffcb3356ac3c673fc07bcfff83c7fffc07ffffc8000005557fe599ab561e339fe03c03ffc1fbfffe03ffffe4000002aabff2ccd5ab0f19cff01e01f01ef3ffe0fdffff00000001555ff9666ad5878ce7e7eef7f80f79fff07effff80000000aaaffcb3356ac3c673d550037c07bcfff83f7fffc00000005557fe599ab561e339e6654abe03de7ffc1fbfffe00000002aabff2ccd5ab0f19c3f01ef3ffe0fdffff01fffff2000001555ff9666ad5878ce1878ce7f80f79fff07effff80000000aaaffcb3356ac3c64043c673fc07bcfff83f7fffc00000005557fe599ab560031861e339fe03de7ffc1fbfffe00000002aabff2ccd5aaf0e6310f19cff01ef3ffe0fdffff00000001555ff9666ad1878ce7f80f79fff07effff80fffff9000000aaaffcb33568b3356ac3c673fc07bcfff83f7fffc00000005557fe599aa0199ab561e339fe03de7ffc1fbfffe00000002aabff2c014a2ccd5ab0f19cff01ef3ffe0fdffff00000001555fe7666ad5878ce7f80f79fff07effff80fffff9000000aaaff3b3356ac3c673fc07bcfff83f7fffc07fffea8000005557f9d99ab561e339fe03de7ffc19bfffe03ffff9c000002aabfceccd5ab0f19cff01ec3ffe0fdffff01ffffce000001555fe7666ad5878ce7f80f61f80f79fff07effff80000000aaaff3b3356ac3c673fc07807c07bcfff83f7fffc00000005557f9d99ab561e339f9fbbdfe03de7ffc1fbfffe00000002aabfceccd5ab0f19cf554031f01ef3ffe0fdffff00000001555fe7666ad5878ce799952af80f79fff07effff80000000aaaff3b3356ac3c6407c07bcfff83f7fffc07ffff38000005557f9d99ab561e32021e339fe03de7ffc1fbfffe00000002aabfceccd5ab0018c30f19cff01ef3ffe0fdffff00000001555fe7666ad5787318878ce7f80f79fff07effff80000000aaaff3b3356abbbffbc3c673fc07bcfff83f7fffc00000005557f9d99ab161e339fe03de7ffc1fbfffe03ffff9c000002aabfceccd58accd5ab0f19cff01ef3ffe0fdffff00000001555fe7666a80666ad5878ce7f80f79fff07effff80,
0xaaafffb3354033356ac3c673ccca807c07bcfff83f0000005557ffd99aa0199ab561e3387e03de7ffc1fbfffe00000002aabffeccd500ccd5ab0f198bf01ef3ffe0fdffff00000001555fff666a80666ad5860ce1f80f79fff07effff80000000aaafffb33540333568c3c673fc07bcfff83f7fffc00000005557ffd99aa0199ab161e339fe03de7ffc1fbfffe00000002aabffeccc528ccd5ab0f19cff01ef3ffe0fdffff00000001555fff666050666ad5878ce7f80f79fff078ffff80000000aaafffb3302233356ac3c673fc07bcfff8337fffc00000005557ffd982b461e32021e339fe03de7ffc1fbfffe00000002aabffecc158b0f19cff01e01f01ef3ffe0fdffff00000001555fff606255666ad5878ce7f80f79fff07effff80000000aaafffb031083f3deec3c673fc07bcfff83f7fffc00000005557ffd81880199ab561e339fe03de7ffc1fbfffe00000002aabffec014feccd5ab0f19cff01ef3ffe0fdffff00000001555fff600a79666ad5878ce7f80f79fff07effff80000000aaafffb0052ab3356ac3c673fc07bcfff83f7fffc00000005557ffd8029461e339fe03c03f9bf57ffc1fbfffe00000002aabffec014a30018c30f19cfccddebffe0fdffff00000001555fff600a517e7bdd878ce7f80f79fff07effff80000000aaafffb00528b3357fc3c673fc07bcfff83f7fffc00000005557ffd80294599ab579e3b9fe03de7ffc1fbfffe00000002aabffec014a2ccd5ab0f19cff01effffe0fdffff00000001555fff600a51666ad5878ce7f80f79fff078ffff80000000aaafffb00528b3356ac3c673fc07bcfff8337fffc00000005557ffd80294599ab561e339fe03de7ffc153fffe00000002aabffec014a2ccd5ab0f19cff01ef3ffe0a1ffff00000001555fff600a51666ad5878ce7f80f61fff07effff80000000aaafffb00528b3356ac3c673fc07a8fff83f7fffc00000005557ffd80294599ab561e339f8039c7ffc1fbfffe00000002aabffec014a2ccd5ab0f19c3f01ef3ffe0fdffff00000001555fff600a51666ad5878cc5f80f79fff07effff80000000aaafffb00528b3356ac3c660fc07bcfff83f7fffc00000005557ffd80294599ab560031879e3bdfffc1fbfffe00000002aabffec014a2ccd5ab0018c30f1901ffe0fdffff00000001555fff600a51666ad5800c00878ce7fff07effff80000000aaafffb00528b33568c3c673fc07bcfff83f7fffc00000005557ffd80294599ab161e339fe03de7ffc1fbfffe00000002aabffec014a2ccd5010f19cff01e01ffe0fdffff00000001555fff600a51666a80800c61878ce7fff07effff80,
0xaaafffb33562c3c673fc07bcfff83f7fffc07ffffc8000005557ffd99ab161e339fe03de7ffc1fbfffe03ffff54000002aabffeccd58b0f19cff01ef3ffe0fdffff01ffff8a000001555fff666ac5878ce7f80f79fff066ffff80ffffe7000000aaafffb33562c3c673fc07b0fff83f7fffc07ffff38000005557ffd99ab161e339fe03d87e03de7ffc1fbfffe00000002aabffeccd58b0f19cff01e01f01ef3ffe0fdffff00000001555fff666ac5878ce7e7eef7f80f79fff07effff80000000aaafffb33562c3c673f3f773fc07bcfff83f7fffc00000005557ffd99ab161e339e6654ebe03de7ffc1fbfffe00000002aabffeccd58b0f19cf332a55f01ef3ffe0fdffff00000001555fff666ac5878c80f80f79fff07effff80ffffe7000000aaafffb33562c3c64043c673fc07bcfff83f7fffc00000005557ffd99ab160031861e339fe03de7ffc1fbfffe00000002aabffeccd58af0e6310f19cff01ef3ffe0fdffff00000001555fff666ac5666ad5878ce7f80f79fff066ffff80000000aaafffb33562b3356ac3c673fc07b0fff83f7fffc00000005557ffd99ab1599ab561e3203e03de7ffc1fbfffe00000002aabffeccd5830f19cff01ef3ffe0fdffff01ffffc2000001555fff666ac1800c61878ce7f80f79fff07effff80000000aaafffb33560b3356ac3c673fc07bcfff83f7fffc00000005557ffd99aa4199ab561e339fe03de7ffc1fbfffe00000002aabffeccd508ccd5ab0f19cff01ef3ffe0fdffff00000001555fff666a80878ce7f80f79fff07effff80ffffd1000000aaafffb3354043c673fc07bcfff83f7fffc07fffe28000005557ffd99aa021e339fe03de7ffc153fffe03ffff54000002aabffeccd5010f19cff01ea3ffe0fdffff01ffffaa000001555fff666a80878ce7f80f51f80f79fff07effff80000000aaafffb3354043c673f3f76afc07bcfff83f7fffc00000005557ffd99aa021e339e6654abe03de7ffc1fbffff54000002aabffeccd5010f198bf01ef3ffe0fdffff01ffffaa000001555fff666a80878cc5878ce7f80f79fff07effff80000000aaafffb335403f3deec3c673fc07bcfff83f7fffc00000005557ffd99aa0199ab561e339fe03de7ffc1e3fffe00000002aabffeccd500ccd5ab0f19cff01ef3ffe0cdffff00000001555fff666a80666ad5878ce7f80f79fff054ffff80000000aaafffb3354033356ac3c673fc07b0fff83f7fffc00000005557ffd99aa0199ab561e339fe03d47ffc1fbfffe00000002aabffeccd500ccd5ab0f19cfc01ce3ffe0fdffff00000001555fff666a80666ad5878ce7e00e61fff07effff80,
0xaaafffb3356abff9c043c673fc07bcfff83f7fffc00000005557ffd99ab55f9effe1e339fe03de7ffc1fbfffe00000002aabffeccd5aafcf7310f19cff01ef3ffe0fdffff00000001555fff666ad57e7b80878ce7f80f79fff07effff80000000aaafffb3356abc3dacc3c673fc07bcfff83f7fffc00000005557ffd99ab55e1ccea1e339fe03de7ffc1fbfffe00000002aabffeccd5aaf0e6750f198bf01ef3ffe0fdffff00000001555fff666ad578731e878ce7f80f79fff07effff80000000aaafffb3356abc398f43c670fc07bcfff83f7fffc00000005557ffd99ab55e1cc621e339fe03de7ffc1e3fffe00000002aabffeccd5aaf0e6310f19cff01ef3ffe0cdffff00000001555fff666ad5787318878ce7f80f79fff054ffff80000000aaafffb3356abc398c43c673fc07b0fff83f7fffc00000005557ffd99ab55e1cc621e339fe03d47ffc1fbfffe00000002aabffeccd5aaf0e6310f19cfc01ce3ffe0fdffff00000001555fff666ad5787318878ce1f80f79fff07effff80000000aaafffb3356abc398c43c662fc07bcfff83f7fffc00000005557ffd99ab55e1cc621e3203e03de7ffc1fbffff9c000002aabffeccd5aaf0e6010f19cff01ef3ffe0fdffff30000001555fff666ad5787300878c80878ce7f80f79fff07e000000aaafffb3356abc05acc3c673fc07bcfff83f7fffc00000005557ffd99ab55e00de61e339fe03de7ffc1fbfffe00000002aabffeccd5aacff50d0f19cff01ef3ffe0fdffff00000001555fff666ad1878ce7f80f79fff07effff80ffffe7000000aaafffb33568c3c673fc07bcfff83f7fffc07fffea8000005557ffd99ab461e339fe03de7ffc1fbfffe03ffff44000002aabffeccd5a30f19cff01ef3ffe0f1ffff01fffff2000001555fff666ad1878ce7f80f00fff07effff80fffff9000000aaafffb33568c3c673fc07807c07bcfff83f7fffc00000005557ffd99ab461e339f9fbbdfe03de7ffc1fbfffe00000002aabffeccd5a30f19cf332a5df01ef3ffe0fdffff00000001555fff666ad1878ce799952af80f79fff07effff80000000aaafffb33568c3c670fc07bcfff83f7fffc07ffffc8000005557ffd99ab461e33861e339fe03de7ffc1fbfffe00000002aabffeccd5a30f19010f19cff01ef3ffe0fdffff00000001555fff666ad1800c61878ce7f80f79fff07effff80000000aaafffb33568bc398c43c673fc07bcfff83f7fffc00000005557ffd99ab4599ab561e339fe03de7ffc1e3fffe00000002aabffeccd5a2ccd5ab0f19cff01e01ffe0fdffff00000001555fff666ad1666ad5878ce1f80f79fff07effff80,
0xaaafffb3356ac3c64073f773fc07bcfff83f7fffc00000005557ffd99ab561e32027e77bfe03de7ffc1fbfffe00000002aabffeccd5ab0f19010f19cff01ef3ffe0f1ffff00000001555fff666ad5878c80878ce7f80f79fff066ffff80000000aaafffb3356ac3c64043c673fc07bcfff82a7fffc00000005557ffd99ab561e32021e339fe03d87ffc1fbfffe00000002aabffeccd5ab0f19010f19cff01ea3ffe0fdffff00000001555fff666ad5878c80878ce7e00e71fff07effff80000000aaafffb3356ac3c64043c673f00728fff83f7fffc00000005557ffd99ab561e32021e3387e03de7ffc1fbfffe00000002aabffeccd5ab0f19010f198bf01ef3ffe0fdffff00000001555fff666ad58784a6878ce7f80f79fff07effff80000000aaafffb3356ac3c03043c673fc07bcfff83c7fffc00000005557ffd99ab561e01121e339fe03de7ffc153fffe00000002aabffeccd5ab0c198bf01e01f01ef3ffe0fdffff00000001555fff666ad5818467878ce7f80f79fff07effff80000000aaafffb3356ac0c2114fcef7fc07bcfff83f7fffc00000005557ffd99ab560610021e339fe03de7ffc1fbfffe00000002aabffeccd5ab0018ff0f19cff01ef3ffe0fdffff00000001555fff666ad5800c79878ce7f80f79fff07effff80000000aaafffb3356ac00633c3c673fc07bcfff83f7fffc00000005557ffd99ab56003187e03c03fe3f9fffc1fbfffe00000002aabffeccd5ab0018c33f3bdff01ef3ffe0fdffff00000001555fff666ad5800c61878cfff80f79fff07effff80000000aaafffb3356ac00630c3c673fc07bffff83f7fffc00000005557ffd99ab560031861e339fe03de7ffc1e3fffe00000002aabffeccd5ab0018c30f19cff01ef3ffe0cdffff00000001555fff666ad5800c61878ce7f80f79fff060ffff80000000aaafffb3356ac00630c3c673fc07bcfff82a7fffc00000005557ffd99ab560031861e339fe03d87ffc1fbfffe00000002aabffeccd5ab0018c30f19cff01ea3ffe0fdffff00000001555fff666ad5800c61878ce7e00e71fff07effff80000000aaafffb3356ac00630c3c670fc07bcfff83f7fffc00000005557ffd99ab560031861e3317e03de7ffc1fbfffe00000002aabffeccd5ab0018c30f1901f01e01ffe0fdffff00000001555fff666ad5800c41878ce7f80f79fff07effff80000000aaafffb3356ac00620c3c673fc07a8fff83f7fffc00000005557ffd99ab560031061e3317e03de7ffc1fbfffe00000002aabffeccd5ab001801f01ef3ff1fcfffe0fdffff00000001555fff666ad57ff3ff878ce7f80f79fff07effff80,
0xaaafffb3356ac3c673ccca957c07bcfff82a7fffc00000005557ffd99ab561e339e6654abe03d87ffc1fbfffe00000002aabffeccd5ab0f19cf332a55f01ea3ffe0fdffff00000001555fff666ad5878ce799952ae00e71fff07effff80000000aaafffb3356ac3c673ccca807c07bcfff83f7fffd50000005557ffd99ab561e339e6035a7e03de7ffc1fbfffe00000002aabffeccd5ab0f19cf300af3f01ef3ffe0fdffff00000001555fff666ad5878ce787fc86f80f79fff07effff80000000aaafffb3356ac3c670fc07bcfff83f7fffc07ffff38000005557ffd99ab561e3387e03de7ffc1fbfffe03ffff84000002aabffeccd5ab0f19c3f01ef3ffe0fdffff01ffffaa000001555fff666ad5878ce1f80f79fff078ffff80fffff9000000aaafffb3356ac3c670fc07807ff83f7fffc07ffffc8000005557ffd99ab561e3387e03c03e03de7ffc1fbfffe00000002aabffeccd5ab0f19c3cfddeff01ef3ffe0fdffff00000001555fff666ad5878ce1e7eef5f80f79fff07effff80000000aaafffb3356ac3c670ccca957c07bcfff83f7fffc00000005557ffd99ab561e33861e339fe03de7ffc1e3fffe00000002aabffeccd5ab0f19c30f19cff01e01ffe0fdffff00000001555fff666ad5878cc5f80f79fff07effff80fffff9000000aaafffb3356ac3c662fc07bcfff83f7fffc07ffff38000005557ffd99ab561e3317e03de7ffc1fbfffe03ffff14000002aabffeccd5ab0f198bf01ef3ffe0a9ffff01ffffaa000001555fff666ad5878cc5f80f51fff07effff80ffffd5000000aaafffb3356ac3c662fc07a8fc07bcfff83f7fffc00000005557ffd99ab561e3317e03c03e03de7ffc1fbfffe00000002aabffeccd5ab0f198bcfddeff01ef3ffe0fdffff00000001555fff666ad5878cc5e7eed5f80f79fff07effff80000000aaafffb3356ac3c662ccca957c07bcfff83f7fffc00000005557ffd99ab561e33161e339fe03de7ffc153fffe00000002aabffeccd5ab0f198b0f19cff01ea3ffe0fdffff00000001555fff666ad5878cc1f80f79fff07effff80ffffd1000000aaafffb3356ac3c660c3c673fc07bcfff83f7fffc00000005557ffd99ab561e328a1e339fe03de7ffc1fbfffe00000002aabffeccd5ab0f190d0f19cff01ef3ffe0fdffff00000001555fff666ad5878c80f80f79fff07effff80ffffe1000000aaafffb3356ac3c6407c07bcfff83f7fffc07fffe28000005557ffd99ab561e3203e03de7ffc19bfffe03ffff9c000002aabffeccd5ab0f1901f01ec3ffe0fdffff01ffffce000001555fff666ad5878c80f80f61f80f79fff07effff80,
0xaaafffb3356ac3c673fc07807ff83f7fffc07ffff08000005557ffd99ab561e339fe03c03ffc1fbfffe03ffff44000002aabffeccd5ab0f19cff01e01ffe0f1ffff01fffff2000001555fff666ad5878ce7f80f00f80f79fff078ffff80000000aaafffb3356ac3c673fc07807c07bcfff8337fffc00000005557ffd99ab561e339fe03c03e03de7ffc153fffe00000002aabffeccd5ab0f19cff01e01f01ec3ffe0fdffff00000001555fff666ad5878ce7f80f00f80f51fff07effff80000000aaafffb3356ac3c673fc00307c07bcfff8337fffc00000005557ffd99ab561e339fe00143e03de7ffc153fffe00000002aabffeccd5ab0f19cfcfddeff01ef3ffe0f1ffff00000001555fff666ad5878ce7e7eef7f80f79fff066ffff80000000aaafffb3356ac3c673f3f77bfc07bcfff82a7fffc00000005557ffd99ab561e339f9fbbdfe03d87ffc1fbfffe00000002aabffeccd5ab0f19cfcfddeff01ea3ffe0fdffff00000001555fff666ad5878ce7e7eef1f80f79fff07effff80000000aaafffb3356ac3c673f3c768fc07bcfff83f7fffc00000005557ffd99ab561e339f99bb87e03de7ffc1fbfffe00000002aabffeccd5ab0f19cfc01ce3ffe0fdffff01fffff2000001555fff666ad5878ce7e00e71fff07effff80fffff1000000aaafffb3356ac3c673f00738fff83f7fffc07ffff38000005557ffd99ab561e339f8039c7ffc1fbfffe03ffff54000002aabffeccd5ab0f19cfc01ce3f01e01ffe0fdffff00000001555fff666ad5878ce7e00e71e7ee80fff07effff80000000aaafffb3356ac3c673f00730fc07bcfff83f7fffc00000005557ffd99ab561e339f8039879fbb9fffc1fbfffe00000002aabffeccd5ab0f19cfc01ca3f01ef3ffe0fdffff00000001555fff666ad5878ce7e00e51e7eed5fff07effff80000000aaafffb3356ac3c673f007007c07bcfff83f7fffc00000005557ffd99ab561e339f8038038039c7ffc1fbfffe00000002aabffeccd5ab0f19cf3febfff01ef3ffe0fdffff00000001555fff666ad5878ce79ff580f80f79fff07effff80000000aaafffb3356ac3c673cfcefffc07bcfff83f7fffc00000005557ffd99ab561e339e7e76abe03de7ffc1fbfffe00000002aabffeccd5ab0f19cf3f3b01f01ef3ffe0fdffff00000001555fff666ad5878ce7999d6bf80f79fff07effff80000000aaafffb3356ac3c673ccca9d7c07bcfff83f7fffc00000005557ffd99ab561e339e6654bbe03de7ffc1fbfffe00000002aabffeccd5ab0f19cf332a55f01ef3ffe0f1ffff00000001555fff666ad5878ce799952af80f79fff066ffff80,
0xaaafffb3356ac3c673fc07bffff83f7fffc07ffffc8000005557ffd99ab561e339fe03de7ffc1fbfffeabffff54000002aabffeccd5ab0f19cff01ef3ffe0fdffff31ffffce000001555fff666ad5878ce7f80f79fff07effff86fffff9000000aaafffb3356ac3c673fc07bcfff83f7fffc07fffe08000005557ffd99ab561e339fe03de7ffc1fbfffe03fffee8000002aabffeccd5ab0f19cff01ef3ffe0fdffff01ffff5c000001555fff666ad5878ce7f80f79fff07effff80ffff9e000000aaafffb3356ac3c673fc07bcfff83f7ffbdf7fffc00000005557ffd99ab561e339fe03de7ffc1e3fffe03ffff9c000002aabffeccd5ab0f19cff01ef3ffe0f1ffff01ffffaa000001555fff666ad5878ce7f80f79fff078fffafdffff80000000aaafffb3356ac3c673fc07bcfff8337fffc07ffffc8000005557ffd99ab561e339fe03de7ffc19bfffe03ffff54000002aabffeccd5ab0f19cff01ef3ffe0c1ffff01ffffc2000001555fff666ad5878ce7f80f79fff054ffff80fffff9000000aaafffb3356ac3c673fc07bcfff82a7fffc07ffff38000005557ffd99ab561e339fe03de7ffc153fffdf7fffe00000002aabffeccd5ab0f19cff01ef3ffe0a1ffff01ffffa2000001555fff666ad5878ce7f80f79fff044ffff80ffffc5000000aaafffb3356ac3c673fc07bcfcfbbffff83f7fffc00000005557ffd99ab561e339fe03de7e7dc03ffc1fbfffe00000002aabffeccd5ab0f19cff01ef3f33e55ffe0fdffff00000001555fff666ad5878ce7f80f79f87f18fff07effff80000000aaafffb3356ac3c673fc07b0fff83f7fffc07ffffc8000005557ffd99ab561e339fe03d87ffc1fbfffe03ffff84000002aabffeccd5ab0f19cff01ec3ffe0fdffff01ffffaa000001555fff666ad5878ce7f80f61fff066ffff80ffffe7000000aaafffb3356ac3c673fc07b0ff37fafff83f7fffc00000005557ffd99ab561e339fe03d87e03de7ffc19bfffe00000002aabffeccd5ab0f19cff01ea3ffe0fdffff01fffff2000001555fff666ad5878ce7f80f51fff07effff80ffffe7000000aaafffb3356ac3c673fc07a8fff83f7fffc07fffe88000005557ffd99ab561e339fe03d47ffc153fffe03ffff54000002aabffeccd5ab0f19cff01ea3ff1fefffe0fdffff00000001555fff666ad5878ce7f80f51f80f79fff054ffff80000000aaafffb3356ac3c673fc07a0fff83f7fffc07fffe28000005557ffd99ab561e339fe03d07e03de7ffc1fbfffe00000002aabffeccd5ab0f19cff01e51f01ef3ffe0fdffff00000001555fff666ad5878ce7f80f18f80f79fff07effff80,
0x1666ad5878ce7d7dfe7f80f79fd5ff9fff07effff80000000b3356ac00630c3c673eaaff0fc07bcfff83f7fffc0000000599ab55ddff561e339fe03de7f57fe7ffc1fbfffe00000002ccd5aaeeffab0f19cfafbfcff01ef3ffe0fdffff00000001600a51666ad5755fd1878ce7f80f79fff07effff80000000aaafffc3c673f3376afc07807c07bcfff83f7fffc00000005557ffe0031861e339f99bb57e03de7ffc1fbfffe00000002aabfff0018010f19cfccddabf01ef3ffe0fdffff00000001555fff7e7bdd878ce7e7eef7f80f79fff07effff80000000aaafffb3357fc3c673fc07bcfff83f7fffc07fffea8000005557ffd99ab579e3b9fe03c03e03de7ffc1fbfffe00000002aabffeccd5ab3f3bdfcfddeff01ef3ffe0fdffff00000001555fff666ad5878cfff80f79fff07effff80ffffe7]

def pagesParent7 : List Nat := [0x80003faaafffb3354033356ac3c673fc07bcfff83f00000040001fd557ffd80294599ab561e339fe03de7ffc1f80000020000feaabf00ccd5ab0f19cff01ef3ffe0fdffff0000000100007f07f086555fff666ad5878ce7fff07effff8000000080003f83f8432aafffb3356ac3c673fc07bcfff83f00000040001fc182315557ffd99ab561e339fe03de7ffc1f80000020000f2aabffeccd5ab0f19cff01ef3ffe0fdffff0000000100007900007f555fff666ad5878ce7f80f79fff07e000000800033aaafffb3356ac3c673fc07bcfff83f7fffc0000000400019c0001fd557ffd99ab561e339fe03de7ffc1f80000020000aaaabffeccd5ab0f19cff01ef3ffe0fdffff0000000100005500007f555fff666ad5878ce7f80f79fff07e0000008000152aafffb3356ac3c673fc07bcfff83f7fffc00000004000061557ffd99ab561e339fe03de7ffc1fbfffe0000000200000caabffeccd5ab0f19cff01ef3ffe0fdffff00000000000001666ad5878ce7aaa07ff80f79fff07effff80000000000000aaafffbc398c4cca957c07bcfff83f7fffc00000000000005557ffd99ab561e339fe03de7ffc1e3fffe00000000000002aabffeccd5ab0f19cff01ef3ffe0cdffff00000000000001555fff666ad5878ce7f80f79fff054ffff80000000000000aaafffb3356ac3c673fc07b0fff83f7fffc00000000000005557ffd99ab561e339fe03d47ffc1fbfffe00000000000002aabffeccd5ab0f19cfc01ce3ffe0fdffff00000000000001555fff666ad5878ce1f80f79fff07effff80000000000000aaafffb3356ac3c662fc07bcfff83f7fffc00000000000005557ffd99ab461e339fe03de7ffc1fbfffe00000000000002aabffeccd58b0f19cff01ef3ffe0fdffff00000000000001555ff9666ad5878ce7f80f79fff07effff80000000000000aaaff3b3356ac3c673fc07bcfff83f7fffc00000000000005557f5599ab561e339fe03de7ffc1fbfffe00000000000002aabf010f19cf332a55f01ef3ffe0fdffff00000000000001555f80666ad5787318f80f79fff07effff8000000000000083f8432aafffc3c673ccca957ff83f7fffc000000000000041fc219557ffd99ab55e1cc63ffc1fbfffe000000000000020fe10caabf00ccd5ab0f19cfffe0fdffff000000000000010608c5555fffe7eef7f80f79fff07effff8000000000000080003faaafffc3c673ccca957c07bcfff83f00000000000040001fd557ffd99ab55e1cc63e03de7ffc1f80000000000020000feaabf00ccd5ab0f19cff01ef3ffe0fc00000000000100007f07f086555fff666ad5878ce7fff07e,
0x83f8432aafffb3356ac3c673fff83f7fffc07fffc300000041fc219557ffd99ab561e339fe03c03ffc1fbfffe000000020fe10caabffeccd5ab0f19cfcfddefffe0fdffff0000000107f086555fff666ad5878ce799952afff07effff8000000083f8432aafffb3356ac3c64043c673fff83f7fffc000000041fc219557ffd99ab560031861e339fffc1fbfffe000000020fe10caabffeccd5aaf0e631f01ef3ffe0fdffff0000000107f086555fff666ad5787318878ce7fff07effff8000000083f8432aafffb3354033356ac3c673fff83f7fffc000000041fc219557ffd80294599ab561e339fffc1fbfffe000000020fe10caabf00ccd5ab0f19cff01ef3ffe0fdffff0000000107f080555fff666ad5878ce7f80f79fff07effff8000000083f84003f8432aafffb3356ac3c673fff83f7fffc00000004182315557ffe1e339f9fbbdfe03de7ffc1fbfffe000000020c118aaabfff0f19cf332a55f01ef3ffe0fdffff000000010608c5555fff666ad5e7eef7f80f79fff07effff80000000830462aaafffb3356ac3c6407c07bcfff83f7fffc00000004182315557ffd99ab56003187e03de7ffc1fbfffe000000020c118aaabffeccd5aaf0e631f01ef3ffe0fdffff000000010608c5555fff666a80878ce7f80f79fff07effff80000000830462aaafffb00528c3c673fc07bcfff83f7fffc00000004182315557e0199ab561e339fe03de7ffc1fbfffe000000020c118a0fe10caabffeccd5ab0f19cfffe0fdffff00000001060880555fff666ad5878ce7f80f79fff07effff800000008286402aafc033356ac3c673fc07bcfff83f7fffc00000004002105557ffd99ab561e339fe03de7ffc1fbfffe000000020000feaabfff0f19cf332a55f01ef3ffe0fdffff0000000100007f555fff666ad5878ce7f80f79fff07efffff900000080003faaafffb3356ac3c673fc07bcfff83f7ffff380000040001fd557ffd99ab561e339fe03de7ffc1fbffff540000020000feaabffeccd5ab0f19cff01ef3f01effffe0fc00000100007f555fff666ad5878ce7f80f00f80f79fff07e00000080003faaafffb3356ac3c673f3f77bfc07bcfff83f00000040001fd557ffd99ab561e339e6654abe03de7ffc1f80000020000feaabffeccd5ab0f19cf0f19fff01ef3ffe0fc00000100007f555fff666ad5878c80878ce7f80f79fff07e00000080003faaafffb3356ac00630c3c673fc07bcfff83f00000040001fd557ffd99ab55e1cc63e03de7ffc1fbfffe000000020000feaabffeccd5aaf0e6310f19cff01ef3ffe0fc00000100007f555fff666ad5666aff878ce7f80f79fff07e,
0xaaafffb33562c3c673fc07bcfff83f7fffc07ffff38000005557ffd99ab1599ab561e339fe03de7ffc1fbfffe00000002aabffeccd5010f19cff01ef3ffe0fdffff01ffffaa000001555fff666a80878ce799952af80f79fff07effff80000000aaafffb3354033356ac3c673fc07bcfff83f7fffea8000005557ffd99aa0199ab55e1cc63e03de7ffc1fbfffe00000002aabffec0c420ccd5ab0f19cff01ef3ffe0fdffff00000001555fff606210666ad5787318f80f79fff07effff80000000aaafffb00528c3c673ccca957c07bcfff83f7fffc00000005557ffd80294599ab561e339fe03c03ffc1fbfffe00000002aabffec014a2ccd5ab0018c30f19cfffe0fdffff00000001555fff600a51666ad5787318f80f79fff07effff80000000aaafffb00528b3354043c673fc07bcfff83f7fffc00000005557ffd80280199ab561e339fe03de7ffc1fbfffe00000002aabff2ccd5ab0f19cff01ef3ffe0fdffff01fffff2000001555fe7666ad5878ce7f80f79fff07effff80ffffe7000000aaafeab3356ac3c673fc07bcfff83f7fffc07fffea8000005557e0199ab561e339fe03de7ffc1fbfffe03ffffe4000002aabf00ccd5ab0f19cff01ef3ffe0fdffff01ffffce000001555f80666ad5878ce7f80f79fff07effff80ffffd5000000aaafc033356ac3c673fc07bcfeaffcfff83f7fffc00000005557e0199ab561e339fe03c03e03de7ffc1fbfffe00000002aabf00ccd5ab0f19cfcfddeff01ef3ffe0fdffff00000001555f80666ad5878ce7d7dfe7f80f79fff07effff80000000aaafc033356ac3c673d5503ffc07bcfff83f7fffc00000005557e0199ab561e339e6654abe03de7ffc1fbfffe00000002aabf00ccd5ab0f19010f19cff01ef3ffe0fdffff00000001555f80666ad5800c61878ce7f80f79fff07effff80000000aaafc033356abc398c43c673fc07bcfff83f7fffc00000005557e0199ab55ddff561e339fe03de7ffc1fbfffe00000002aabf00ccd500ccd5ab0f19cff01ef3ffe0fdffff00000001555f80600a51666ad5878ce7f80f79fff07effff80000000a807802aafc033356ac3c673fc07bcfff83f7fffc00000005112a01557e0199ab561e339fe03de7ffc1fbfffe00000002302210aabffeccd5ab0f19cff01ef3ffe0fdffff0000000107f0ff555fff666ad5878ce7f80f79fff07effff8000000083f8432aafffc3c673ccca957c07bcfff83f7fffc000000041fc219557ffd99ab561e339fffc1fbfffe03ffffe40000020fe10caabffeccd5ab0f19cfffe0fdffff01ffffce00000107f086555fff666ad5878ce7fff07effff80ffffd5,
0xaaafffb3356ac3c673fc07807c07bcfff83f7ffffc8000005557ffd99ab561e339f9fbb9fe03de7ffc1fbfffe00000002aabffeccd5ab0f19cfcfddabf01ef3ffe0fdffff00000001555fff666ad5878ce7e7ee80f80f79fff07effff80000000aaafffb3356ac3c673f00738fc07bcfff83f7fffc00000005557ffd99ab561e339f8039c79fbbdfffc1fbfffe00000002aabffeccd5ab0f19cf3feb5df01ef3ffe0fdffff00000001555fff666ad5878ce79f9deff80f79fff07effff80000000aaafffb3356ac3c673cccabffc07bcfff83f7fffc00000005557ffd99ab561e339e665403e03de7ffc1fbfffe00000002aabffeccd5ab0f19cf0f19fff01ef3ffe0fdffff00000001555fff666ad5878ce1f80f79fff07effff80fffff9000000aaafffb3356ac3c670c3c673fc07bcfff83f7fffc00000005557ffd99ab561e3317e03de7ffc1fbfffe03ffff54000002aabffeccd5ab0f198b0f19cff01ef3ffe0fdffff00000001555fff666ad5878c80f80f79fff07effff80ffffe7000000aaafffb3356ac3c64043c673fc07bcfff83f7ffff38000005557ffd99ab561e32021e339fe03c03e03de7ffc1f8000002aabffeccd5ab0308450f19cff01ef3ffe0fdffff00000001555fff666ad5800c61878ce7f80f00fff07effff80000000aaafffb3356ac00630c3c6407c07bcfff83f7fffc00000005557ffd99ab560030021e339fe03de7ffc1fbfffe00000002aabffeccd5aaffe73d0f19cff01ef3ffe0fdffff00000001555fff666ad57e7bdd878ce7f80f79fff07effff80000000aaafffb3356abc39bfc3c673fc07bcfff83f7fffc00000005557ffd99ab55e1cc63e03de7ffc1fbfffe03ffffe4000002aabffeccd5aaf0e631f01ef3ffe0fdffff01ffffce000001555fff666ad5787318f80f79fff07effff80ffffd5000000aaafffb3356abc398c7c07bcfff83f7fffc07fffcc0000005557ffd99ab55e1cc63e03c03e03de7ffc1fbfffe00000002aabffeccd5aaf0e631cfddeff01ef3ffe0fdffff00000001555fff666ad578731899952af80f79fff07effff80000000aaafffb3356abc398c43c6407c07bcfff83f7fffc00000005557ffd99ab55e1cc62003187e03de7ffc1fbfffe00000002aabffeccd5aaf0e630fcf7bbf01ef3ffe0fdffff00000001555fff666ad5787300878ce7f80f79fff07effff80000000aaafffb3356abc39803c398c7c07bcfff83f7fffc00000005557ffd99ab5599abfe1e339fe03de7ffc1fbfffe00000002aabffeccd5a30f19cff01ef3ffe0fdffff01fffff2000001555fff666ad1666ad5878ce7f80f79fff07effff80,
0x80003faaafffb3356abc398c43c673fc07bcfff83f7fffc040001fd557ffd99ab5599abfe1e339fe03de7ffc1fbfffe020000feaabffeccd500ccd5ab0f19cff01ef3ffe0fdffff0100007f555fff600a51666ad5878ce7f80f79fff07effff8080003f83f8432aafffb3356ac3c673fc07bcfff83f7fffc040001fc182315557ffd99ab561e339fe03de7ffc1fbfffe020000f20000feaabffeccd5ab0f19cff01ef3ffe0fdffff0100006700007f555fff666ad5878ce7f80f79fff07effff8080002a80003faaafffb3356ac3c673fc07bcfff83f7fffc040000a9557ffd99ab561e339fe03de7ffc1fbfffe03ffff56000030aabffeccd5ab0f19cff01ef3ffe0fdffff01ffffcf000006555fff666ad5878ce7f80f79fff07effff80fffff9000000aaafffc3c673ccca957c07bcfff83f7fffc07ffffc8000005557ffe1e339e6654abe03de7ffc1fbfffe03ffff9c000002aabfff0f19cf332a55f01ef3ffe0fdffff01ffffaa000001555fff878ce799952af80f79fff07effff80ffffaa000000aaafffc3c673ccca957c07807c07bcfff83f7fffc00000005557ffe1e339e6654ab9fbbdfe03de7ffc1fbfffe00000002aabfff0f19cf332a553f3bdff01ef3ffe0fdffff00000001555fff878ce799950099952af80f79fff07effff80000000aaafffc3c64043c673ccca957c07bcfff83f7fffc00000005557ffe06108a1e339e6654abe03de7ffc1fbfffe00000002aabfff0018c30f19cf332a55f01ef3ffe0fdffff00000001555fff787318878ce799952af80f79fff07effff80000000aaafffb3356ac3c673fc07bcfff83f7fffc07ffff08000005557ffd99ab561e339fe03de7ffc1fbfffe03ffff44000002aabffeccd5ab0f19cff01ef3ffe0fdffff01ffff8a000001555fff666ad5878ce7f80f79fff07effff80ffffaa000000aaafffb3356ac3c673fc07bcfff83f7fffc07fffcc0000005557ffd99ab561e339fe03de7ffc1fbfffe03fffe18000002aabffeccd5ab0f19cff01ef3ffe0f1ffff01fffff2000001555fff666ad5878ce7f80f79fff066ffff80ffffe7000000aaafffb3356ac3c673fc07bcfff82a7fffc07fffea8000005557ffd99ab561e339fe03de7e7dcebffc1fbfffe00000002aabffeccd5ab0f19cff01ef3f01effffe0fdffff00000001555fff666ad5878ce7f80f61fff07effff80ffffe7000000aaafffb3356ac3c673fc07b0fc07bcfff83f7fffc00000005557ffd99ab561e339fe03d47ffc1fbfffe03ffff54000002aabffeccd5ab0f19cff01ea3f01ef3ffe0fdffff00000001555fff666ad5878ce7f80f00fff07effff80fffff9,
0x83f8432aafffb3356ac3c673fc07bcfff83f7fffc07fffc341fc219557ffd99ab561e339fe03c03e03de7ffc1fbfffe020fe10caabffeccd5ab0f19cfcfddeff01ef3ffe0fdffff0107f086555fff666ad5878ce799952af80f79fff07effff8083f8432aafffb3356ac3c64043c673fc07bcfff83f7fffc041fc219557ffd99ab560031861e339fe03de7ffc1fbfffe020fe10caabffeccd5aaf0e6310f19cff01ef3ffe0fdffff0107f086555fff666a80666ad5878ce7f80f79fff07effff8083f8432aafffb00528b3356ac3c673fc07bcfff83f7fffc041fc2001fc219557ffd99ab561e339fe03de7ffc1fbfffe020c118aaabffeccd5ab0f19cff01ef3ffe0fdffff01fffff30608c5555fff666ad5878ce7f80f79fff07effff80ffffe7830462aaafffb3356ac3c673fc07bcfff83f7fffc07fffeac182315557ffd99ab561e339fe03de7ffc1fbfffe03ffff160c118aaabffeccd5ab0f19cff01ef3f3ee75ffe0fdffff010608c5555fff666ad5878ce7f80f00f80f79fff07effff80830462aaafffb3356ac3c673f3f77bfc07bcfff83f7fffc04182315557ffd99ab561e339e6654abe03de7ffc1fbfffe020c118aaabffeccd5ab0f19010f19cff01ef3ffe0fdffff010608c5555fff666ad5800c61878ce7f80f79fff07effff80830462aaafffb3356abc398c43c673fc07bcfff83f7fffc04182315557ffd99aa0199ab561e339fe03de7ffc1fbfffe020c118aaabffec014a2ccd5ab0f19cff01ef3ffe0fdffff010608c507f086555fff666ad5878ce7f80f79fff07effff808304402aafffb3356ac3c64043c673fc07bcfff83f7fffc04182201557ffd99aa0199ab561e339fe03de7ffc1fbfffe020c11000c118aaabffeccd5ab0f19cff01ef3ffe0fdffff01000841555fff666ad5800c61878ce7f80f79fff07effff80800420aaafffb00528b3356ac3c673fc07bcfff83f7fffc04002104182315557ffd99ab561e339fe03de7ffc1fbfffe020000feaabffeccd5ab0f19cff01ef3ffe0fdffff01fffff300007f555fff666ad5878ce7f80f79fff07effff80ffffe780003faaafffb3356ac3c673fc07bcfff83f7fffc07fffeac0001fd557ffd99ab561e339fe03de7e03dffffc1fbfffe020000feaabffeccd5ab0f19cff01e01f01ef3ffe0fdffff0100007f555fff666ad5878ce7e7eef7f80f79fff07effff8080003faaafffb3356ac3c673ccca957c07bcfff83f7fffc040001fd557ffd99ab561e339e1e33ffe03de7ffc1fbfffe020000feaabffeccd5ab0f19010f19cff01ef3ffe0fdffff0100007f555fff666ad5800c61878ce7f80f79fff07effff80,
0xaaafffb3356abc398c43c64043c673fc07bcfff83f7fffc05557ffd99ab55e1cc620031861e339fe03de7ffc1fbfffe02aabffeccd5aaf0e630fcf7bb0f19cff01ef3ffe0fdffff01555fff666ad5787300787318878ce7f80f79fff07effff80aaafffb33568b3356ac3c673fc07bcfff83f7fffc07ffffcd557ffd99ab1599ab561e339fe03de7ffc1fbfffe03ffff9eaabffeccd500ccd5ab0f19cff01ef3ffe0fdffff01fffff3555fff666a80666ad5878ce7f80f79fff07effff80ffffe7aaafffb3354033356ac3c673fc07bcfff83f7fffc07fffead557ffd99aa0199ab561e339fe03de7f9bfe7ffc1fbfffe02aabffeccd500ccd5ab0f19cff01e01f01ef3ffe0fdffff01555fff666a80666ad5878ce7e7eef7f80f79fff07effff80aaafffb3354033356ac3c673f3f773fc07bcfff83f7fffc05557ffd99aa0199ab561e339e6655ffe03de7ffc1fbfffe02aabffeccd500ccd5ab0f19cf332a55f01ef3ffe0fdffff01555fff666a80666ad5878c80878ce7f80f79fff07effff80aaafffb3354033356ac00630c3c673fc07bcfff83f7fffc05557ffd99aa0199ab55e1cc621e339fe03de7ffc1fbfffe02aabffec0c420ccd5aaf0e6310f19cff01ef3ffe0fdffff01555fff600a51666ad5878ce7f80f79fff07effff80fffff9aaafffb00528b3356ac3c673fc07bcfff83f7fffc07ffff3d557ffd80294599ab561e339fe03de7ffc1fbfffe03ffff56aabffec014a2ccd5ab0f19cff01ef3ffe0fdffff01ffffa3555fff600a51666ad5878ce7f80f00f80f79fff07effff80aaafffb00528b3356ac3c673f3f77bfc07bcfff83f7fffc05557ffd80294599ab561e339f9e3bdfe03de7ffc1fbfffe02aabffec014a2ccd5ab0f19cf3feb5df01ef3ffe0fdffff01555fff600a51666ad5878ce799952af80f79fff07effff80aaafffb00528b3356ac3c64043c673fc07bcfff83f7fffc05557ffd80294599ab560031861e339fe03de7ffc1fbfffe02aabffec014a2ccd5aaf0e6310f19cff01ef3ffe0fdffff01555fff600a51666a80666ad5878ce7f80f79fff07effff80aaafffb0050033356ac3c673fc07807c07bcfff83f7fffc05557ffd80280199aa0199ab561e339fe03de7ffc1fbfffe02aabffec01400c014a2ccd5ab0f19cff01ef3ffe0fdffff01181108555fff666ad5878ce7e7eef7f80f79fff07effff8083f87faaafffb3356ac3c673fc07807c07bcfff83f7fffc041fc219557ffd99ab561e339fe03de7ffc1fbfffe03ffffe60fe10caabffeccd5ab0f19cff01ef3ffe0fdffff01ffffcf07f086555fff666ad5878ce7f80f79fff07effff80ffffd5,
0xaaafffb3356ac3c673ccca957c07bcfff83f7fffc07ffffcd557ffd99ab561e339e6654abe03de7ffc1fbfffe03ffff9eaabffeccd5ab0f19cf332a55f01ef3ffe0fdffff01ffffab555fff666ad5878ce799952af80f79fff07effff80ffffaaaaafffb3356ac3c673ccca957c07807c07bcfff83f7fffc05557ffd99ab561e339e6654ab9fbbdfe03de7ffc1fbfffe02aabffeccd5ab0f19cf332a553f3bdff01ef3ffe0fdffff01555fff666ad5878ce799950099952af80f79fff07effff80aaafffb3356ac3c670c3c673fc07bcfff83f7fffc07ffffcd557ffd99ab561e33161e339fe03de7ffc1fbfffe03ffff56aabffeccd5ab0f19010f19cff01ef3ffe0fdffff01fffff3555fff666ad5878c80878ce7f80f79fff07effff80ffffe7aaafffb3356ac3c64043c673fc07bcfff83f7fffc07fffead557ffd99ab561e32021e339fe03de7fe3fe7ffc1fbfffe02aabffeccd5ab0f19010f19cff01e01f01ef3ffe0fdffff01555fff666ad5878c80878ce7e7eef7f80f79fff07effff80aaafffb3356ac3c64043c673f3f76afc07bcfff83f7fffc05557ffd99ab561e32021e339e6654abe03de7ffc1fbfffe02aabffeccd5ab0308450f19cf332a55f01ef3ffe0fdffff01555fff666ad5800c61878ce7f80f79fff07effff80fffff9aaafffb3356ac00630c3c673fc07bcfff83f7fffc07ffff3d557ffd99ab560031861e339fe03de7ffc1fbfffe03ffff86aabffeccd5ab0018c30f19cff01ef3ffe0fdffff01ffffab555fff666ad5800c61878ce7f80f00f80f79fff07effff80aaafffb3356ac00630c3c673f3f77bfc07bcfff83f7fffc05557ffd99ab560031861e339f99bbd7e03de7ffc1fbfffe02aabffeccd5ab0018c30f19cf332a55f01ef3ffe0fdffff01555fff666ad5800c61878c80878ce7f80f79fff07effff80aaafffb3356ac0060043c673fc07807c07bcfff83f7fffc05557ffd99ab560030021e32021e339fe03de7ffc1fbfffe02aabffeccd5ab0018010018c30f19cff01ef3ffe0fdffff01555fff666ad57ff39e800c61878ce7f80f79fff07effff80aaafffb3356abc39bfc3c64043c673fc07bcfff83f7fffc05557ffd99ab55e1cc621e339fe03de7ffc1fbfffe03ffffe6aabffeccd5aaf0e6310f19cff01ef3ffe0fdffff01ffffcf555fff666ad5787318878ce7f80f79fff07effff80ffffd5aaafffb3356abc398c43c673fc07bcfff83f7fffc07fffcc5557ffd99ab55e1cc621e339fe03c03e03de7ffc1fbfffe02aabffeccd5aaf0e6310f19cfcfddeff01ef3ffe0fdffff01555fff666ad5787318878ce799952af80f79fff07effff80,
0xaaafffb3356ac3c673fc07bcfff83f7fffc07ffff3fffffcd557ffd99ab561e339fe03de7ffc1fbfffe03ffff57ffffe6aabffeccd5ab0f19cff01ef3ffe0fdffff01ffffabffffcf555fff666ad5878ce7f80f61f80f79fff07effff80ffffe7aaafffb3356ac3c673fc07a8fc07bcfff83f7fffc07fffead557ffd99ab561e339fe03c03e03de7ffc1fbfffe03ffffe6aabffeccd5ab0f19cff01e01f01ef3ffe0fdffff01ffffcf555fff666ad5878ce7f80f00f80f79fff07effff80ffffd5aaafffb3356ac3c673fc07807c07bcffc7f3fff83f7fffc05557ffd99ab561e339fe03c03e03de7f9bf57ffc1fbfffe02aabffeccd5ab0f19cfcfddeff01ef3ffe0fdffff01fffff3555fff666ad5878ce7e7eef7f80f79fff07effff80ffffe7aaafffb3356ac3c673f3f77bfc07bcfff83f7fffc07fffead557ffd99ab561e339f9fbbdfe03c03e03de7ffc1fbfffe02aabffeccd5ab0f19cfcfdd01cfddeff01ef3ffe0fdffff01555fff666ad5878ce7e00e71e7eef7f80f79fff07effff80]

def pagesParent8 : List Nat := [0x5557ffd99ab561e339fe03de7ffc1fbfffe03ffffe4000002aabffeccd5ab0f19cff01ef3ffe0fdffff01ffffce000001555fff666ad5878ce7f80f79fff07effff80ffffd5000000aaafffb3356ac3c673fc07807c07bcfff83f7fffc00000005557ffd99ab561e339f9fbbdfe03de7ffc1fbfffe00000002aabffeccd5ab0f19cf332a55f01ef3ffe0fdffff00000001555fff666ad5878c80878ce7f80f79fff07effff80000000aaafffb3356ac00630c3c673fc07bcfff83f7fffc00000005557ffd99ab55e1cc621e339fe03de7ffc1fbfffe00000002aabffeccd500ccd5ab0f19cff01ef3ffe0fdffff00000001555fff600a51666ad5878ce7f80f79fff07effff8000000083f8432aafffb3356ac3c673fc07bcfff83f7fffc00000004182315557ffd99ab561e339fe03de7ffc1fbfffe000000020000feaabffeccd5ab0f19cff01ef3ffe0fdffff00000000000001555fff878ce799952af80f79fff07effff80000000000000aaafffb3356abc398c7c07bcfff83f7fffc00000000000005557e0199ab561e339fe03de7ffc1fbfffe000000000000020fe10caabffeccd5ab0f19cfffe0fdffff0000000000000100007f555fff666ad5878ce7f80f79fff07e]

def pagesParent9 : List Nat := [0x1555fff666ad5878ce7f80f79fff07effff80]

def hashParent0 : List Nat := []
def hashParent1 : List Nat := []
def hashParent2 : List Nat := [0x2405000000000000c0000000000000200601c01010000000000000008000000000000]
def hashParent3 : List Nat := [0x280000000000000000000000000000741a0640000000098030880d05c000000000000000000002704c00000000000500000000000202300000018000a000044000001e00000024000940b01c00,
0x240000000000000000000003c00000000000007c16004000000000000000210800000000000000000001000060120001000000054020000006c0000000000000700c00000000000001403800]
def hashParent4 : List Nat := [0x14000000000b80000000000000187802451128000000000000000000006d094000006800000000741a865010470d82b0a00a0003b1c41c000001d4420e0171346900000000000001d1485f1605703c39,
0x5900011038000001f00c00000000d000000610005c0a40018c000000000067000001040014c00000000000015831000771c84904c000d4000cc00000001884b0dc000007a00064000001141b00066,
0x4000178001f079034000007b06400000550005d004400000000000000000000018000000000000000000000300502701c00058001102f0b40000000000000003c1cc000b00c,
0x98240a802000180002208c000006b150001bc4c0e83f0c800000000000000000000700f420000000000013821078051d86c0200002c5b068430485a0f8000000011800000000544f00048000000006e]
def hashParent5 : List Nat := [0x2a40000000000f7000ca5e84e000006440061c00001950000000000000e200000000000000000000000001280050c00000000000000148384000018d485204c8d73e8002a0003f400000000000000000,
0x112000000000000000000005280014cf90003a0f1820000000000001020003300141000786a9523900000000000000681200095158010000062d1e0a56e0c0005ad34000000000000000001183c4b1,
0x4b4000012a00000140004dcd620c094289024c00000f500000490f0000005c85500000474003a0000019f0d188170000143f498003e00000000001a44944c47c00001715380032440,
0x1d4000017559d3a00000000006155f2487e2e1390000000000000ae03c000003b000000008900000000001b0000b18c309613100000000000000000046400000000000000123000000000067857,
0x58c0004c0043000000000000054000618b30017c00000360000004d3ac000018a21c0000000000004c400000004f0000000033000054003480000000000000000000096174e70000066caa00110,
0x1080005a000000000038c0d3447a0000067000000000000000000000000015d5c0ba2909f11800268000000000000001404ac000008500000058003ec442c00052c003a46700000588a21a17d00000,
0x1d80001c000d400064000008d000ff23c0030c002fc00001544a55151d65000f60000033800000005a01700000519604e00000000610002854f000000000029800001640000067477604de3200b08800,
0x1a029556000e013c000017900047000004440000000000430b8003657b0f82a00c000000033c002ed4543c00184db160000000000000000000008e00000000004ec00000000019622c005651400086,
0x394740207d000cd0001b6600000000000000012817cb9000245fc000015b02800000790000068ca019410000000852e12d2c3742d000001a80000122000000019400000000fe398bd000d35e0c61c000,
0x5356900000001070000000000404005bc0c0000032c00000000006d00000000992d800000000000463c645982b42d3034060000000000028c00001a20013d000000018900000694000007b00000,
0x150000000000000000590000000000000c11a517001763d10955c666a4002ada64700037c006acfc060001040000000000000015500000000000011b00000000b700000000004f800000004551607400,
0x440000000000003c983081443543109c0000000000000000026c000000022800001334140000000000004bcb50dc00001360000000000001030010d000000016d0000001880315133500000000,
0x5f87f1f000000004101c568001c4005d000000000015e0e4b4001274682369d971cd492f8af16c1e000da0000000042000000010e0000000192560ac3b052120000000000000000000d800,
0x3ccea0000054cdc25c142b400000c0001732789118c001b8005083d000bc0e0ef0003231c00000a700000664000009d000004000e00000000005a8001c8000006f0940000000,
0x1a80a0004199a0000000062001770000000000000000000000000000000008c00000000003b8985b18000000000000000000088210000bc02000001140000000001350000063800000b20000000000,
0x64c0014400000000000000000000000980000000124000000000000000002500000000000002041f1789c000000014c001900000000000208000000057000001a100000000004fc6b3b40000000]
def hashParent6 : List Nat := [0x2ac001dd6a4d66300098e330000000000becd7000b266000000000025b000002a800001e6418000000093400b2c00003207a80000000002c19c4050000070032ba9c100000002e40000000000,
0xa689d1b220000006800000000000000018e0000000000a1307000000000077171000000000000322b6a6d2dd7773c00000000000094a7500328bb68e000000007203efc38c0000021002a10008600000,
0xc50029000000002d23a4e000662001460014100000c1800002fe00000000003b219644ac1066880d670005a00000000000007b00000000000480058f17c58d56cd57785d23200000000980db00000,
0xac4660000000000c05ba000000000000000000000000000000820000031000077002d94b59a0028700000190000012a00000038000400000183000009ba9612c007c62984800964750000000195,
0x724cc00000254004000000000000000000000000000002680000289000000000000210b7c00000009c1ab14800000009a4000025f2ec0000000000000030f45c3b00000000000000000000000fd00123,
0x54000029900000a7800aa0000006b000006b18d09abf9160e75481718fa000000000057db4000006b975000000024c000004e8a30000000000000000000000000bd0003e4007c17b000000000000000,
0x164000000000000000001240027600000002571c2db0011f0000020000b1cdc00000688009797230814002ef8b0000000000000000000000000000c21b99e8000023a0e800000005f55a9900000099,
0x5300052c0078b1e002e1000000016a5226a258000000000114000000000000000c98000000000131392366d8000a4000031b7c80000000000000000000000c5649000000018100000,
0x77d6d1f400000000007a000000000066d07b2000002229ac0000000ad800001eb00000000c07f51e36082b5d3e000000000000000615768b50a0652600000029590700000295c0e53,
0x2e06840000000000000000000000000000000039c000000000000a6e3053800000000000000000ad29f000008d0003bcd316c00002ee00000000ff00000000003c2f204631,
0xa6001e4000c41600026c00000000000000000a8a0f9e000000000000000000000000000000000003026a8000000000000b601d659fe729903253d0e0911bdbc05c000010300000000005580000000,
0x33d1b00000001af00000000000000013400862f76fc0000000000002d6b799853500001cd940000000000001c4a9e0a3dc0000000002280000071c007230d00000000000032d8c8ce00261b3800,
0x1150030a091db4c8004d1ef0b400000000000000000001be9f65411000000b6caad1a928d6b409528da4a09e79dd137c0000000000007a40000000846a5a31300000000078000005440000000,
0x9ed7c0000092800000000008c524001f0006a00000000b9800002f16d400000a0000006ec00002ab3f8000000000313000000e7050022700000002d442e9d850000000024329000e100000996b500000,
0x8753c48434000000028600000000000c400aa4000000032a50001cc000bc000007630e000002ce3c0015c0000038800ba492510f300000000de0ff117d8000006d000c60001b2ac005600000000,
0x2e7b8c00000007d40000000000007dc00bf58790c000000000000001508580000000002f05b8000000000000002ffc5207150400000000035b7641002000000091800002b300251174000000000000,
0x3ec2858724000000000000000002bb6c6e8628000000000000000004bc00000002618f48800000000f67c000000000000000c7601398d014474000001180000000000000009f99c0000000,
0x1fc0000000000000031989800294000000000000bd5841a0b913c00000007355b000001e400000000008500000ac80000000002d37a19300000002040020b000000000022c0000000a4400001a5,
0x3a00000000ac0000018b002e500000596bc93cea002d5a9a7e344a905a42000000031f000000021a00000001f30000000000968000000000000c600000000000006c80000000000000000090000,
0x1704fc490200008c060000050c00000000014d33471165450000000102c48000008707c0000281000000013701000000007ec0000000002c984c940000000000a6000000000000000000,
0x28585f0b034000000000000000d200000000000000062450000000000000255000000022e404000015d9ce0d5a000c9cb1000002fc000016c4b86a0cc00001b7000000f000000360000000000,
0x4ec002b40000000001d988d1d00000ab80000000000003f0880000000000000000020509e2f5a40000000000000000000000000000000000000002eb0020c0031a0000000000000000000000000,
0x122dca0c00000007b400a2c004cc45000ee00062000007f25d002be53c00002b89dc074e0000000000000000000000000000a7000000006e00000000000af0000020c000000000000000000000000244,
0x842f80000118002ca69c220026c77800184000022bb422a001a39e400675d6000000000000000002b9000004700000000000006905f00209001b000000c72d62c1ce70c47000000000000000c2469,
0x1990000002c00000000000000000000d90032b00000002c000000c95d30032c0b80000000809350000000000588f295800000000000000000001d08950804d795ac009fc0000280000000000081974,
0x43ca72908f96160439d400000000003b400000000012c000000000000238a08006f5254480000000be19e51cb4001ee0026f00000000000023fbe400000000002a44000b8a3500188abc1e3940000000,
0x21b00000000007e80000000001270000000000002c200e37c3180af56f10800000000023d001731540054c000002500000782c6000aeb7a728f90432c0000000000000000000000000007fcf428582,
0x10d36b0c00002ba69863b3c0064800a480000000000005e000001e50000087c00002970000000000000000000000000000000000061800000005e8000ac4c0006e0032144c007e11ac8c97444000017f,
0x2700000000002fa78c000000000000060f100000c100000000598007b00023800000007d00015c00aa9d7374c10000000000000eb002480800000000224000000000000b110965c8d1f9163d800,
0x30c000000006942ab61c3e2cd9717e000000000000000000007e4930000000000228004e6f60005600067000000000000037000d400000a4c00002cca3d55002a000000002882e80c00002000005485c,
0x855c20010d2a00000000bcc0000000000008ee1e180005780092c760f8000000067000002240bdc50c000000000030072c004302c00000000000000019400002a3000001280000000000001780093800,
0x28a001543d4c70012941400000002e000000000012013800288000000000000002c5000004ac000024767e210000000294466ec000bd002390000000000001da0000000000000009d00000000]
def hashParent7 : List Nat := [0x1cc791883000000458004a8000000000000000003f80000000110000014c494aa0011d00000484082280024c00304b50000000000000003cc0000000000002640000000000003ac00000000000000000,
0x126000003e8005100008d01000510000000149000000003e00048000000000000000000000000000000000004c51f0008e4240000000138000014d0000000000344000b400000a30a0003b400,
0x2d00022c0000000000000cca64ec000014a160004340007000000b21743b000002c000000000000032c6f4d000001293b8000008904c0000000000000000000000000000000000000,
0x4e400000000e4000000000000060004ad0e2942c000000000016c001d000000000010a0013d19cd300000000c950c861487e000000000000000000c623c3700000000000004253947390e2000540bc4d,
0xa41c8000009c0800000000074000000006c0000000000000000029c00038e900000000380000000000000000000000000000002f930448da350000000046000000000000000000000004fcac23464,
0x11a000000653c00000000000000000000518b34891427c9b0000000000000d9000000005c000f700000000000000025400000164440b000000008800000000004702b0000000000000000000001000,
0x35cb71fc0000000500003140000000000a12684c000c00000018000000bb00000000ba000a80294f52c0000000054004000000080000000000000000000001c00000000000001ec470c40000000,
0x1070012d00000000000000026000000001a8000000f00000000000000000106000004b09d000003b02600000124004ccd0000002bcc325085000710000000000000000000000000000002e1423a800,
0x2a00000000000010f1406e000ad000000000048000000001580000000000003e00000000414000000009c0d00000000003fd2f39432000000005f10c0c0f000000000000000000000e8000000004a,
0x49c000000000000000a200000540ef2fce7384021a01e1b0ab000cd000000000000000000003c80000000000000007c184000000000000000000000000000001414b88c00000000000009100000,
0x2801000000000f4000000013a34800000004dd02000003800000000000004649600000000000000018cd5358844d800000fd1d834000000005a0010c4e0030001700000328000003a0000037c6500000,
0x2d8a900000000001b4cc0000101d0b278003740000000000000002400000000000000000000000d8000000000000000000005205e000000003600000000000000500000370000000000000000c8,
0xe34780048c0013c78000000003f0007a3d85910029114000000000000000000000000000001083787745c003d40000000000000000044c000000000000000222e466204002c4110011000000000fc,
0xdb000000f40000000001153108300000000001d400000001040000000000000000000000000001f4924a01f00000000000000000000000004c84b21c821540000000000000001400000,
0x3c00000000000000840000000000002f4000000040d3e000000002e0000000000000000013525c000000000000000000000000000000001a4060000011800000000000000000000000000000000,
0x31d451ac093ec0000000000003e4000000000000094f1000000005300000001240000015cce0000030890000000d400000002f11b00000000cf000000480000000410ae00000000e6000000001a]
def hashParent8 : List Nat := [0x80000000000000340300001010000000803800000000000004c0002411000000000000000018000400003c000000001400000000000000007000000000003000028000000b00012000000000000000]
def hashParent9 : List Nat := [0x400]

def cachedPagesParent : List Nat := [0xf807c03e01f00f807c03e01f00f807c03e0000ffffffc001fff0007ffffffffffff80001fc2783e01f00f807c03e01f00f807c03e01f00f80003ffffff0007ffc0000000007fffffe00007f0860f807c03e01f00f807c03e01f00f807c03e0000ffffffc001fff000000000000000000001fc2003821c10e087043821c10e087043821c10e08003ffe0000007fffffe0000007fffffffff0780e70e6873439a1cd0e6873439a1cd0e6873439a0000000000001ffffff8000001fffffffffc1c339c39a1cd0e6873439a1cd0e6873439a1cd0e680000000000007ffc0000000007ffc001fff070cc50d086843421a10d086843421a10d086843420000007ffc001fff0007ffc001fff0007ffc1983543121890c486243121890c486243121890c480000000000007ffffffffffffffffffffff0608ff0c486243121890c486243121890c486243120000000000001fff0000000001fff0007ffc1823143121890c486243121890c486243121890c480000000000007ffc0000000000000001fff0608c10c406203101880c406203101880c406203100000000000001fff000000000000000000001822003021810c086043021810c086043021810c0800000000000000000000000007ffc0000000600440b805c02e01700b805c02e01700b805c02e00000000000001fff0000000000000000000015420029a14d0a6853429a14d0a6853429a14d0a680000000000007fffffe0000000000001fff050ce10a6853429a14d0a6853429a14d0a6853429a0000000000001fff0000000001fff0007ffc14331429814c0a6053029814c0a6053029814c0a600000000000007ffc0000000000000000000050c80040020010008004002001000800400200100000ffffffc0000000000000001ffffff80000a801801c00e007003801c00e007003801c00e0070000000000fffffffffe000fff8003ffffff000fab007003801c00e007003801c00e007003801c0000000003ffffff0007fffffe0000007ffc003e6401c00e007003801c00e007003801c00e0070000000000ffffffc0000000007fffffffff000f87004802401200900480240120090048024012000000000000000000000000000000007ffc0021040020010008004002001000800400200100080000000000000003fffffffffffffffffff00007f0008004002001000800400200100080040020000000000000000fffffffffe0000007ffc0001e40020010008004002001000800400200100080000000000000003ffe0000007fffffffff00006700080040020010008004002001000800400200000000000000000007ffc001fff0007ffc0001540020010008004002001000800400200100080000000000000000001fff0000000001fff0000510000000000000000000000000000000000000000000000000000fffffffffe000fff80000000e80000000000000000000000000000000000000000000000000003ffe000fffffffffe00000002e0000000000000000000000000000000000000000000000000000fff8003ffe000fff80000000a80000000000000000000000000000000000000000000000000000001ffffffffffffe00000001e00000000000000000000000000000000000000000000000000000007fffffe000000000000006000000000000000000000000000000000000000000000000000000000000007fffffe000000006,
0x5b82dc16e0b705b82dc16e0b705b82dc16e000000000000000000000000001ffffff80015540194eca7653b29d94eca7653b29d94eca7653b0000000000fff8003fffffffff8003ffe00051573a53829c14e0a7053829c14e0a7053829c14e00000000000000000fffffffffe000fff80014540e9464a3251928c9464a3251928c9464a325190000000000fff80000000000000000000000505300507a83d41ea0f507a83d41ea0f507a83d41e0000000003ffe000fff80000000000007ffd403d8541ea0f507a83d41ea0f507a83d41ea0f5078000000000fff8000001fff0000000001fff500f51507283941ca0e507283941ca0e507283941c0000000003ffe00000000000000000000001403c013569ab4d5a6ad3569ab4d5a6ad3569ab4d580000000000007ffc001fff0007ffc001fff464ad54d5a6ad3569ab4d5a6ad3569ab4d5a6ad3560000000000001fff0000000001fff0007ffd192b152dc96e4b725b92dc96e4b725b92dc96e4b700000000000007ffc0000000000000000000454e80495a4ad25692b495a4ad25692b495a4ad2560000000000001fff0007ffc0000000007ffd112b4525692b495a4ad25692b495a4ad25692b49580000000000007ffc0000000007ffc001fff444ac549524a925492a49524a925492a49524a92540000000000001fff00000000000000000001112a0101480a405202901480a405202901480a405000000000000000000000000000000000000400a00200100080040020010008004002001000801fff0007ffc0000000007fffffe0000000000a08060902481240920490248124092049024812408000001fff0000000001fff0007ffc001fff2220551f80fc07e03f01f80fc07e03f01f80fc07e1ffffffffffffffff0000003fffffffff80007fc6387323991cc8e647323991cc8e647323991ccfffc000000ffffffc000000ffffffc001fff1e19cd108884442221110888444222111088844423fff0000003ffe000fffffffffffffffffffc6045fc420210108084042021010808404202101087ffc000000fff8003ffe000fff8003ffe00018112a108084042021010808404202101080840421fff0000003ffe0000007fffffe0000000000604460420210108084042021010808404202101087ffc000000fff8000000000fff80000000001811081fc8fe47f23f91fc8fe47f23f91fc8fe47f20000000003ffffff0000003ffffffffffffc5d673c7e23f11f88fc47e23f11f88fc47e23f11f880000000000000000000000fffffffffe00017504e1ba8dd46ea3751ba8dd46ea3751ba8dd46ea0000000003fffffffffffffffffffffffffc5557fc6e83741ba0dd06e83741ba0dd06e83741ba0000000000fffffffffe000fffffffffe0001555ae1ba0dd06e83741ba0dd06e83741ba0dd06e80000000003ffffff000000000000000000005556006e03701b80dc06e03701b80dc06e03701b80000000000ffffffc000000fffffffffe00015518e1b80dc06e03701b80dc06e03701b80dc06e00000000000000000fff8003fffffffff80005540b84a825412a09504a825412a09504a825412a0000000000fff800000000000000000000001115000f887c43e21f10f887c43e21f10f887c43e2000ffffffc001ffffffffffffffffffffffc1fc3fc3e01f00f807c03e01f00f807c03e01f00f80003ffffff0007fffffe000fffffffffe00007f0ae,
0x5f8afc57e2bf15f8afc57e2bf15f8afc57e20000000000000000ffffffffffffffff80015d41f97e2bf15f8afc57e2bf15f8afc57e2bf15f8800000000000000000000000007ffc0000005750445bfadfd6feb7f5bfadfd6feb7f5bfadfd6fe0000000003fffffffffffffffffffffffffd557ffd6feb7f5bfadfd6feb7f5bfadfd6feb7f5bf8000000000ffffffffffffffff8000001fff555ff95bfadfd6feb7f5bfadfd6feb7f5bfadfd6fe0000000003ffffffffffffc0000000007ffd557fc56feb7f5bfadfd6feb7f5bfadfd6feb7f5bf8000000000fffffffffe0000007fffffffff555fe75bfadfd6feb7f5bfadfd6feb7f5bfadfd6fe0000000003fffffffff80000000000007ffd557f856feb7f5bfadfd6feb7f5bfadfd6feb7f5bf8000000000ffffffc001fff0007ffc001fff555fd55bfadfd6feb7f5bfadfd6feb7f5bfadfd6fe0000000003ffffff0007ffc0000000007ffd557f456feb7f5bfadfd6feb7f5bfadfd6feb7f5bf8000000000ffffffc0000000007ffc001fff555fc55bfadfd6feb7f5bfadfd6feb7f5bfadfd6fe0000000003ffffff00000000000000007ffd557f056fcb7e5bf2df96fcb7e5bf2df96fcb7e5bf0000000000ffffffffffffffff8003ffe000555fba5bf2df96fcb7e5bf2df96fcb7e5bf2df96fc0000000003fffffffff8003fffffffff8001557eb96fcb7e5bf2df96fcb7e5bf2df96fcb7e5bf0000000000fffffffffe000fff8003ffe000555faa5bf2df96fcb7e5bf2df96fcb7e5bf2df96fc0000000003ffffff0007ffffffffffff8001557e796fcb7e5bf2df96fcb7e5bf2df96fcb7e5bf0000000000ffffffc001ffffff8000000000555f985bf2df96fcb7e5bf2df96fcb7e5bf2df96fc0000000003ffffff0000000001ffffff8001557e196fcb7e5bf2df96fcb7e5bf2df96fcb7e5bf0000000000ffffffc0000000000000000000555f805bfadfd6feb7f5bfadfd6feb7f5bfadfd6fe0000000003ffe000fffffffffffff0007ffd557df56f6b7b5bdaded6f6b7b5bdaded6f6b7b5bd80000000000007fffffffffffffffc001fff555afd5bb2dd96ecb765bb2dd96ecb765bb2dd96ec0000000003ffffffffffffffffffffff8001555ef96e4b725b92dc96e4b725b92dc96e4b725b90000000000ffffffc001ffffffffffffe00055539e5b8adc56e2b715b8adc56e2b715b8adc56e20000000000000000ffffffffffffffff80015541f96e2b715b8adc56e2b715b8adc56e2b715b880000000000000003fffffffff80000000005550785b8adc56e2b715b8adc56e2b715b8adc56e20000000000000000fff8000001ffffff80015541996e2b715b8adc56e2b715b8adc56e2b715b880000000000000003ffe00000000000000005550605b8adc56e2b715b8adc56e2b715b8adc56e200000000000000000007ffc001fff00000015541516e2b715b8adc56e2b715b8adc56e2b715b880000000000000000001fff00000000000005550505b8adc56e2b715b8adc56e2b715b8adc56e200000000000000000000000001fff00000015541116e0b705b82dc16e0b705b82dc16e0b705b800000000000000003ffe000fff8003ffe00055502a5b82dc16e0b705b82dc16e0b705b82dc16e000000000000000000007ffffffffffff80015540796e0b705b82dc16e0b705b82dc16e0b705b800000000000000000001ffffff8000000000555018,
0x6f7b7bdbdedef6f7b7bdbdedef6f7b7bdbde0000007ffc001fff0007ffc001fff0007ffd9dbb55b56dab6d5b6adb56dab6d5b6adb56dab6d58000001fff0007ffffffffffffffffffffff666aff6d5b6adb56dab6d5b6adb56dab6d5b6adb560000007ffc001fff0007fffffffffffffffd99ab7db56dab6d5b6adb56dab6d5b6adb56dab6d58000001fff0007ffc001fff0007ffc001fff666ad56d5b6adb56dab6d5b6adb56dab6d5b6adb560000007ffc001fff0007ffc0000000007ffd99ab45b56dab6d5b6adb56dab6d5b6adb56dab6d58000001fff0007ffc0000000007ffc001fff666ac56d5b6adb56dab6d5b6adb56dab6d5b6adb560000007ffc001fff00000000000000007ffd99ab05b54daa6d536a9b54daa6d536a9b54daa6d50000001fff0007ffc001fff0000000000000666a906d536a9b54daa6d536a9b54daa6d536a9b540000007ffc001fff0000000001fff000000199aa11b54daa6d536a9b54daa6d536a9b54daa6d50000001fff0007ffc0000000000000000000666a806d13689b44da26d13689b44da26d13689b440000007ffc001fff0007ffc001fff0000001998a51b42da16d0b685b42da16d0b685b42da16d08000001fff0000000001fff0007ffc0000006660546d0b685b42da16d0b685b42da16d0b685b420000007ffc0000000007ffc0000000000001998141b42da16d0b685b42da16d0b685b42da16d08000001fff00000000000000007ffc0000006660446c5b62db16d8b6c5b62db16d8b6c5b62db160000000000001fff0007ffc001fff0007ffd982b55b16d8b6c5b62db16d8b6c5b62db16d8b6c580000000000007ffc001fff0000000001fff660ad16c5b62db16d8b6c5b62db16d8b6c5b62db160000000000001fff0000000001fff0007ffd982b15a56d2b695b4ada56d2b695b4ada56d2b69580000000000007ffc001fff0000000001fff644ad1645b22d916c8b645b22d916c8b645b22d9160000007ffc0000000007ffc001fff0007ffd88a955846c23611b08d846c23611b08d846c236118000001fff0000000001fff0007ffc001fff6062556113089844c226113089844c2261130898440000007ffc0000000007ffc0000000000001818841844c226113089844c226113089844c226110000001fff00000000000000000000000000606200605b02d816c0b605b02d816c0b605b02d8160000000000000000fffffffffffffffffffd8029fd816c0b605b02d816c0b605b02d816c0b60580000000000000003fffffffff8000001fff600a79605b02d816c0b605b02d816c0b605b02d81600000000000000000007ffc001fff0007ffd802955816c0b605b02d816c0b605b02d816c0b60580000000000000000001fff0000000001fff600a51605b02d816c0b605b02d816c0b605b02d816000000000000000000000000000000007ffd802905814c0a6053029814c0a6053029814c0a605000000000000000000000000000000000000600a005ff2ff97fcbfe5ff2ff97fcbfe5ff2ff97fc000fffffffffffff0000000001ffffff80015ffe197febff5ffaffd7febff5ffaffd7febff5ff8000000000ffffffffffffffffffffffffff575fff5ffaffd7febff5ffaffd7febff5ffaffd7fe0000000003ffffff0000000001fff0007ffd5d7f157fcbfe5ff2ff97fcbfe5ff2ff97fcbfe5ff0000000000ffffffc0000000000000000000575f80,
0x806403201900c806403201900c8064032018000000000000000000000000000000000002003001fe6ff37f9bfcdfe6ff37f9bfcdfe6ff37f9ffffffffffffffffffffffffffffffffffff7ff3ff7f93fc9fe4ff27f93fc9fe4ff27f93fc9fe5ffffffffffffffff0007ffffffffffff8001ffce79fe4ff27f93fc9fe4ff27f93fc9fe4ff27f97fffffffffffffffc00000000000000000007ff3807ddbeedf76fbb7ddbeedf76fbb7ddbeedf77fff0007ffffffffffffffffffffffffffffdf9effdf76fbb7ddbeedf76fbb7ddbeedf76fbb7ddfffc001fffffffffc001fffffffffc001fff7e7bdd7dd3ee9f74fba7dd3ee9f74fba7dd3ee9f75fff0007fffffffff0007fffffe0000000001f9ee61f74fba7dd3ee9f74fba7dd3ee9f74fba7dd7ffc001fffffffffc00000000000000000007e7b807d8bec5f62fb17d8bec5f62fb17d8bec5f63fff0007ffc0000000007fffffffff0000001f9c171efcf7e7bf3df9efcf7e7bf3df9efcf7e7bf7ffc001fffffffffc001ffffff80000000007d7f9871db8edc76e3b71db8edc76e3b71db8edc77fff0007fffffe0000007fffffe0000007ffde1ed65c66e33719b8cdc66e33719b8cdc66e33719fffc001ffffff8003fffffffffffffffffff78737f71938c9c64e3271938c9c64e3271938c9c65fff0007fffffe000fffffffffe000fff8001e1cce9c64e3271938c9c64e3271938c9c64e327197ffc001ffffff8000001ffffffffffffe00078731e71938c9c64e3271938c9c64e3271938c9c65fff0007fffffe0000007fffffe0000000001e1cc61c64e3271938c9c64e3271938c9c64e327197ffc001ffffff80000000000000000000000787300705b82dc16e0b705b82dc16e0b705b82dc17fff0000003ffe0000007fffffe0000007ffde02d65c06e03701b80dc06e03701b80dc06e03701fffc000000fff8003fffffffff8000001fff7803797ffbffdffefff7ffbffdffefff7ffbffdffe0000007ffffffffffffffffffffffffffffdddfffdffefff7ffbffdffefff7ffbffdffefff7ff8000001ffffffffffffffff0007fffffffff777ff77ffbffdffefff7ffbffdffefff7ffbffdffe0000007fffffffff0007ffc001fff0007ffdddff55ffcffe7ff3ff9ffcffe7ff3ff9ffcffe7ff0000001fffffffffc0000000000000000000777f807fdbfedff6ffb7fdbfedff6ffb7fdbfedff60000007ffc001fff0007ffc001fff0007ffdddeb55fe2ff17f8bfc5fe2ff17f8bfc5fe2ff17f88000001fff0000003fffffffffffffffe00077707e7f8bfc5fe2ff17f8bfc5fe2ff17f8bfc5fe20000007ffc000000ffffffc001ffffff8001ddc1d9fe2ff17f8bfc5fe2ff17f8bfc5fe2ff17f88000001fff0000000001fff0007ffc0000007770547bfbdfdefef7f7bfbdfdefef7f7bfbdfdefe0000000003fffffffffffffffffffffffffdd57ffdefef7f7bfbdfdefef7f7bfbdfdefef7f7bf8000000000ffffffc001fff0000000001fff755fd17bf3df9efcf7e7bf3df9efcf7e7bf3df9efc0000000003ffffff00000000000000000001d57e01ee2f717b8bdc5ee2f717b8bdc5ee2f717b880000000000000000001fff0000000000000755050707b83dc1ee0f707b83dc1ee0f707b83dc1e0000000003ffe0000007ffc0000000007ffdc03d45bf4dfa6fd37e9bf4dfa6fd37e9bf4dfa6fd0003ffffff0007ffc0000000007fffffe00067fa86,
0x92a49524a925492a49524a925492a49524a9ffffff8003ffe000fff8003ffe000fff80026654aa4a925492a49524a925492a49524a925492a7fffffe000fff80000000000000000000000999500906c83641b20d906c83641b20d906c83641bfff0000003ffe000fff8003ffe0000007ffe6035a640b205902c81640b205902c81640b205902fffc000000fff8003fffffffff8000001fff980579800400200100080040020010008004002001ffffff8000000000fff8003ffe000fff80022200aa3f91fc8fe47f23f91fc8fe47f23f91fc8fe0003ffffff0007ffc0000000007fffffe00087fc868e6c73639b1cd8e6c73639b1cd8e6c73639a000fff8000001ffffffffffffffffffffffe1e33fe39b1cd8e6c73639b1cd8e6c73639b1cd8e68003ffe0000007fffffe0000007fffffffff878ce78e6c73639b1cd8e6c73639b1cd8e6c73639a000fff8000001ffffff80000000000007ffe1e338639b1cd8e6c73639b1cd8e6c73639b1cd8e68003ffe0000007ffc0000000007ffc001fff878cc58e6c73639b1cd8e6c73639b1cd8e6c73639a000fff8000001fff00000000000000007ffe1e33063991cc8e647323991cc8e647323991cc8e60003ffe0000007fffffe0000000003ffe000878ca28e647323991cc8e647323991cc8e64732398000fff8000001fff0000000001ffffff80021e321a3991cc8e647323991cc8e647323991cc8e60003ffe0000007ffc0000000000000000000878c808e6c73639b1cd8e6c73639b1cd8e6c73639a000fff8000000000fff8000001fff0007ffe1e31963891c48e247123891c48e247123891c48e20003ffe0000007fffffe0000007fffffe0008784a68e0c7063831c18e0c7063831c18e0c706382000fff8000000000fff8000001ffffff80021e019a3831c18e0c7063831c18e0c7063831c18e08003ffe0000000003ffe00000000000000008780608e0c7063831c18e0c7063831c18e0c706382000fff80000000000000000001fff00000021e011231b18d8c6c63631b18d8c6c63631b18d8c680000000000007fffffe0000007ffc001fff860ce58c6c63631b18d8c6c63631b18d8c6c63631a0000000000001ffffff80000000000007ffe18338631b18d8c6c63631b18d8c6c63631b18d8c680000000000007ffc0000000007ffc001fff860cc58a6c53629b14d8a6c53629b14d8a6c53629a0000000000001ffffff80000000000007ffe143386103081840c206103081840c2061030818408003ffe0000000003ffe0000007fffffffff828067822c11608b045822c11608b045822c11608a000fff8000000000fff8000001fffffffffe06119e089044822411208904482241120890448220003ffe0000000003ffe0000000003ffe000818422822411208904482241120890448224112088000fff80000000000000000000000000000206100201b00d806c03601b00d806c03601b00d80680000000000000003fffffffffffffffffff800c7f806c03601b00d806c03601b00d806c03601a0000000000000000fffffffffe0000007ffe0031e601b00d806c03601b00d806c03601b00d80680000000000000003ffe0000007fffffffff800c67806c03601b00d806c03601b00d806c03601a0000000000000000fff80000000000007ffe00318601b00d806c03601b00d806c03601b00d806800000000000000000000000000000001fff800c41,
0xdffefff7ffbffdffefff7ffbffdffefff7fe000fff8003fffffffff8000001ffffffffff5f7f9f7fdbfedff6ffb7fdbfedff6ffb7fdbfedff0003ffe000ffffffc0000000000000000000d7df80dfeeff77fbbfddfeeff77fbbfddfeeff77fa000fff8000001ffffff8000001ffffffffff5f739f7e3bf1df8efc77e3bf1df8efc77e3bf1df88003ffe0000000003fffffffffffffffe000d7d07edf8efc77e3bf1df8efc77e3bf1df8efc77e2000fff8000000000ffffffc001ffffff80035f41db7e3bf1df8efc77e3bf1df8efc77e3bf1df88003ffe0000000003ffe0000007fffffe000d7d066dbfedff6ffb7fdbfedff6ffb7fdbfedff6fe0000000003ffffffffffffffffffffffffff557fff6ffb7fdbfedff6ffb7fdbfedff6ffb7fdbf8000000000fffffffffe0000000000001fffd55fe1dbf6dfb6fdb7edbf6dfb6fdb7edbf6dfb6fc0000000003ffffff00000000000000000003557e036e3b71db8edc76e3b71db8edc76e3b71db880000000000000003ffe0000000000000000d55060d07e83f41fa0fd07e83f41fa0fd07e83f41e0000000003ffe000fff80000000000007fff403d873df9efcf7e7bf3df9efcf7e7bf3df9efcf78003ffe0000007fffffe0000007fffffffffc7cee7b6adb56dab6d5b6adb56dab6d5b6adb56dabffffffffffffe000fffffffffffffffffffeeed5febe35f1af8d7c6be35f1af8d7c6be35f1af8ffffffffff0007ffffffffffffffffffffffaff0ffae6d736b9b5cdae6d736b9b5cdae6d736b9bfffffffffc001ffffffffffffffffffffffebeb3fe903481a40d206903481a40d206903481a40ffffffffff0000003fffffffffffffffffffaaa07fa405202901480a405202901480a405202901fffffffffc000000fff8003ffe000fff8002aa80aa901480a405202901480a405202901480a407fffffffff0000000001ffffff8000000000aaa018a405202901480a405202901480a405202901fffffffffc0000000000000001ffffff8002aa801a803401a00d006803401a00d006803401a00fffc0000000000003fffffffff8000001fffa800799facfd67eb3f59facfd67eb3f59facfd67ebfffffffffffffffffffffffffffffffffffe7fd7fe7e93f49fa4fd27e93f49fa4fd27e93f49fa7ffffffffffffffffffe000fffffffffe0009ff5ae9fa4fd27e93f49fa4fd27e93f49fa4fd27e9ffffffffffffffff000000000000000000027fd6027bb3dd9eecf767bb3dd9eecf767bb3dd9eeffffffe000ffffffffffffffffffffffffff9f9dff9eecf767bb3dd9eecf767bb3dd9eecf767bbffffff8003fffffffff8003ffffffffffffe7e77be7b93dc9ee4f727b93dc9ee4f727b93dc9ee7fffffe000fffffffffe000fff8003ffe0009f9daa9ee4f727b93dc9ee4f727b93dc9ee4f727b9ffffff8003ffffff000000000000000000027e76027a33d19e8cf467a33d19e8cf467a33d19e8ffffffe0000000003ffe000fffffffffe0009f906e92ec9764bb25d92ec9764bb25d92ec9764bbffffff8003ffe000fff8003ffe000ffffffe6675ae4ab25592ac9564ab25592ac9564ab25592affffffe000fff8003fffffffffffffffffff99957f92a49524a925492a49524a925492a49524a9ffffff8003ffe000fffffffffe000fff80026654ea4a925492a49524a925492a49524a925492a7fffffe000fff8003ffe000fffffffffe00099952e,
0xfffffffffffffffffffffffffffffffffffe000fffffffffffffffffffc001ffffffffffdfffdffffffffffffffffffffffffffffffffffff8003ffffff0007fffffffff0007ffffffffff7fef7fff7ffbffdffefff7ffbffdffefff7ffbffc000ffffffc001fff00000000000000000003dffa03fe3ff1ff8ffc7fe3ff1ff8ffc7fe3ff1ff88003ffffff0000003ffffff0007fffffe000f7f076fbffdffefff7ffbffdffefff7ffbffdffefe0000000003ffffffffffffffffffffffffffd57fffefff7ffbffdffefff7ffbffdffefff7ffbf8000000000fffffffffffff0000000001ffff55ff1f07f83fc1fe0ff07f83fc1fe0ff07f83fc1e0000000003ffe000ffffffc0000000007fffc03dc7c1fe0ff07f83fc1fe0ff07f83fc1fe0ff0780000000000000003ffffff0000000001ffff00e71ed5f6afb57dabed5f6afb57dabed5f6afb57fffffffffc001fffffffffffffffffffffffbbabffbdfdefef7f7bfbdfdefef7f7bfbdfdefef78003ffffff0007fffffffff0007fffffffffe7eef7ef7f7bfbdfdefef7f7bfbdfdefef7f7bfbde000ffffffc001fffffffffc001fff0007fff9fbbd7bdfdefef7f7bfbdfdefef7f7bfbdfdefef78003ffffff0007fffffffff0000000001fffe7eef1ef7f7bfbdfdefef7f7bfbdfdefef7f7bfbde000ffffffc001ffffff8000001ffffffffff9fbb9fbdfdefef7f7bfbdfdefef7f7bfbdfdefef78003ffffff0007ffc001fff0007ffc001fffe7eed5ef7f7bfbdfdefef7f7bfbdfdefef7f7bfbde000ffffffc001fff0000000001fff0007fff9fbb17bdddeeef777bbbdddeeef777bbbdddeeef70003ffffff0007ffc0000000000000000000e7ee80ee7f73fb9fdcfee7f73fb9fdcfee7f73fb9e000fff8000001fffffffffc001ffffffffff9e3bdfb9fdcfee7f73fb9fdcfee7f73fb9fdcfee78003ffe0000007fffffe0000007fffffffffe78ee7ee7f73fb9fdcfee7f73fb9fdcfee7f73fb9e000fff8000001fff0007ffc0000000007fff9e3b47b5fdafed7f6bfb5fdafed7f6bfb5fdafed78000001fff0007fffffffff0007ffc001fffe66ef5ed7f6bfb5fdafed7f6bfb5fdafed7f6bfb5e0000007ffc001ffffff80000000000007fff99bb87b5fdafed7f6bfb5fdafed7f6bfb5fdafed78000001fff0007ffc001fff0007ffc001fffe66ed5ec7f63fb1fd8fec7f63fb1fd8fec7f63fb1e0000000000001fff0000000001fff0007fff983b178cdc66e33719b8cdc66e33719b8cdc66e330003ffffff0000003ffffff0000003ffe000e1e632e07f03f81fc0fe07f03f81fc0fe07f03f81e0000000000000000ffffffc0000000007fff8039c781fc0fe07f03f81fc0fe07f03f81fc0fe0780000000000000003ffe0000000000001fffe00e61e07f03f81fc0fe07f03f81fc0fe07f03f81e00000000000000000007ffc0000000007fff80394781fc0fe07f03f81fc0fe07f03f81fc0fe07800000000000000000000000000000001fffe00e41e07703b81dc0ee07703b81dc0ee07703b81c0000000000000000000000000000000000038038036fdb7edbf6dfb6fdb7edbf6dfb6fdb7edbf7fffffe000fffffffffe000fff8003ffe000dddfaadffefff7ffbffdffefff7ffbffdffefff7fe000fff8003ffffffffffffffffffffffffff5f7fff7ffbffdffefff7ffbffdffefff7ffbffdff8003ffe000fffffffffffff0007fffffffffd7dff7,
0xff8ffc7fe3ff1ff8ffc7fe3ff1ff8ffc7fe3fffffffffc0000000000000001fff0000003ffc113fe3ff1ff8ffc7fe3ff1ff8ffc7fe3ff1ff8ffffffffff00000000000000000000000000fff040ff87fc3fe1ff0ff87fc3fe1ff0ff87fc3fe1fffffffffc00000000000000000000000003ffc003f9ffcffe7ff3ff9ffcffe7ff3ff9ffcffe7ffffffe000ffffffffffffffffffffffffffff8ffffe7ff3ff9ffcffe7ff3ff9ffcffe7ff3ff9fffffff8003fffffffffffffffe0000007ffffe3fe7f9ffcffe7ff3ff9ffcffe7ff3ff9ffcffe7ffffffe000fffffffffffff0007fffffffffff8ff7fe7ff3ff9ffcffe7ff3ff9ffcffe7ff3ff9fffffff8003fffffffff8000001fffffffffffe3f9ff5ffaffd7febff5ffaffd7febff5ffaffd7fffc001ffffffffffffffffffffffc001ffffe6ffdfd7febff5ffaffd7febff5ffaffd7febff5ffff0007ffffffffffffffffffe0000007ffff9bfe7f5ffaffd7febff5ffaffd7febff5ffaffd7fffc001ffffffffffffffff0007ffc001ffffe6ff5fd7febff5ffaffd7febff5ffaffd7febff5ffff0007fffffffff0007ffc001fff0007ffff9bf57efff7ffbffdffefff7ffbffdffefff7ffbffffc000000ffffffffffffffff8000001ffffd5ff9fbffdffefff7ffbffdffefff7ffbffdffefffff0000003ffe000fffffffffe0000007ffff57de7efdf7efbf7dfbefdf7efbf7dfbefdf7efbf7ffc000000fff80000000000000000000000fd5f00fb8fdc7ee3f71fb8fdc7ee3f71fb8fdc7ee3fff0000000000000fffffffffe0000000003f541e3d67eb3f59facfd67eb3f59facfd67eb3f59fffffffffffff8003ffffffffffffffffffffaf37ff47fa3fd1fe8ff47fa3fd1fe8ff47fa3fd1fffffffffffffe000ffffffffffffffffffffeabdffcefe77f3bf9dfcefe77f3bf9dfcefe77f3bfffffffffffff8003ffffffffffffffffffff9f77ff3b79dbcede76f3b79dbcede76f3b79dbcedffffffffffffe000fffffffffe000fff8003e7dcebcede76f3b79dbcede76f3b79dbcede76f3b7ffffffffffff80000000000000000000000f9f700f2f797bcbde5ef2f797bcbde5ef2f797bcbdffffff8003ffe000fff8003ffe000fff8003e67cabc7de3ef1f78fbc7de3ef1f78fbc7de3ef1f7ffc001ffffff8000001ffffff8000000000f87f18f07f83fc1fe0ff07f83fc1fe0ff07f83fc1ffff0000003ffe000ffffffffffffffffffffe03dffc1fe0ff07f83fc1fe0ff07f83fc1fe0ff07fffc000000fff8003fffffffff8000001ffff80f79f07f83fc1fe0ff07f83fc1fe0ff07f83fc1ffff0000003ffe000fff80000000000007fffe03d87c1fe0ff07f83fc1fe0ff07f83fc1fe0ff07fffc000000fff8000001fff0000000001ffff80f51f07f83fc1fe0ff07f83fc1fe0ff07f83fc1ffff0000003ffe00000000000000000007fffe03d07c1de0ef07783bc1de0ef07783bc1de0ef077ffc000000fff8003ffe000fff8000000000f80f28f07783bc1de0ef07783bc1de0ef07783bc1dfff0000003ffe0000007fffffe0000000003e03c63c1de0ef07783bc1de0ef07783bc1de0ef077ffc000000fff80000000000000000000000f80f00f00f807c03e01f00f807c03e01f00f807c03fff0000000000000fff80000000000000003e00183c03e01f00f807c03e01f00f807c03e01f00fffc0000000000000001fff0000000000000f80050,
0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000001ffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000007fffffffc7ffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000007fffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000007fffffff87fffffffffffffffffffffffffffffffffffffffffffffffffffc001fff0007ffc001fffffffd5ffffffffffffffffffffffffffffffffffffffffffffffffffff0007ffc0000000007fffffff47fffffffffffffffffffffffffffffffffffffffffffffffffffc0000000007ffc001fffffffc5ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000007fffffff07ffdffefff7ffbffdffefff7ffbffdffefff7fffffffffffffffffffffffff8003ffe000ffffbafff7ffbffdffefff7ffbffdffefff7ffbffdfffffffffffffffffff8003fffffffff8003fffebbffdffefff7ffbffdffefff7ffbffdffefff7ffffffffffffffffffe000fff8003ffe000ffffaafff7ffbffdffefff7ffbffdffefff7ffbffdffffffffffffffff0007ffffffffffff8003fffe7bffdffefff7ffbffdffefff7ffbffdffefff7fffffffffffffffc001ffffff8000000000ffff98fff7ffbffdffefff7ffbffdffefff7ffbffdffffffffffffffff0000000001ffffff8003fffe1bffdffefff7ffbffdffefff7ffbffdffefff7fffffffffffffffc0000000000000000000ffff80ffffffffffffffffffffffffffffffffffffffffffffffffe000fffffffffffff0007ffffffdf7ffbffdffefff7ffbffdffefff7ffbffdffeffffffffff0000003fffffffffffffffe000fffc7effdffefff7ffbffdffefff7ffbffdffefff7fffffffffc001ffffffffffffffff0007fffffebf7ff7ffbffdffefff7ffbffdffefff7ffbffdffffffffff0000003fffffffffffffffe000fffa7effb7fdbfedff6ffb7fdbfedff6ffb7fdbfedffffffffffffffffffffffffffffffff8003ffdefbfe3ff1ff8ffc7fe3ff1ff8ffc7fe3ff1ff8ffffffffff0000003fffffffffffffffe000fff07eff8ffc7fe3ff1ff8ffc7fe3ff1ff8ffc7fe3fffffffffc000000fffffffffe0000000003ffc1e3fe3ff1ff8ffc7fe3ff1ff8ffc7fe3ff1ff8ffffffffff0000003ffffff0000000000000fff070ff8ffc7fe3ff1ff8ffc7fe3ff1ff8ffc7fe3fffffffffc000000fff8000001ffffff8003ffc19bfe3ff1ff8ffc7fe3ff1ff8ffc7fe3ff1ff8ffffffffff0000003ffe0000000000000000fff060ff8ffc7fe3ff1ff8ffc7fe3ff1ff8ffc7fe3fffffffffc0000000007ffc001fff0000003ffc153fe3ff1ff8ffc7fe3ff1ff8ffc7fe3ff1ff8ffffffffff0000000001fff0000000000000fff050]

def Parent : Certificate :=
  ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], 16211520, [5595135, 6712021, 8883431, 16256889, 16773246, 16777088], [(0, 6), (0, 9), (0, 10), (0, 11), (0, 12), (0, 14), (0, 16), (0, 17), (0, 18), (0, 20), (0, 21), (0, 22), (0, 23), (1, 6), (1, 9), (1, 10), (1, 11), (1, 12), (1, 14), (1, 16), (1, 17), (1, 18), (1, 20), (1, 21), (1, 22), (1, 23), (2, 6), (2, 9), (2, 10), (2, 11), (2, 12), (2, 14), (2, 16), (2, 17), (2, 18), (2, 20), (2, 21), (2, 22), (2, 23), (3, 6), (3, 9), (3, 10), (3, 11), (3, 12), (3, 14), (3, 16), (3, 17), (3, 18), (3, 20), (3, 21), (3, 22), (3, 23), (4, 6), (4, 9), (4, 10), (4, 11), (4, 12), (4, 14), (4, 16), (4, 17), (4, 18), (4, 20), (4, 21), (4, 22), (4, 23), (5, 6), (5, 9), (5, 10), (5, 11), (5, 12), (5, 14), (5, 16), (5, 17), (5, 18), (5, 20), (5, 21), (5, 22), (5, 23), (7, 6), (7, 9), (7, 10), (7, 11), (7, 12), (7, 14), (7, 16), (7, 17), (7, 18), (7, 20), (7, 21), (7, 22), (7, 23), (8, 6), (8, 9), (8, 10), (8, 11), (8, 12), (8, 14), (8, 16), (8, 17), (8, 18), (8, 20), (8, 21), (8, 22), (8, 23), (13, 6), (13, 9), (13, 10), (13, 11), (13, 12), (13, 14), (13, 16), (13, 17), (13, 18), (13, 20), (13, 21), (13, 22), (13, 23), (15, 6), (15, 9), (15, 10), (15, 11), (15, 12), (15, 14), (15, 16), (15, 17), (15, 18), (15, 20), (15, 21), (15, 22), (15, 23), (19, 6), (19, 9), (19, 10), (19, 11), (19, 12), (19, 14), (19, 16), (19, 17), (19, 18), (19, 20), (19, 21), (19, 22), (19, 23)],
    [0, 0, 9, 40, 124, 427, 813, 336, 19, 1], [pagesParent0, pagesParent1, pagesParent2, pagesParent3, pagesParent4, pagesParent5, pagesParent6, pagesParent7, pagesParent8, pagesParent9], 193, 24, 16777215, true, [1, 1, 32, 128, 256, 1024, 2048, 1024, 64, 2], [hashParent0, hashParent1, hashParent2, hashParent3, hashParent4, hashParent5, hashParent6, hashParent7, hashParent8, hashParent9], 24, 143, 315, cachedPagesParent⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent0 : ∀ j, 0 ≤ j → j < 24 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent24 : ∀ j, 24 ≤ j → j < 48 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent48 : ∀ j, 48 ≤ j → j < 72 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent72 : ∀ j, 72 ≤ j → j < 96 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent96 : ∀ j, 96 ≤ j → j < 120 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent120 : ∀ j, 120 ≤ j → j < 144 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent144 : ∀ j, 144 ≤ j → j < 168 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent168 : ∀ j, 168 ≤ j → j < 192 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent192 : ∀ j, 192 ≤ j → j < 216 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent216 : ∀ j, 216 ≤ j → j < 240 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent240 : ∀ j, 240 ≤ j → j < 264 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent264 : ∀ j, 264 ≤ j → j < 288 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent288 : ∀ j, 288 ≤ j → j < 312 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheProofParent312 : ∀ j, 312 ≤ j → j < 315 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 3 312 = true)

theorem cachedOKParent (i : Nat) (hi : i < Parent.cacheCount) : cacheTest Parent i = true :=
  (range_split (range_split (range_split (range_split cacheProofParent0 cacheProofParent24) (range_split cacheProofParent48 cacheProofParent72)) (range_split (range_split cacheProofParent96 cacheProofParent120) (range_split cacheProofParent144 cacheProofParent168))) (range_split (range_split (range_split cacheProofParent192 cacheProofParent216) (range_split cacheProofParent240 cacheProofParent264)) (range_split cacheProofParent288 cacheProofParent312))) i (Nat.zero_le i) hi

def cutData0_0 : List (Nat × Nat) := [(1, 0)]

def cutData0_1 : List (Nat × Nat) := [(1, 0), (8255, 1122560), (9513, 524544), (9777, 540928), (10306, 565504), (11363, 262400), (11584, 1048832), (11840, 1065216), (12155, 266496), (12684, 286976), (12948, 8448), (14208, 1081600), (16363, 1052928), (16371, 1069312), (16381, 1085696)]

def cutData0_2 : List (Nat × Nat) := [(1, 0), (8194, 1435537920), (8204, 1435521536), (8212, 1435505152), (8235, 1343300096), (8243, 1360077312), (8253, 1376854528), (8255, 1122560), (8456, 1342464512), (8720, 1358963200), (9249, 1375994368), (9472, 1409810944), (9513, 524544), (9728, 1409827328), (9777, 540928), (10041, 1375998464), (10240, 1410073088), (10274, 1392771584), (10282, 786688), (10290, 803072), (10304, 1409851904), (10306, 565504), (10367, 1435533824), (11328, 1409548800), (11363, 262400), (11371, 1342984704), (11379, 1359745536), (11584, 1048832), (11619, 1343246848), (11625, 1343263232), (11643, 1347174912), (11647, 1347494400), (11840, 1065216), (11875, 1360007680), (11889, 1360040448), (11899, 1363935744), (11903, 1364271616), (12096, 1409552896), (12139, 1347437056), (12147, 1364197888), (12155, 266496), (12288, 1410105856), (12420, 1434718720), (12672, 1409573376), (12684, 286976), (12735, 1435517440), (12928, 1409294848), (12948, 8448), (12991, 1435501056), (13212, 1434714624), (14208, 1081600), (14249, 1376784896), (14257, 1376801280), (14271, 1381048832), (14378, 1393562112), (14386, 1393578496), (14396, 1393594880), (14399, 1397826048), (14462, 1397268992), (14782, 1396990464), (14798, 1434993152), (15038, 1396711936), (15062, 1434976768), (15743, 790784), (15855, 1346658816), (15999, 807168), (16119, 1363157504), (16255, 1396969984), (16319, 823552), (16322, 1414046208), (16332, 1413767680), (16340, 1413489152), (16355, 1413743104), (16361, 1414005248), (16363, 1052928), (16369, 1414021632), (16371, 1069312), (16379, 1413747200), (16381, 1085696), (16382, 1102080), (67627074, 1149805056), (67629452, 1149526528), (67629716, 1149248000), (77932081, 554172928), (77932610, 579338752), (77933667, 537133568), (77933888, 1074266624), (77934459, 537137664), (77935252, 536879616), (77936512, 1107821056), (77938667, 1078460928), (77938685, 1112015360), (80095298, 579355136), (80096355, 553910784), (80096832, 1091060224), (80097147, 553914880), (80097676, 553935360), (80099200, 1107837440), (80101363, 1095254528), (80101373, 1112031744), (82259835, 1375998464), (84431244, 579101184), (84431508, 578822656), (93089088, 1074004480), (93089344, 1090781696), (93089659, 272892416), (94900083, 1364197888), (94904299, 1078985216), (95191027, 1343246848), (95240189, 1343263232), (96997227, 1347437056), (97001459, 1095778816), (97288171, 1360007680), (97402877, 1360040448), (99581931, 1078202880), (99581939, 1094980096), (103912084, 293609984), (116400125, 1112572416), (116735979, 1376784896), (116801523, 1376801280), (117792747, 1393562112), (117858291, 1393578496), (117940221, 1393594880)]

def cutData0_3 : List (Nat × Nat) := [(1, 0), (9513, 524544), (9777, 540928), (10041, 1375998464), (11619, 1343246848), (11625, 1343263232), (11875, 1360007680), (11889, 1360040448), (12139, 1347437056), (12147, 1364197888), (14249, 1376784896), (14257, 1376801280), (14378, 1393562112), (14386, 1393578496), (14396, 1393594880), (75771771, 1683895882496), (77932081, 554172928), (77935252, 536879616), (77936512, 1107821056), (80097676, 553935360), (80099200, 1107837440), (82128747, 1684974617344), (82194291, 1684991378176), (82259043, 1683900072704), (82264043, 1683900863232), (82264051, 1683900879616), (93089600, 1718259811072), (93089643, 1654653190912), (93089651, 1671816282880), (93089659, 272892416), (94899811, 1667526296320), (94902185, 1684706165504), (94902314, 1701886034688), (95186496, 1650363220736), (95186803, 1650631639808), (95186811, 1650362422016), (95238016, 1650380014336), (96999345, 1684722959104), (96999474, 1701902828288), (97283947, 1654922416896), (97283963, 1667525513984), (97400704, 1667559883520), (99450867, 1654653997824), (99516395, 1671817073408), (99579817, 1684705383168), (99579825, 1684722160384), (99579946, 1701885252352), (99579954, 1701902029568), (99581923, 1722550588160), (116398140, 1701919621888), (638419610723, 567472816896), (673866084219, 1683900072704)]

def cutData0_4 : List (Nat × Nat) := [(77932081, 554172928), (82259043, 1683900072704)]

def cutData0_5 : List (Nat × Nat) := []

def cutData0_6 : List (Nat × Nat) := []

def cutData0 : List (List (Nat × Nat)) := [cutData0_0, cutData0_1, cutData0_2, cutData0_3, cutData0_4, cutData0_5, cutData0_6]

def cutData1_0 : List (Nat × Nat) := [(1, 0)]

def cutData1_1 : List (Nat × Nat) := [(1, 0), (65567, 1122560), (66578, 540928), (67555, 844032), (86688, 1048832), (90132, 803072), (91328, 1065216), (96484, 565504), (98328, 819456), (100096, 1081600), (105257, 286976), (124895, 545024), (129024, 1097984), (131062, 1069312), (131067, 1085696), (131068, 1102080)]

def cutData1_2 : List (Nat × Nat) := [(1, 0), (65539, 1435554304), (65540, 1435537920), (65545, 1435521536), (65552, 1393050112), (65554, 1375994368), (65558, 1360077312), (65560, 1393033728), (65563, 1376854528), (65564, 1393631744), (65567, 1122560), (66560, 1409827328), (66578, 540928), (67552, 1410130432), (67555, 844032), (67583, 1435550208), (71712, 1434997248), (86688, 1048832), (86710, 1343246848), (86715, 1343263232), (86716, 1343279616), (90112, 1410089472), (90132, 803072), (90308, 1359520256), (91328, 1065216), (91346, 1360040448), (91348, 1360056832), (91359, 1364271616), (96480, 1409851904), (96484, 565504), (96511, 1435533824), (97526, 1363714560), (98279, 1435271680), (98304, 1410105856), (98328, 819456), (99081, 1376018944), (100096, 1081600), (100114, 1376801280), (100120, 1376834048), (100127, 1381048832), (105248, 1409573376), (105257, 286976), (105279, 1435517440), (106299, 1380213248), (106475, 1435255296), (109919, 1435501056), (122908, 1393054208), (124864, 1409831424), (124886, 1364230656), (124891, 1380991488), (124895, 545024), (129024, 1097984), (129044, 1393578496), (129048, 1393594880), (129055, 1397826048), (130029, 1434993152), (131043, 1414324736), (131044, 1414046208), (131049, 1413767680), (131058, 1414021632), (131060, 1414283776), (131062, 1069312), (131064, 1414300160), (131067, 1085696), (131068, 1102080), (4297000931, 1150083584), (4297020064, 1150288384), (4297029860, 1149805056), (4297038633, 1149526528), (4328542880, 1376780800), (4363276960, 554697216), (4363280404, 822624768), (4363281600, 1091060224), (4363288600, 839401984), (4363290368, 1107837440), (4363315167, 558383616), (4427305632, 865075712), (4427315428, 864592384), (4427324201, 864313856), (5377118880, 1360003584), (5637165728, 1393558016), (5681209364, 823132672), (5681210560, 1091568128), (5681215222, 1364197888), (5681215716, 579863040), (5681217560, 839909888), (5681219328, 1108345344), (5681224489, 294650368), (5681229151, 1435501056), (5681239995, 1380975104), (5681244127, 558891520), (5681248256, 1125122560), (5681248956, 1397752320), (5681250294, 1095762432), (5681250299, 1112539648), (5681250300, 1129316864), (5682692086, 1343246848), (5683019771, 1343263232), (5683085308, 1343279616), (5906916544, 1091322368), (5906923544, 839664128), (5906954240, 1124876800), (5985337334, 1095778816), (5986516987, 1360040448), (5986648060, 1360056832), (6323215145, 579101184), (6444058368, 1108115968), (6444087296, 1124893184), (6559956987, 1112572416), (6561136630, 1376801280), (6561529852, 1376834048), (8054958047, 1393054208), (8455782396, 1129366016), (8457093110, 1393578496), (8457355259, 1393594880)]

def cutData1_3 : List (Nat × Nat) := [(1, 0), (86688, 1048832), (86710, 1343246848), (86715, 1343263232), (86716, 1343279616), (91346, 1360040448), (91348, 1360056832), (100114, 1376801280), (100120, 1376834048), (122908, 1393054208), (129044, 1393578496), (129048, 1393594880), (4363313180, 1701365433088), (4363315136, 1718545302272), (4363315158, 1671850115840), (4363315163, 1689013207808), (4363315167, 558383616), (5681210578, 1667559850752), (5681210580, 1667576627968), (5681211094, 1672119059200), (5681215222, 1364197888), (5681218843, 1685062681344), (5681219346, 1684722942720), (5681219352, 1684756497152), (5681235867, 1689282151168), (5681239995, 1380975104), (5681242140, 1701365940992), (5681244096, 1718545810176), (5681248276, 1701902811904), (5681248280, 1701919589120), (5681248956, 1397752320), (5682652352, 1650363220736), (5682661138, 1410092520192), (5682690068, 1427272389376), (5682980050, 1392912667392), (5682988800, 1650380014336), (5683017752, 1427272405760), (5683045588, 1392912683776), (5683054360, 1410092552960), (5683083264, 1650396807936), (5985306386, 1684722959104), (5985335316, 1701902828288), (5986486016, 1667559883520), (5986514968, 1427289182976), (5986617112, 1410109330176), (5986646016, 1667576677120), (6559954968, 1701919621888), (6561134612, 1427305943808), (6561527808, 1684756546304), (285951718909919, 571785347840), (285951944589336, 859816084224), (285954092623839, 1701365433088), (372323815325686, 1122078032640), (372324389945339, 1139274679040), (372326285770748, 1156471325440)]

def cutData1_4 : List (Nat × Nat) := [(4363313180, 1701365433088), (285951718907932, 2023673180455936), (285951718909888, 2041265366500352), (372323816634368, 1989073494344704), (372324391516160, 2006665680389120)]

def cutData1_5 : List (Nat × Nat) := []

def cutData1_6 : List (Nat × Nat) := []

def cutData1 : List (List (Nat × Nat)) := [cutData1_0, cutData1_1, cutData1_2, cutData1_3, cutData1_4, cutData1_5, cutData1_6]

def cutSection (C : Certificate) (data : List (List (Nat × Nat))) (s : Nat) (ws : List Nat) : Bool :=
  let q := min (7 + ws.countP (isConstB (dom C)) - s) 6
  let need := ((ws.filter fun w => !(availB (dom C) C.roots w)).map (projBit C.positions)).eraseDups
  let k := code C.positions.length need
  let group := data.getD q []
  let i := bsr (fun j => (group.getD j (0, 0)).1) k 14 0 group.length
  let v := group.getD i (0, 0)
  (v.1 == k) && checkCutEntry (dom C) C.roots 8 s ws v.2

def cut (s : Nat) (ws : List Nat) : Bool := cutSection C0 cutData0 s ws || cutSection C1 cutData1 s ws

theorem cutSection_sound {C : Certificate} {data s ws}
    (hd : dom C &&& mask256 = dom C) (hsub : dom C &&& dom Parent = dom C)
    (hT : Parent.target &&& dom C = C.target &&& dom C)
    (hnc : isConstB (dom C) C.target = false) (hprior : Lower (dom C) C.roots C.target 8)
    (hc : cutSection C data s ws = true) :
    ¬ RunD (dom Parent) (Parent.target &&& dom Parent) s ws := by
  unfold cutSection at hc
  rw [Bool.and_eq_true] at hc
  exact checkCutEntry_sound hd hsub hT hnc hprior _ hc.2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC02_0 : ∀ j, 0 ≤ j → j < 10 → testState C0 emptyCut 2 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 2) 10 0 = true)

theorem levelC02 : ∀ j, 0 ≤ j → j < 10 → testState C0 emptyCut 2 j = true := dataC02_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC03_0 : ∀ j, 0 ≤ j → j < 24 → testState C0 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 3) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC03_24 : ∀ j, 24 ≤ j → j < 48 → testState C0 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 3) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC03_48 : ∀ j, 48 ≤ j → j < 72 → testState C0 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 3) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC03_72 : ∀ j, 72 ≤ j → j < 96 → testState C0 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 3) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC03_96 : ∀ j, 96 ≤ j → j < 120 → testState C0 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 3) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC03_120 : ∀ j, 120 ≤ j → j < 121 → testState C0 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 3) 1 120 = true)

theorem levelC03 : ∀ j, 0 ≤ j → j < 121 → testState C0 emptyCut 3 j = true := (range_split (range_split (range_split dataC03_0 dataC03_24) (range_split dataC03_48 dataC03_72)) (range_split dataC03_96 dataC03_120))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_0 : ∀ j, 0 ≤ j → j < 24 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_24 : ∀ j, 24 ≤ j → j < 48 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_48 : ∀ j, 48 ≤ j → j < 72 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_72 : ∀ j, 72 ≤ j → j < 96 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_96 : ∀ j, 96 ≤ j → j < 120 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_120 : ∀ j, 120 ≤ j → j < 144 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_144 : ∀ j, 144 ≤ j → j < 168 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_168 : ∀ j, 168 ≤ j → j < 192 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_192 : ∀ j, 192 ≤ j → j < 216 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_216 : ∀ j, 216 ≤ j → j < 240 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_240 : ∀ j, 240 ≤ j → j < 264 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_264 : ∀ j, 264 ≤ j → j < 288 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_288 : ∀ j, 288 ≤ j → j < 312 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_312 : ∀ j, 312 ≤ j → j < 336 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC04_336 : ∀ j, 336 ≤ j → j < 355 → testState C0 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 4) 19 336 = true)

theorem levelC04 : ∀ j, 0 ≤ j → j < 355 → testState C0 emptyCut 4 j = true := (range_split (range_split (range_split (range_split dataC04_0 dataC04_24) (range_split dataC04_48 dataC04_72)) (range_split (range_split dataC04_96 dataC04_120) (range_split dataC04_144 dataC04_168))) (range_split (range_split (range_split dataC04_192 dataC04_216) (range_split dataC04_240 dataC04_264)) (range_split (range_split dataC04_288 dataC04_312) dataC04_336)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_0 : ∀ j, 0 ≤ j → j < 24 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_24 : ∀ j, 24 ≤ j → j < 48 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_48 : ∀ j, 48 ≤ j → j < 72 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_72 : ∀ j, 72 ≤ j → j < 96 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_96 : ∀ j, 96 ≤ j → j < 120 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_120 : ∀ j, 120 ≤ j → j < 144 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_144 : ∀ j, 144 ≤ j → j < 168 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_168 : ∀ j, 168 ≤ j → j < 192 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_192 : ∀ j, 192 ≤ j → j < 216 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_216 : ∀ j, 216 ≤ j → j < 240 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_240 : ∀ j, 240 ≤ j → j < 264 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_264 : ∀ j, 264 ≤ j → j < 288 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_288 : ∀ j, 288 ≤ j → j < 312 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC05_312 : ∀ j, 312 ≤ j → j < 333 → testState C0 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 5) 21 312 = true)

theorem levelC05 : ∀ j, 0 ≤ j → j < 333 → testState C0 emptyCut 5 j = true := (range_split (range_split (range_split (range_split dataC05_0 dataC05_24) (range_split dataC05_48 dataC05_72)) (range_split (range_split dataC05_96 dataC05_120) (range_split dataC05_144 dataC05_168))) (range_split (range_split (range_split dataC05_192 dataC05_216) (range_split dataC05_240 dataC05_264)) (range_split dataC05_288 dataC05_312)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC06_0 : ∀ j, 0 ≤ j → j < 24 → testState C0 emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 6) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC06_24 : ∀ j, 24 ≤ j → j < 33 → testState C0 emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 6) 9 24 = true)

theorem levelC06 : ∀ j, 0 ≤ j → j < 33 → testState C0 emptyCut 6 j = true := (range_split dataC06_0 dataC06_24)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC07_0 : ∀ j, 0 ≤ j → j < 1 → testState C0 emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState C0 emptyCut 7) 1 0 = true)

theorem levelC07 : ∀ j, 0 ≤ j → j < 1 → testState C0 emptyCut 7 j = true := dataC07_0

theorem allC0 : ∀ s ≤ 7, ∀ i < count C0 s, testState C0 emptyCut s i = true := by
  intro s hs
  interval_cases s

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · exact fun i hi => levelC02 i (Nat.zero_le i) hi

  · exact fun i hi => levelC03 i (Nat.zero_le i) hi

  · exact fun i hi => levelC04 i (Nat.zero_le i) hi

  · exact fun i hi => levelC05 i (Nat.zero_le i) hi

  · exact fun i hi => levelC06 i (Nat.zero_le i) hi

  · exact fun i hi => levelC07 i (Nat.zero_le i) hi

theorem lowC0 : Lower (dom C0) C0.roots C0.target 8 :=
  verifiedLower (C := C0) (cut := emptyCut) (cap := 7) (start := 4)
    (by decide) (by decide +kernel) (by simp [emptyCut])
    cachedOKC0 allC0 (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC12_0 : ∀ j, 0 ≤ j → j < 6 → testState C1 emptyCut 2 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 2) 6 0 = true)

theorem levelC12 : ∀ j, 0 ≤ j → j < 6 → testState C1 emptyCut 2 j = true := dataC12_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC13_0 : ∀ j, 0 ≤ j → j < 24 → testState C1 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 3) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC13_24 : ∀ j, 24 ≤ j → j < 48 → testState C1 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 3) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC13_48 : ∀ j, 48 ≤ j → j < 55 → testState C1 emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 3) 7 48 = true)

theorem levelC13 : ∀ j, 0 ≤ j → j < 55 → testState C1 emptyCut 3 j = true := (range_split (range_split dataC13_0 dataC13_24) dataC13_48)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_0 : ∀ j, 0 ≤ j → j < 24 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_24 : ∀ j, 24 ≤ j → j < 48 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_48 : ∀ j, 48 ≤ j → j < 72 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_72 : ∀ j, 72 ≤ j → j < 96 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_96 : ∀ j, 96 ≤ j → j < 120 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_120 : ∀ j, 120 ≤ j → j < 144 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_144 : ∀ j, 144 ≤ j → j < 168 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_168 : ∀ j, 168 ≤ j → j < 192 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_192 : ∀ j, 192 ≤ j → j < 216 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC14_216 : ∀ j, 216 ≤ j → j < 225 → testState C1 emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 4) 9 216 = true)

theorem levelC14 : ∀ j, 0 ≤ j → j < 225 → testState C1 emptyCut 4 j = true := (range_split (range_split (range_split (range_split dataC14_0 dataC14_24) (range_split dataC14_48 dataC14_72)) (range_split (range_split dataC14_96 dataC14_120) (range_split dataC14_144 dataC14_168))) (range_split dataC14_192 dataC14_216))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_0 : ∀ j, 0 ≤ j → j < 24 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_24 : ∀ j, 24 ≤ j → j < 48 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_48 : ∀ j, 48 ≤ j → j < 72 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_72 : ∀ j, 72 ≤ j → j < 96 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_96 : ∀ j, 96 ≤ j → j < 120 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_120 : ∀ j, 120 ≤ j → j < 144 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_144 : ∀ j, 144 ≤ j → j < 168 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_168 : ∀ j, 168 ≤ j → j < 192 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_192 : ∀ j, 192 ≤ j → j < 216 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_216 : ∀ j, 216 ≤ j → j < 240 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_240 : ∀ j, 240 ≤ j → j < 264 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_264 : ∀ j, 264 ≤ j → j < 288 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC15_288 : ∀ j, 288 ≤ j → j < 292 → testState C1 emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 5) 4 288 = true)

theorem levelC15 : ∀ j, 0 ≤ j → j < 292 → testState C1 emptyCut 5 j = true := (range_split (range_split (range_split (range_split dataC15_0 dataC15_24) (range_split dataC15_48 dataC15_72)) (range_split (range_split dataC15_96 dataC15_120) (range_split dataC15_144 dataC15_168))) (range_split (range_split (range_split dataC15_192 dataC15_216) (range_split dataC15_240 dataC15_264)) dataC15_288))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC16_0 : ∀ j, 0 ≤ j → j < 24 → testState C1 emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 6) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC16_24 : ∀ j, 24 ≤ j → j < 32 → testState C1 emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 6) 8 24 = true)

theorem levelC16 : ∀ j, 0 ≤ j → j < 32 → testState C1 emptyCut 6 j = true := (range_split dataC16_0 dataC16_24)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataC17_0 : ∀ j, 0 ≤ j → j < 1 → testState C1 emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState C1 emptyCut 7) 1 0 = true)

theorem levelC17 : ∀ j, 0 ≤ j → j < 1 → testState C1 emptyCut 7 j = true := dataC17_0

theorem allC1 : ∀ s ≤ 7, ∀ i < count C1 s, testState C1 emptyCut s i = true := by
  intro s hs
  interval_cases s

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · exact fun i hi => levelC12 i (Nat.zero_le i) hi

  · exact fun i hi => levelC13 i (Nat.zero_le i) hi

  · exact fun i hi => levelC14 i (Nat.zero_le i) hi

  · exact fun i hi => levelC15 i (Nat.zero_le i) hi

  · exact fun i hi => levelC16 i (Nat.zero_le i) hi

  · exact fun i hi => levelC17 i (Nat.zero_le i) hi

theorem lowC1 : Lower (dom C1) C1.roots C1.target 8 :=
  verifiedLower (C := C1) (cut := emptyCut) (cap := 7) (start := 4)
    (by decide) (by decide +kernel) (by simp [emptyCut])
    cachedOKC1 allC1 (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

theorem cut_sound : ∀ s ws, cut s ws = true →
    ¬ RunD (dom Parent) (Parent.target &&& dom Parent) s ws := by
  intro s ws h
  unfold cut at h
  rw [Bool.or_eq_true] at h
  rcases h with h0 | h1
  · exact cutSection_sound (by decide) (by decide) (by decide) (by decide) lowC0 h0
  · exact cutSection_sound (by decide) (by decide) (by decide) (by decide) lowC1 h1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent2_0 : ∀ j, 0 ≤ j → j < 9 → testState Parent cut 2 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 2) 9 0 = true)

theorem levelParent2 : ∀ j, 0 ≤ j → j < 9 → testState Parent cut 2 j = true := dataParent2_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent3_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 3) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent3_24 : ∀ j, 24 ≤ j → j < 40 → testState Parent cut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 3) 16 24 = true)

theorem levelParent3 : ∀ j, 0 ≤ j → j < 40 → testState Parent cut 3 j = true := (range_split dataParent3_0 dataParent3_24)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent4_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 4) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent4_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent cut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 4) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent4_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent cut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 4) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent4_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent cut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 4) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent4_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent cut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 4) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent4_120 : ∀ j, 120 ≤ j → j < 124 → testState Parent cut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 4) 4 120 = true)

theorem levelParent4 : ∀ j, 0 ≤ j → j < 124 → testState Parent cut 4 j = true := (range_split (range_split (range_split dataParent4_0 dataParent4_24) (range_split dataParent4_48 dataParent4_72)) (range_split dataParent4_96 dataParent4_120))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_360 : ∀ j, 360 ≤ j → j < 384 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_384 : ∀ j, 384 ≤ j → j < 408 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent5_408 : ∀ j, 408 ≤ j → j < 427 → testState Parent cut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 5) 19 408 = true)

theorem levelParent5 : ∀ j, 0 ≤ j → j < 427 → testState Parent cut 5 j = true := (range_split (range_split (range_split (range_split (range_split dataParent5_0 dataParent5_24) (range_split dataParent5_48 dataParent5_72)) (range_split (range_split dataParent5_96 dataParent5_120) (range_split dataParent5_144 dataParent5_168))) (range_split (range_split (range_split dataParent5_192 dataParent5_216) (range_split dataParent5_240 dataParent5_264)) (range_split (range_split dataParent5_288 dataParent5_312) (range_split dataParent5_336 dataParent5_360)))) (range_split dataParent5_384 dataParent5_408))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_360 : ∀ j, 360 ≤ j → j < 384 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_384 : ∀ j, 384 ≤ j → j < 408 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_408 : ∀ j, 408 ≤ j → j < 432 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 408 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_432 : ∀ j, 432 ≤ j → j < 456 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 432 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_456 : ∀ j, 456 ≤ j → j < 480 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 456 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_480 : ∀ j, 480 ≤ j → j < 504 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 480 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_504 : ∀ j, 504 ≤ j → j < 528 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 504 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_528 : ∀ j, 528 ≤ j → j < 552 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 528 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_552 : ∀ j, 552 ≤ j → j < 576 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 552 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_576 : ∀ j, 576 ≤ j → j < 600 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 576 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_600 : ∀ j, 600 ≤ j → j < 624 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 600 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_624 : ∀ j, 624 ≤ j → j < 648 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 624 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_648 : ∀ j, 648 ≤ j → j < 672 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 648 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_672 : ∀ j, 672 ≤ j → j < 696 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 672 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_696 : ∀ j, 696 ≤ j → j < 720 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 696 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_720 : ∀ j, 720 ≤ j → j < 744 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 720 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_744 : ∀ j, 744 ≤ j → j < 768 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 744 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_768 : ∀ j, 768 ≤ j → j < 792 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 24 768 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent6_792 : ∀ j, 792 ≤ j → j < 813 → testState Parent cut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 6) 21 792 = true)

theorem levelParent6 : ∀ j, 0 ≤ j → j < 813 → testState Parent cut 6 j = true := (range_split (range_split (range_split (range_split (range_split (range_split dataParent6_0 dataParent6_24) (range_split dataParent6_48 dataParent6_72)) (range_split (range_split dataParent6_96 dataParent6_120) (range_split dataParent6_144 dataParent6_168))) (range_split (range_split (range_split dataParent6_192 dataParent6_216) (range_split dataParent6_240 dataParent6_264)) (range_split (range_split dataParent6_288 dataParent6_312) (range_split dataParent6_336 dataParent6_360)))) (range_split (range_split (range_split (range_split dataParent6_384 dataParent6_408) (range_split dataParent6_432 dataParent6_456)) (range_split (range_split dataParent6_480 dataParent6_504) (range_split dataParent6_528 dataParent6_552))) (range_split (range_split (range_split dataParent6_576 dataParent6_600) (range_split dataParent6_624 dataParent6_648)) (range_split (range_split dataParent6_672 dataParent6_696) (range_split dataParent6_720 dataParent6_744))))) (range_split dataParent6_768 dataParent6_792))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent7_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent cut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 7) 24 312 = true)

theorem levelParent7 : ∀ j, 0 ≤ j → j < 336 → testState Parent cut 7 j = true := (range_split (range_split (range_split (range_split dataParent7_0 dataParent7_24) (range_split dataParent7_48 dataParent7_72)) (range_split (range_split dataParent7_96 dataParent7_120) (range_split dataParent7_144 dataParent7_168))) (range_split (range_split (range_split dataParent7_192 dataParent7_216) (range_split dataParent7_240 dataParent7_264)) (range_split dataParent7_288 dataParent7_312)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent8_0 : ∀ j, 0 ≤ j → j < 19 → testState Parent cut 8 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 8) 19 0 = true)

theorem levelParent8 : ∀ j, 0 ≤ j → j < 19 → testState Parent cut 8 j = true := dataParent8_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem dataParent9_0 : ∀ j, 0 ≤ j → j < 1 → testState Parent cut 9 j = true :=
  span_ok (by decide +kernel : span (testState Parent cut 9) 1 0 = true)

theorem levelParent9 : ∀ j, 0 ≤ j → j < 1 → testState Parent cut 9 j = true := dataParent9_0

theorem allParent : ∀ s ≤ 9, ∀ i < count Parent s, testState Parent cut s i = true := by
  intro s hs
  interval_cases s

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · exact fun i hi => levelParent2 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent3 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent4 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent5 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent6 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent7 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent8 i (Nat.zero_le i) hi

  · exact fun i hi => levelParent9 i (Nat.zero_le i) hi

theorem lowParent : Lower (dom Parent) Parent.roots Parent.target 10 :=
  verifiedLower (C := Parent) (cut := cut) (cap := 9) (start := 5)
    (by decide) (by decide +kernel) cut_sound
    cachedOKParent allParent (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

def domain : Nat := dom Parent
def roots : List Nat := Parent.roots
def pt6 (r : Nat) : Fin 6 → Bool := fun i => (sampleRows.getD r 0).testBit i.val
theorem roots_bits : ∀ r : Fin 24, roots.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem domain_lt : ∀ r : Fin 24, domain.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 24, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst domain T)
    (hlow : Lower domain roots T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots, Avail mask256 roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots hfan 0 roots roots rfl hsup0
  set out := (execN C.gates roots).getD C.output 0
  have hout : out &&& domain = T &&& domain := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 24
    · rw [domain_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : domain.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : domain < 2 ^ 24 := by decide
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

def baseFn (x : Fin 6 → Bool) : Bool := (18368771110335414272 : Nat).testBit (tableIndex x)
theorem target_ok : ∀ r : Fin 24, Parent.target.testBit r.val = baseFn (pt6 r.val) := by decide +kernel
theorem lower : ∀ t : Nat, HasCircuitSize 6 baseFn t → 10 ≤ t :=
  lower_to_circuit6 baseFn Parent.target 10 target_ok (by
    change ¬ (Parent.target &&& domain = 0 ∨ Parent.target &&& domain = domain)
    decide +kernel) lowParent

end PEqualNP.Outside.V_meta_103759__k11.Data

namespace PEqualNP.Outside.V_meta_103759__k11
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fn : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => (338842817906707107730931571765089927168 : ℕ).testBit (tableIndex x)
def wit : Circuit := ⟨[⟨.and, [1,2]⟩, ⟨.and, [5,7]⟩, ⟨.or, [3,6]⟩, ⟨.and, [8,9]⟩, ⟨.and, [4,6]⟩, ⟨.or, [1,2]⟩, ⟨.and, [3,12]⟩, ⟨.and, [0,5]⟩, ⟨.or, [13,14]⟩, ⟨.and, [11,15]⟩, ⟨.or, [10,16]⟩], 17⟩

set_option maxRecDepth 40000 in
theorem upper : HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_103759__k11

namespace PEqualNP.Outside.V_meta_103759__k11.Rename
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

end PEqualNP.Outside.V_meta_103759__k11.Rename

namespace PEqualNP.Outside.V_meta_103759__k11.Cofactor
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

end PEqualNP.Outside.V_meta_103759__k11.Cofactor
namespace PEqualNP.Outside.V_meta_103759__k11

open PEqualNP.MetaComplexity

def pi : Fin 7 → Fin 7 := ![0,1,2,3,6,4,5]
def f7r (x : Fin 7 → Bool) : Bool := fn (x ∘ pi)
def f6r (x : Fin 6 → Bool) : Bool := f7r (Fin.snoc x true)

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

theorem baseEq : ∀ x : Fin 6 → Bool, f6r x = Data.baseFn x := by decide +kernel

theorem lo6 : ∀ t : Nat, HasCircuitSize 6 f6r t → 10 ≤ t := by
  have h : f6r = Data.baseFn := funext baseEq
  rw [h]
  exact Data.lower

theorem lo7 : ∀ t : Nat, HasCircuitSize 7 f7r t → 11 ≤ t :=
  lift f7r true ⟨pt 42, by decide⟩ ⟨pt 0, pt 30, by decide⟩ lo6

theorem lower (t : Nat) (ht : HasCircuitSize 7 fn t) : 11 ≤ t :=
  lo7 t (Rename.preserves pi ht)

end PEqualNP.Outside.V_meta_103759__k11

theorem PEqualNP.Outside.V_meta_103759__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338842817906707107730931571765089927168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338842817906707107730931571765089927168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_103759__k11.upper, PEqualNP.Outside.V_meta_103759__k11.lower⟩
