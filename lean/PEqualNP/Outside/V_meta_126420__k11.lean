import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126420__k11.Core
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
    let q := fld page 13 (i % 64)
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

end PEqualNP.Outside.V_meta_126420__k11.Core

namespace PEqualNP.Outside.V_meta_126420__k11.Data
open PEqualNP.Outside.V_meta_126420__k11.Core PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def dataP0 : List Nat := []

def hashP0 : List Nat := [0x0]

def dataP1 : List Nat := []

def hashP1 : List Nat := [0x0]

def dataP2 : List Nat := [0x1b4ef1a000000000000da678c0000000000006d2bc78000000000003691e38000000000001b40f14]

def hashP2 : List Nat := [0x100040000000000010000000000000000a0000000000000003]

def dataP3 : List Nat := [0xa0fda57ce000000000507d2d7e700000000027c1695f380000000013e04b5f9c0000000009705a57ce00000000049ced2b8780000000024c7695c3e000000001260b4ae1c0000000008f55a07ce00000000047a2d2be700000000023c7695b3e0000000011e3260b4a0000000008f0da56c60000000004782f2be700000000023c1695f380000000011e0b4ad9c0000000008f05a47ce00000000047812d7e700000000023c096bb380000000011e0263b4a0000000008e05a57ce000000000452af83e700000000022817d5f380000000010e3b4afe00000000008705a57ce000000000418ed2b87c0000000020c769583e000000001063b4abe0000000000831a5af0f800000000418cf82d280000000020c63c16940000000010631e04b500000000080fda578e000000000407d2d7c7000000000203e1c769400000000100fb4af1c0000000008075a578c0000000004032d2bc68000000002019681e3000000000100ab4af1c,
0xda56cf70f8000000006d2b67387c000000003695b1fc38000000001b4ad8ee1e000000000da56c770e0000000006d2b633878000000003695b01c3c000000001b4ad1ff9c000000000da560ffce0000000006d2afa3e700000000036957c1f38000000001b4abc0f9c000000000da470ffce0000000006d23633870000000003681e31fe6000000001b40e15f9c000000000da06c670a0000000006d02fabe70000000003681695e380000000019e8b4af9c000000000cf05a57ce000000000647ed2bc7000000000323f695c3800000000190eb4ae10000000000c865a570d0000000006432d2384000000000321569dc2000000000190ab4ae1c000000000c845a67080000000006422d2b878000000003211681c38000000001904b40e10000000000a5af8e7f000000000052d787fe7000000000296bb3fc380000000014b5d9ce1f000000000a5aec670f00000000052d707fe7000000000296b7c1f380000000014a0f18fec,
0xde57ce7f00000000006d7fc63fb0000000003695e3ff38000000001b4af1cffc000000000da578e7f80000000006d2bc73fb0000000003695e39fc0000000001b4af1cf1f000000000da578c7f88000000006d2b8ffe70000000003695c3ff3c000000001b4ae1ff9c000000000da570ff8e0000000006d2b87be78000000003695c3df38000000001b4ae1cf9f000000000da570bfce0000000006d2b67fc70000000003695b3fc3c000000001b4ad9fe1c]

def hashP3 : List Nat := [0x31015400000000000000000000000000000000029802404605c0000000000000000010401e059017014801604d00000dc00000201d800000000001a8090098000000014003c0270000000000000000000000000000000000a802d011000000005b0190000000007,
0x158000000000000000001202d000000000001e81140bc02000f8014000000000000000006300000980c805800680b0000000024018009e040017800000004b000000000000000b000000000000000e80000000000000000000,
0x7e000000000001c00002f80100020100088000000000009800000000c000000000000002180840500000000000000025003006c000000028800009c03900e800c06c030021005c00001c000015c00000000000ac02800000001240000000000000000000,
0xd000000000000000000000000220064000000000000000000000000c4000000000000000000000001840ba0180000000000029000011800000000000cc05400000000f8014034025011c02a000000000000000001e000000000000000e0010000]

def dataP4 : List Nat := [0x80725aec670800000040389ced2b84000000201c3df695b1800000100cb4af18fe00000008065a570ffce0000004032d2b843e7c000002019695b3fc3800000100cb4ad9fe100000008065a56c7f080000004032d2b63b840000002019695b19c3400000100cb48d8ce1000000080648fda5708000000403242ad2b840000002019211681c2000000100c4b5d9fe100000008061305a570800000040307bed2b67c00000201803f695e3000000100ab4ae1ff9c0000008055a56c670e000000402a432d2b84000000200f695b19e30000001007b4ad8ce10000000802da06c67080000004012d03633840000000003695e39fc0000000001b4ae1ff9c000000000da56cff0e0000000006d2b67387c000000003695b19c3c000000001b4ac1ff9c000000000da55f07ce00000000052d787fe700000000027c1695f380000000011e0b4af9c0000000008f025afce000000000418ed2b87c0000000020c63c169400000000101fb4af1c,
0x8085a570ffce0000004042d2b67387c000002021695b19c3e0000010104b5d8ce1f000000808139da570f8000004040782d2b63000000201f695eb5f3800000100fb4ae1ff9c000000807da57087ce000000403ed2b843e3000000201f695c21ce600000100fb4ad8ee10000000807da56c678c000000403ed2b63387c00000201f695b19c3800000100fb4ad8ce1a000000807da56c6708000000403ed2363384000000201f219695c2000000100f4b5e10f9c000000807a5aec670f800000403d2d763384000000201e4e7695c3e00000100f273b4ae10000000807939a5af08000000403c7bed2be7000000201e3df695b1800000100f1ef4b5d8c0000008078f7939da5000000403c782d2b63000000201e319695c2000000100f18c1efb4a000000807831da5708000000403ad2b843e7000000201d695b3fc2000000100eb4ad8ee100000008075a56c670f000000403ad2b63384000000201d695b01c2000000100e908b4ae10,
0x80f8c625af08000000407c6307bed2800000203e3183de96a00000101f14abefd8c00000080f873da56c6000000407c296d2be7000000203e0e7695c2000000101f063b4af5a00000080f831da5739800000407c18ed2b87c00000203e0c7695c2000000101f063b4ae0000000080f831da5600000000407c18d2d784000000203e0c63df69400000101eb4ae10f9c00000080f5a56c67080000004072d2b87fe70000002039695c21f3e00000101cb4ad9fe1000000080e5a56c670f800000406ad2b63387c00000202f6bfb19c20000001017b4ae10f9c00000080bda56c678c000000405ed2b63384000000202f691b19c20000001017b40d8ce1000000080ba5aec6708000000405c9ced2b84000000202e3df695b18000001015b55d8ce1000000080ada46c67080000004056d03843e7000000202b681b19c200000010154bfd8ce1000000080a939da070800000040547bed03630000002027695e31fc0000001010b5ad8ce1f,
0x80fa526c6708000000407d2136f784000000203e821b19d6a00000101f410b4af9c00000080fa0825afce000000407cffed2be7000000203e4f7695c2000000101f273b5be1000000080f939dad708000000407c9ced2bc6000000203e4e7695c3800000101f273b4ae1a00000080f939da5708000000407c9ced2384000000203e4e696bc2000000101f271b4ae1000000080f931da5708000000407c94ed2b84000000203e4856f7c2000000101f1ffb4af9c00000080f8f7dad6c6000000407c7bed2be7000000203e3df695f1800000101f1efb4ae7300000080f8f7da56ce000000407c7bed2b63800000203e3df695b1800000101f1efb48d8c00000080f8f7cc65a5000000407c7be52b63000000203e3df21969400000101f1ef4b5f9c00000080f8f7a5aec6000000407c7bc9ced2800000203e3de4e696a00000101f1e5b4ad8c00000080f8f1da56c6000000407c782d2be7000000203e319695f3800000101f18cb4ae10,
0x80fda56847ce000000407ed2b07fe7000000203f695821f3800000101fb4ac0cf9c00000080fda56007ce000000407ed2afbfe7000000203f6956bfe3800000101fb48e10f9c00000080fda46c6708000000407ed03633c6000000203f639695c2000000101fb08f5af9c00000080fd39da5708000000407e7bed2b63000000203f319695c2000000101f94ad8ce1000000080fc865a578e000000407e432d2b84000000203f211695c3800000101f6f3b4ae1000000080fb085a56c6000000407d632d2b84000000203e96fb19c2000000101f4b5f5af9c00000080fa5af0ffce000000407d2d7843e7000000203e96bc21f1800000101f4b5e10e7300000080fa5af007ce000000407d2d76b384000000203e96bb39c2000000101f4b5d8ee1000000080fa5aec678c000000407d2d763387000000203e96bb19c3400000101f4b5d8ce1000000080fa5aec2708000000407d2d7003e7000000203e96b219c2000000101f4a5d8ce10,
0x80fda57ad7c6000000407ed2bd43e7000000203f695e95f3800000101fb4af40f9c00000080fda578e7f0000000407ed2bc63fb000000203f695e31f9c00000101fb4af18f9c00000080fda5739fce000000407ed2b87fe7000000203f695c39f3800000101fb4ae1af9e00000080fda570d7ce000000407ed2b843e7800000203f695c21f3800000101fb4ae10f8e00000080fda57087c6000000407ed2b843c7000000203f695c21ce600000101fb4ae00f9c00000080fda56d6708000000407ed2b67f87000000203f695b3dc2000000101fb4ad9ce1f00000080fda56ce708000000407ed2b67380000000203f695b1dc3400000101fb4ad8ee1000000080fda56c678e000000407ed2b633c6800000203f695b19e3000000101fb4ad8cf1000000080fda56c670f000000407ed2b63387000000203f695b19c3400000101fb4ad8ce1800000080fda56c6708000000407ed2b61384000000203f695b01c3800000101fb4ad0ce10,
0x831d847ad7f0000000418d2d7d6bf800000020c696bce7fc00000010634b5e10ff0000000831a5af087f0000000418d2d7803f800000020c696b801fc0000001063410b4afe0000000831a0825aff0000000418cffed2bf800000020c63ff695fc00000010631efb4aff00000008318f7da57f0000000418c7bd2d7f800000020c63c1695fc00000010631e0b4af9c0000008318f05a5708000000418c782d2b6300000020c63c04e76940000010631e01efb4a0000008318c65a57f0000000418c296d2bf800000020c1695c21fc6000001042b6be10fe000000081fda57087ce00000040fed2b63384000000207f211b19c2000000103f4b5d8ce1000000081f939da570800000040fc7bed2b63000000206b681b19c20000001031b4af18fe0000000817da56c6708000000407ed7f633c6000000203f6b7b19c2000000101fb5ae10f9c00000080fdad6ce708000000407ed6b63384000000203f695ebff3800000101fb4af5af9c,
0x8528f025aec60000004282d2be73f80000002109695f39fc0000001084b4af18fe0000000842073da57f000000041ced2bd6bf800000020e7695c21fe0000001073b4ae10fe0000000839a5af087f000000041cc7bed2bf800000020c76d7eb5fc0000001063b4af7bfe0000000831da57ad7f8000000418ed2bd6bf800000020c7695ea1fc0000001063b4af4afe0000000831da57a07f0000000418ed2bc63f800000020c7695ce7fe0000001063b4ae73fe0000000831da57387f0000000418ed2b98ff800000020c7695cc1fc0000001063b4ae52fe0000000831da570fff0000000418ed2b87fe700000020c7695c21fe0000001063b4ae10fe8000000831da57087f0000000418ed2b843f000000020c7695c21c3e000001063b4ae00fe0000000831da56f0708000000418ed2b63387c0000020c7695a11fc0000001063b4ac63fe0000000831da56007f0000000418ed2afbff800000020c7691c21fc0000001063b40e10fea,
0x8a55f7ec67f0000000452af836338400000022957c17dfb1800000114a9efd8cfe00000008a54c65f7ff00000004529633843f80000002294821b19fc000000114a273beffe00000008a50f7df06c60000004528782d2be700000022943197dffc0000001140bead8ce100000008a00f7df56c60000004500782d2be700000021df695b19fc00000010e7b4afe0fec000000873da57e77f0000000439ed2be73f800000021cf695b19ff00000010e7b4ad8cff0000000873da56c67f4000000439ed2b633f800000021cf681b19fc00000010e74b5d8cfe0000000873939da57f00000004382d2b633c600000021c1695b19c200000010e00e7b4ad8c00000085fda57ce7f000000042d6d2be73f8000000215f695f39fc00000010a5beff9cfe0000000852df06c67080000004296d2be73fc000000214b695f39fc00000010a5b4af8cfe0000000852da56c670f8000004296c23e73f8000000214a96bf39fc00000010a51e0b4ad8c,
0x8c65a578c7f00000004632d2b843fc0000002319695c21fd000000118cb4ae10fe00000008c65a57087e00000004632d2b84387c000002319695bc1c2000000118cb4abe0e100000008c65a55e07080000004632d23843f80000002319681c21fd400000118c4b5f9cfe00000008c625af087f800000046312d7843f800000023187c1695c2000000118c1efbcafe00000008c60f7da57f800000046307bed2bfa00000023183df695fc000000118c1efb4afc00000008c60f7da570f80000046307bed2b7800000023183df6957c000000118c1efb4abc00000008c60f7da47f000000046307bed03fa80000023183de96bfe000000118c1ef4b5fe00000008c60f05a57f80000004630782d2be700000023183c1695eb400000118c1e0b4ae100000008c60f05a55f780000046307812d78400000023183c03df69400000118c1e01ef4b50000008c05a57ce7f00000004600782d2be700000022957dff39fc000000114abefd8cff0,
0x8f025aec67ad00000047812d76338400000023c096bb19bde0000011e04b5befd8c0000008f025ada57ce0000004781042d2b6300000023c082096bb180000011e0273b4aff00000008f0139da57f780000047809ced2be700000023c04e7695eb40000011e0273b4ae100000008f0139da56f780000047809ced2afbc0000023c04e696bc200000011e0210b4ad8c0000008f0108139da500000047807fed2be700000023c03df795b180000011e01efb4af9c0000008f00f7da57c600000047807bed2b9cc0000023c03df695b180000011e01efb48d8c0000008f00f7cc65a500000047807bd2d7e700000023c03de96bb180000011e01ef273b4a0000008f00f7939a5a800000473ad2be73f80000002381695b19c200000011c01efb4ad8c0000008ce5a57ce7f00000004672d2b843f80000002339695c01fc000000119c1ffb4afe00000008c65e57087f00000004632d2be73fc0000002319695f39fc000000118cb4af90fe0,
0x8f05a57ce7e70000004782d2be03e700000023c1695eb5f380000011e0b4ae1ff9c0000008f05a57087ce0000004782d2b843e300000023c1695c21ce60000011e0b4ae00f9c0000008f05a56f7fce0000004782d2b7b3e700000023c1695b19ff80000011e0b4ad8cffa0000008f05a56c67f80000004782d2b633fbc0000023c1695b19fbc0000011e0b4ad8cf9c0000008f05a56c67c80000004782d2b633d680000023c1695b19ea00000011e0b4ad8cf180000008f05a56c67080000004782d2b6337bc0000023c1695b01f380000011e0b4ac00f9c0000008f05a55f7fce0000004782d2afbf6300000023c16957d5f380000011e0b48d8ce100000008f05a05a57ce0000004782c22d2be700000023c1401695f380000011e09efb4ad8c0000008f04c65a57080000004782632d2afbc0000023c1211695f380000011e04b5f9cfe00000008f025af087ce00000047812d7633fc00000023c096bb19fde0000011e04b5d8cf9c,
0x8f7939dad7f000000047bc9ced2bfc00000023de4e7695fd00000011ef273b4afe00000008f7939da57e000000047bc9ced2b87c0000023de4e7695bc00000011ef273b4abe00000008f7939da47f000000047bc9ced03fa80000023de4e7295fc00000011ef2734b5ff00000008f7939a5aff000000047bc9ccf82d280000023de4c7695fc00000011ef260b4aff30000008f79215bdff000000047bc87ed2b6300000023d9695f39fc00000011ecb4ad8cff00000008f55a57ce7f000000047aad2b633fc00000023d5681b19c200000011ea1efb40d8c0000008f45a56c670800000047a07bed2b6300000023cb695b19fc00000011e54b5d8cfe00000008f1da56c67f0000000478c9ced2bf800000023c17dfb19eb40000011e0bead8cf5a0000008f05e56c67080000004782d2be73ff00000023c1695f39fe00000011e0b4af9cfef0000008f05a57ce7f60000004782d2be73fa80000023c1695f39fc00000011e0b4af9cfde,
0x8f7d0fda56c600000047be7a2d2b6300000023df3c1695b180000011ef98cb4aff00000008f7cc65a57f000000047be632d2af800000023df295b19fc00000011ef948d8cfe00000008f7c8fda56c600000047be432d2bf800000023df211b19f800000011ef6e0b4ad8c0000008f7b5aec67f000000047bd9ced2bf800000023debc1695b180000011ef58cb4afe00000008f7a5fec67f500000047bd2df633f800000023de96bf39fe00000011ef4b5f9cfe00000008f7a5afc67f000000047bd2d79cff800000023de96bb59fc00000011ef4b5d9cfe00000008f7a5aec67f800000047bd2d7633fa00000023de96bb19fc00000011ef4b5d8cfc00000008f7a5aec670f80000047bd2d76337800000023de96bb09fc00000011ef4b5be0d8c0000008f7a5acc67f000000047bd2d57836300000023de96ab19fc00000011ef4a5d8cfe00000008f7a526c67f000000047bd2136f7f800000023de83f695b180000011ef3e0b4ad8c,
0x8f7da57ce7e000000047bed2be33fc00000023df695f19fc00000011efb4ae73ff00000008f7da5739ff000000047bed2b87fe700000023df695bc1f380000011efb4adacfe00000008f7da56ce7f000000047bed2b63bf800000023df695b19ff00000011efb4ad8cff10000008f7da56c67f800000047bed2b633fa00000023df695b19fc00000011efb4ad8cfd00000008f7da56c67e000000047bed2b63387c0000023df695b19bc00000011efb4ad8cdc00000008f7da56c27f000000047bed2b07f6300000023df6957c1f380000011efb4abe0d8c0000008f7da55e06c600000047bed2ae33f800000023df691f39fc00000011efb48d8cff00000008f7da46c67f500000047bed23633fa00000023df691b19fc00000011efb48d80d8c0000008f7da07ce7f500000047bed03633fe80000023df681b19fd40000011efb40d8cfe80000008f7da06c67e500000047bed036236300000023df6817d5b180000011efa73b4afe0,
0x939a5ab087f000000049cd297843f800000024e6949c21fc0000001273410eb5fe00000009399f05a570800000049c6d2b843f800000024e296bc21fc0000001270b4ae10ff30000009365a57087f000000049b2d2b6338400000024c7695c21fc00000012634b5e10fe00000009305a57087fd8000004982d2b843fcc0000024c096bc21fe6000001253b4ae10fe0000000929a5af087f0000000494adef843f8000000249d695c21fc0000001242b7be10fe00000009212427087f00000004902def843f80000002481695c21fe600000121fb4ad8ce1000000090f939da57080000004842d2b63387c0000024207c1695b18000001210273b4ae1f0000008ffda57ce7f000000047fed2b673f800000023fe96bf39fc00000011f0b4ad8cfe00000008f85a56c670800000047bef83633d680000023df795b19fc00000011efb5bd8cfe00000008f7dad6c67f000000047bed2be73fc00000023df695f39fd00000011efb4af9cfe0,
0x939da57087f400000049ced2b843f800000024e7695c21fa0000001273b4ae10fc0000000939da570870f80000049ced2b7838400000024e769583fc20000001273b4abe0e10000000939da47087f980000049ced23843fc00000024e7691c21fd4000001273b48e10fe8000000939da47087f000000049ced236038400000024e7681e31fc0000001273b40e10ffb000000939da07087fd00000049ced03843fa80000024e7681c21fd0000001273b40e10fca000000939da06c470800000049ce87ed2b8400000024e73df695fc000000127394ae10fe0000000939c8fda570800000049ce423843f000000024e6dc1695c200000012736b5e10fe0000000939b085a57f000000049cd782d2b8400000024e697fc21fd40000012734b7e10fe0000000939a5af8c7f000000049cd2d7843fc40000024e696bc21fe00000012734b5e10fe8000000939a5af087f000000049cd2d7843f000000024e696bc21c3e0000012734b56e0e10,
0xa005a57ce7f000000050012d7e73f800000027ff695f39fc00000013ff4b5f9cfe00000009f85a56c67080000004f82d2be73f800000027c1695c21f380000013e0b4ad8cf9c0000009f05a56c67080000004f82d2b003e700000027c096bb19c200000013e03ffb4af9c0000009ce5a57ce7f00000004e72d2b843f80000002739695b19fc000000139cb4ac00fe00000009ce1ffda57f00000004bded2be73f800000025c1695b19c2000000127fb4ae1cfe000000093fda46c670800000049eed2b843f800000024f696bc21fc0000001277b40d8ce10000000939dbdf087e000000049ced6f843f800000024e76b5c21fc0000001273b4af18ff8000000939da578c7f800000049ced2bc63fa00000024e7695e31fc0000001273b4af10fe0000000939da570fff800000049ced2b87fe700000024e7695c3feb4000001273b4ae1cfe0000000939da570d7f000000049ced2b843fe00000024e7695c21fe2000001273b4ae10ff0,
0xa526def087f000000052936b3843f80000002949b19c21fc00000014a4d80e10fe0000000a524847087f00000005283633c63f80000002941b19c21fd00000014a0d84e10fe0000000a505a46c67080000005282423843fb000000294096fb19c20000001494f5af9cfe0000000a4a7087deff000000052536f7843f80000002909c21f7bfc0000001484dbde10fe0000000a426daf087f000000052136b3843f80000002909b41c21fc0000001484d8ce10fc0000000a425a578c7f00000005212d03603840000002908dc1695c200000014844b5f18fe0000000a0fda56c6708000000507d2d7633840000002821eb5f39fc0000001410eb5f9cfe0000000a086ce75aff00000005043633ad7fc0000002821b19d6bfc0000001410b4af9cff0000000a085a57ce7f00000005042d2be33f80000002821695b19c3e0000014105e0b4ad8c000000a0825afce7f800000050412d7e73f8000000282096bf19fc00000014104b5d8ce1f,
0xa5aec67087fc00000052d7633843fc400000296bb19c21fe00000014b5d8ce10fe8000000a5aec67087f000000052d7633843f4000000296bb19c21f800000014b5d8ce10e1f000000a5aec66f070800000052d7613843fc000000296bb09c21fc00000014b5d08f9cfe0000000a5ae0fec670800000052d7043e73f8000000296b801f39fc00000014b5beff9cfe0000000a5adf06c670800000052d6d2b87fe7000000296b4e7c21fc00000014b5a1fd8ce10000000a5acf7ec67f000000052d6633843f8000000296b23fb19c200000014b590ce10fe0000000a5ab79f087f000000052d5b8363384000000296ace7c21fc00000014b5610d8cfe0000000a5aaf06c670800000052d5633843f80000002969c21f39fc00000014b4d8ce10ff0000000a5a6c67087f000000052ab633843fa8000002955b19c21fc00000014aab4ad8ce10000000a555a06c670800000052a92ff63384000000294bb19c21fc00000014a4e10f9cfe0,
0xa5afad7c67f000000052d7d43e73f8000000296be95f39fc00000014b5f40f9cfe0000000a5af8c7f07f600000052d7c63f3bf8000000296be31f39fc00000014b5e73f9cfe0000000a5af0ffce7f000000052d7843ef3f8000000296bc21f59fc00000014b5e10f9cff0000000a5af087ce7f400000052d7843e73f8000000296bc21f39f800000014b5e10f94fe0000000a5af087c67f800000052d7843e33f8000000296bc21ce7fe00000014b5e10e73fe0000000a5af0870ffce00000052d7803e73f8000000296bb79c21fe00000014b5dbce10fe0000000a5aed67087f800000052d76b3843f8000000296bb39c21fe00000014b5d9ce10fe0000000a5aece7007f000000052d763b843f8000000296bb19e31ff00000014b5d8cf18ff0000000a5aec678c7f400000052d7633c63f8000000296bb19e21fc00000014b5d8ce1fff0000000a5aec670ffce00000052d763387fd6800000296bb19c39fc00000014b5d8ce1afe0,
0xb636c67087f00000005b1ad2b843f80000002d6bb19c21fc0000001673b4ae10fe0000000b086c67ad7f00000005842d2be73f80000002c21695b19fe0000001610b4ad8cfe8000000b085a56c67f00000005841b82d2b630000002be1695b19c200000015e0b4ae10f9c000000af05a57087c60000005782d2b633d68000002bc1695b19c2000000159cb4ae10fe0000000ac67087ad7f00000005632d2b843fc0000002b19695c21fc000000158c5e0b4ae10000000aad6c67087f0000000556ad2b633f800000029efeb5f39fc00000014e0b4ae10f9c000000a705a56c670800000052ff843e73fa800000297fb19e31fc00000014bfd8ce10ffa000000a5fec67087f500000052ff633843fa000000297fb19c21f940000014bfd88d8ce10000000a5bf087ce7f000000052df633843fc000000296fb19c21fd40000014b7d8ce10fe8000000a5bec67087f000000052df60363384000000296beb5f39fe00000014b5f5af9cfe0,
0xc9cda57087f0000000647f633843d6800000323f695c21fd800000191fb4ae10fce000000c8fda57087ce000000647ed2b633c6000000323f695b19c2000000191bb4ae10fe0000000c87da56c67080000006432d2bc73f80000003219695c21fe000000190cb4ae10fec000000c865a57087f00000006432d2b84387c000003219695b3fc2000000190cb40b4ae10000000c8648fda570800000064236b3843f80000003211b19e31f80000001908d8ce10fc8000000c846c67087e00000006423603843f300000032116bfc21fd8000001908b5be10fe0000000c845a570ffce0000006422d2b873f80000003211695c21fe2000001908b40e10ff3000000c0fda56c67080000005f82d2b633840000002defb19c21f800000016f3b4ae10fe0000000b785a56c67080000005b92d2b843f80000002dc1b19c21eb40000016e0b4ae10fec000000b705a57087e70000005b82d2b843e70000002dc1695b19e300000016e0b4ad8ce10,
0xd846c67a87f00000006c23633843f00000003611695c3ff38000001aa5d8ce10fe0000000d52da56c67f000000069cf843d6bf800000034e7695c21fe0000001a73b4ae10fe0000000d31da57087f0000000692b633843f80000003485c21ef7fc0000001a42b7be10fe0000000d0fda57087ce000000687ed2b843e3000000343f695b19eb4000001a1fb4ad8ce10000000d085a56c670f800000683ed2b633840000003415b19c3feb4000001a0ab4ae1ff9c000000d005a570ffce00000067bf633d6bf800000033df695f39fc00000019efb4ad8cff0000000cf7da56c67f400000067bed2b633f800000033d1695b19c200000019e0b4ad8ce10000000cf04f7da56c60000006632d2be73f80000003319695c21fe000000198cb4ae10fe0000000cc65a55f070800000066327bed2bf80000003295b19eb5fc000000194ad8ce10fe0000000ca55f7ec67f0000000652a7bf633f80000003291b19c21fc0000001939d8ce10fe0,
0xda06c67ad7c80000006d03633c63fc0000003681b19e31fc0000001b40d8cf10fea000000da06c67087fd8000006d03633843fe8000003681b19c21ff0000001b40d8ce10fea000000da06c67087f40000006d03633843f68000003681b19c21f94000001b40d8ce10fc8000000da06c67087cc0000006d03633843e20000003681b19c21c2a000001b40d88e10fcc000000da06c47087ce0000006d03623633840000003681b09c21fc0000001b40d80d8cf18000000da06847ce7f00000006d03003e73fa80000036817d5b19c20000001b40b7bd80e10000000da05aaec67080000006d02d2b87fe70000003681695b19c38000001b1fb4ae10f9c000000d8fda56c67080000006c72d2b843f80000003611eb5fc1ff8000001b08f5afcefe0000000d847ad7ce7f80000006c23d6be73fa0000003611eb5f39fc0000001b08f50f9cfe0000000d847a57ce7f00000006c23d03e73f80000003611c21f39f80000001b08d8cf5aff0,
0xda47087ce7f40000006d23843e73f80000003691c21f19fc0000001b48e10f80f9c000000da4708739ff00000006d23803e73f80000003691b19e31ff0000001b48d8cf18fe8000000da46c678c7f00000006d23633843fe8000003691b19c21ff0000001b48d8ce10ff3000000da46c67087f80000006d23633843fa8000003691b19c21fd0000001b48d8ce10fe0000000da46c67087e50000006d23633843f20000003691b19c21f80000001b48d8ce10f90000000da46c67087c00000006d2363384387c000003691b11b19c20000001b48d80e10f9c000000da46c06c67080000006d23003e73f800000036916bfb19c20000001b40f5af9cff0000000da07a87ce7f50000006d03d2be73f80000003681e31fc1fd8000001b40f18fccfe0000000da07087ce7fd0000006d03843e73fa8000003681c21f39fd0000001b40e10f9cfca000000da07087c67f50000006d03843e23e70000003681c21ce7fd4000001b40e00f9cfea,
0xda56066cff080000006d2b003e73fa0000003695801f39fc0000001b4ac00f9cfc0000000da560070ffce0000006d2b00318ff8000000369580183ff38000001b4abfff9cfe0000000da55f7fce7f80000006d2afbfe73f800000036957dff19fc0000001b4abefd8ce1f000000da55f7ec66f00000006d2afabe73f800000036957c1f39fc0000001b4abe0e10f9c000000da55f06c67ce0000006d2af836338400000036957c1b19bde000001b4abe0beff9c000000da55e77ce7f00000006d2af03633840000003695719f39fc0000001b4ab8ce10fe0000000da55c65f7ff00000006d2adefc63f800000036956bfe39fc0000001b4ab5fe1ff9c000000da55afec77080000006d2ad7f6338680000036956b5b19c3e000001b4ab55d8ce10000000da55a7ec670f8000006d2ad3b67f840000003695699b19c20000001b48f5af9cfe0000000da47ac7ce7f00000006d23c63f83fb0000003691c21f39fe0000001b48e10f9cfea,
0xda56c67077080000006d2b633803f40000003695b19bdfc3e000001b4ad8cde0f5a000000da56c66f07080000006d2b633703840000003695b19b3fc38000001b4ad8cd9ce1f000000da56c66c9f080000006d2b63363f87c000003695b15b19c20000001b4ad88e10fcc000000da56c27087f80000006d2b613843f80000003695b01ea1f38000001b4ad80f40f9c000000da56c070ffce0000006d2b603873f80000003695b01c21fe2000001b4ad80d8ee10000000da56c06c670d0000006d2b47f633840000003695a19c21fc0000001b4ad0ce10e1f000000da56847ce7f40000006d2b423e73f80000003695a01f39fc0000001b4ac63f9cfe0000000da5631f087f00000006d2b18f633f8000000369583ff39fc0000001b4ac1fe10f9c000000da560fec67ce0000006d2b07f633840000003695821f39fc0000001b4ac10d8ce1f000000da5607ec67080000006d2b033e73f80000003695819c3ff38000001b4ac0ce10f9f,
0xda56c670ffce0000006d2b63387fe40000003695b19c3feb4000001b4ad8ce1ff50000000da56c670ff8c0000006d2b63387bf80000003695b19c3df9c000001b4ad8ce1cffc000000da56c670e7f80000006d2b633873fb0000003695b19c39fc0000001b4ad8ce1ce1f000000da56c670d7fd0000006d2b63386bfc0000003695b19c35fd4000001b4ad8ce1afe0000000da56c670d70f8000006d2b633863f80000003695b19c2bfe0000001b4ad8ce14fe0000000da56c6709ff80000006d2b63384bf80000003695b19c21ff0000001b4ad8ce10ff1000000da56c67087f80000006d2b633843fa0000003695b19c21fc2000001b4ad8ce10fe0000000da56c67087e80000006d2b633843f20000003695b19c21f80000001b4ad8ce10f1f000000da56c67087780000006d2b633843b80000003695b19c21c7e000001b4ad8ce10e1f000000da56c670870f0000006d2b63384385c000003695b19c1ffc0000001b4ad8ce0fe10,
0xda56de7087f00000006d2b6c7843f80000003695b59c21fe0000001b4adace10fe0000000da56cff0ffce0000006d2b67f873f80000003695b3fc21fe6000001b4ad9fe10e1c000000da56cf7087f00000006d2b67387ff80000003695b39c21fe0000001b4ad9ce10fe0000000da56ce70870f8000006d2b673803f80000003695b27c21fc0000001b4ad8ee1afe0000000da56c77087f80000006d2b63b843fa8000003695b1dc21fc0000001b4ad8ee10e1f000000da56c67a87c80000006d2b633d43e00000003695b19e81f20000001b4ad8cf1cfe0000000da56c678d7f00000006d2b633c63fe0000003695b19e31fe0000001b4ad8cf18fe8000000da56c678c7f00000006d2b633c63f00000003695b19e31e3e000001b4ad8cf10ff0000000da56c67887f40000006d2b633c43f80000003695b19c61fc0000001b4ad8ce1fffc000000da56c670fffd0000006d2b63387ffc0000003695b19c3ffde000001b4ad8ce1ffde,
0xda570d7ce7f00000006d2b857e73f80000003695c27f39fc0000001b4ae10fbcfe0000000da57087d67f00000006d2b843e7bf80000003695c21f39ff0000001b4ae10f9cff1000000da57087ce7f80000006d2b843e73fa0000003695c21f39fc2000001b4ae10f9cfe0000000da57087ce7e80000006d2b843e73f00000003695c21f29fc0000001b4ae10f8efe0000000da57087c67f80000006d2b843e33fa0000003695c21f19fc0000001b4ae10f8cfc0000000da570878e7f00000006d2b8439cffc0000003695c21ce7fd0000001b4ae10e73fe0000000da5708739fe00000006d2b8439c3fcc000003695c21cc7fc0000001b4ae10e60ff3000000da570870ffce0000006d2b84387fe38000003695c21c3ff18000001b4ae10e1fe73000000da57007ce7f40000006d2b803e73f80000003695c01f39f80000001b4ae00e63fe0000000da570070ffce0000006d2b783843e70000003695b7bc21fe2000001b4adbce10ff0,
0xda578c7e77f40000006d2bc63f3bf80000003695e31f99fc0000001b4af18fc0fce000000da578c7ce7fc0000006d2bc63e73fc0000003695e31f39fd0000001b4af18f9cfe0000000da578c7c67f00000006d2bc63deff80000003695e21fc1fd8000001b4af10fcefe0000000da57887e67f00000006d2bc43e73f80000003695e11f39fc0000001b4af00f9cfe0000000da573ffce7f00000006d2b9cfe73fc0000003695ce7f39fc0000001b4ae73f90fe0000000da5739f8c7f00000006d2b9c3e73f80000003695cc7f39fc0000001b4ae60f9cfe0000000da57297ce7f00000006d2b8c7e73f80000003695c3ff39ff8000001b4ae1ff9cff0000000da570ffce7f60000006d2b87fe73fa8000003695c3ff39fc0000001b4ae1ff9cfde000000da570ffce7e70000006d2b87fe73e7c000003695c3ff01f38000001b4ae1ff5ff9c000000da570ffad7ce0000006d2b873e73f80000003695c39c3ff38000001b4ae1af9efe0,
0xdad6ce7087f00000006d6b633843f800000036abb19c21fd4000001b55d8ce10fe0000000da5f087ce7f00000006d2f633843fc0000003697b19c21fc0000001b4af7bf9cfe0000000da57affce7f00000006d2bd6be73fe0000003695eb5f39fe0000001b4af5af9cfe8000000da57ad7ce7f00000006d2bd6be73f00000003695eb5f19fe0000001b4af5af8cfe0000000da57ac7ce7f00000006d2bd43e73fc0000003695ea1f39fd4000001b4af50f9cfe0000000da57a87c67f00000006d2bd43e03e70000003695e95f39fc0000001b4af48f9cfe0000000da57a07ce7f50000006d2bd03e73f80000003695e81f01f38000001b4af18ff8ffc000000da578c7f87fe0000006d2bc63fb3fe0000003695e31fd9fe0000001b4af18feafec000000da578c7f47f60000006d2bc63f83ff0000003695e31fc1fe6000001b4af18fe0fee000000da578c7f07f60000006d2bc63f7bf80000003695e31f9dff0000001b4af18fceff0,
0xdf7fad7ce7f00000006fbf633ad7f800000037c1b19c21eb4000001bcad8ce10fe0000000dbdf087297f00000006def6f7843f800000036f7b19c21f80000001b6bf5af9cfe0000000dafec678c7f00000006d7f633843fa00000036b7c21f39fc0000001b5bd9fe10fe0000000dadec67087f00000006d6f603843f800000036b5c21f39fc0000001b5ae10e73fe0]

def hashP4 : List Nat := [0x9820001260da80002c700005600000000000c940000002238cac00013800000006bc0000000000a640000af053c0005080000db800000000000000000000000e5042e1aa0000000000000000000059200020a80000000000000000000000,
0x29809780000000000404000000000143000000000013a800037d000000000021e00000000000000000000000000000093400000026492f891600000000000000000000000000000005800000000000000000002af0000000000000167800011e0242900000000000,
0xde263800000038c000000000000000000000000000000000000000222800000000000010f812c02700000009da000000000000000000000000000000000468000000000000047c20406e81400000000000a285ca00000000000000a30000000000000,
0xae400000000000000b00000e4840865800003b00000000000000000a6e0890000924280000000016c000288000000046200000000000000001bf0000000000000000000003c000000075000000000003d81e50000778502000000000063c3df0000000140000,
0x64000000013e0354000000000000000051e00010b40000000000000a6a2ed12e80000000000d4000000000000000005701490340000000000000000025820b1d68000000000000000000049a0e2807800000028800000000000000aa03280000000000000000,
0x28d130c0002d8000000067213e000000000036b000000000000028c8a58224000000013c61600f000000000000000001ac0004f410e84c800000000002c400000021500580000a900011348643b2000000000000023980000000000fa13c48160000000000758000,
0x26f12a4486000000047400000000000000000000000000000000000118c0000000000800000000056800000034a00000000004bd169088058c20a0530f7000000000000004a21b603680000000000000000a2c0001570c8800021024a14d031418e0000b88000000,
0x3a000000000000000000000000000ec00000000000000000000000000000098000000015d000005400000000000000000508000000020247000000000000000000002050000e2c49e0000000be80001ed00000009c60000000a5c4b21ab065885400031d,
0x7491c40002cd000000000039707380000000000000000000000000000081c40d08800fc45c16005a0000000000000000000000000000000000d30790000000111000000066a0bd07c84f4000000000000000000000000000000001ec80000000000000000000000,
0xa70000000000005e00000000008960d2132878c00000000000000000000000000000000000000000000005980000003b600000000000000000000000000092800000000000000009d200025d8fa0000000000000000047a21b0b909dc00000011902b60ba,
0x45c00000000000000000001a000000002c014a864800000000000006ec00000000004d8000000000000000008980000000ef0000000000000000000000000000000003f2000000000000006700000007401e600003d830000014d80000000780000000904000,
0x1ad0000000000000000000049d0d886b448a0000000000000000000000023600000000000004661350d8000000000000000000002060000000000000000000000000000006f634e00000000000000000000000000000000091200000000000000000000db0000000,
0xc64000000000073c19023a000000000000008a010869e351000000000000000000000000000a908e40000e30000000910429046868400003e000000000000023601cc0004050f98cd000000000000006d000000000000000000000f48000000,
0x230067400000000005f845a1a0000000000000000012a05e02640001428000000000091800016d000000078c000000000000000000000000000000000000000000000000085000000002305cc00000008e00000000000000000000,
0xa264e0000000000000000009f400000000000000000001d70b580000000d600000001df00003845ee00000000000001c413c800000000027c0be000000000000000000002018000000000000000000027f00000000000000000b80000000,
0x28b0000bd46b22f400000000000001ed000000000000012d40003cd0c4000000013b000047c0001d900000002ae00000000000000000000bf8000000000116c0003d00000000726187000000066c00000000009ee0000000000000000,
0x116000000015c000098800000000000000003180000000000000000000090e293101800000000000000000000001fd0e9c9be3eb227810c4320000000498704000000000000000000000000000001d88b0c8de000000000007a0000f080007ee000,
0x22c0520c310f070a0d428c00000004f323d8cf85e239000005a80001b2038000067600000000000004900000fa80000000000000000000000000029852d0000a644944d900000008f800a0000000000000000000000000000000a02b43a50000c4415c2a1,
0x117000000000000000000000000000000000000000000000027c80000000000918000a5e1621d58dd096400000000000000000000000a1e3dd000117c6f21c012800000000000490000000000000000000049b02400007a60000000000000000,
0x145481e0000028000000000000000000000000000006644fb0000c200000000f900000004a20000000a1a000000000000000000000000000000fd00200000000000000000000000007c00000000000000004ae25c800000000000000001e80000000658760000,
0x1a84e800000000004223a1000000000000000000000000000000e1c34a2ce0000000000000000000000000000000000004861ce8000000000000000000000000002ec000497000000000000000000000000001d10000000285000000000000012980e0770000,
0x20f89bc0001ce16c80006ba00000000000000d7000000000009a00000000003640000000000033000000041a0000000000000000000000070216700003f821c00007a800066021b0000000000461045800071e0000000b1400000000000000000000000000000237,
0x12281a04041748000000000000000000029c26b82140003290000000000000000000088616c00000000000000000ea81da00000000000000000000000000212000000000000007880000000000000000980495141861023c00000000002120eb2138000810000,
0x22e82507842f2000000000038a00000000002a60000d980000000000a4400000020a0f8444800000000000000000000ef00002bc0e4000000000012f8000000013199800000000000000000002db000000000000000002108f200000007f4002000,
0x7c00000000003d400000009fe34700000000000000eb800000000000000000001830000274000000000000000000000000000000001490000628411029800000034800000000003f3000000000000000000004680be00000006844af12b875839a10a,
0x1010c580000000000000a28000000000000008821d04e46820f700000000ae290224021800000009a000064600000000b00000000000000000206000000000000000480001540470000af800000000000000000000a8000000000017c800006e0000248144000000,
0x2390000a4424226503b82a62840000ff04f60001ad8b2800000000000000001c3000091000034300000003a800000000003b40e4006036c000000000144400042f27300000004e411780000000001dd00005600d600007740000000000000000000,
0x3b800000037a0d1079c00000005101182e200000003a83a2000000000000000021d846400000000000000001d50000b74a542861070000000000212000000400002080000000001cb000000018103480000000000001264000000,
0x3580000000000000000000000008100011783b600029202d80ac0190000adc0000002640000000000000000094033d000000000000000000004820000000000000000000000000042c1a8000000000000011003c80001fe8000000000,
0x6422bd0d78bd81f8000000000000000000000008460001f108043d02e80000040000000000000000000000000004e21c10800000000000000000000045611e00000000000328ea46f81bd0000e980002de073021c00000000000002aa0000000f2030a04c,
0x21b80002880000000a500001d2033000000000000000000000000000a884640000000fbc44a1760b30fd00000000000bf40000001e01060000000000000000033a0000000000000177000000000020c8ff844c0000000000834000104033400010f0000000000000,
0x25b91a80760b8000051c0004a400000000000000000000000000000000000000000000000003af0000000000000000000079217b00000008040001c00d3400030400012a800000000006e0000000000000000046d000000000000000007fca38000,
0x3f8000000000066106c0000001f600000004b1000000000000000000000000000000000000000000000000046727780000000000000c4000000029600000000000000000000000000000000000028000006ae00000000002f400000011f8000000,
0x27090c479e00000000000000000000f8065e000000000000000000000000000b70000f600004f000d934c5d600000000c8000000000000000000000000000000000cc8000000000000000000037f10b06d00000001b181f800000000000000000002528000000306,
0x1fc190000000000000012040000000000000000000000000005200028f82fc5560000000000186000000000026c0000000000000000000107000000000000000000000000000000000000000000000004d94cc00000000000000000001680000000000,
0x248406000000000026100000000000000000000000000000000000000000000004ea1430940ba80000000ae800000009f000057c0000001a580000000000000000000000000074c00000000000000004dc00000006380001a28000000097,
0x1a300000000000ff0000000000000000000000000000000000000000034000000000000035200000000005d80000000000732000000000000006c00005840000000000000000000000000000000014f80000000000000000000000,
0x23580001560000000000000031061000066e00000000000000000000ad00000000001168000000209000000000000000000000001f20000000000000000000000000000003d200009502943a00000000d2419e000000000000008a00000000004a70000314000000,
0x1b6800000000000000000000001fd85280f200000000001b43652220000000000000000000018900000000000000000000000000000000000000022c8aec0004801df800000012226800003ea45710e000000000000000008b000000000000000000001354000000,
0xe38c48000000000000000000000010787ea0e2221121000047500000000000000000644374000000000000000000000e400000020b000000000006c800078e000000000000000013d02b000000000000004f014221081ec0000000000e5400000023b800065c2e1,
0x13f000000000000000008601a41bc08842a8000156000000000000000000001780000000000000000000000000000000000000001dd800000035f00000000000000000000000000000000000000000000000000000fb000000014b00011a000000012705440004eb,
0xd8800000011d80000002a709f849c000000000000000000000000000e400015993f870c0150000000000000000000000028f0000ecc00048f00000003d400000000000000000000f7800000029313144b6000000005c0000000ee00000004b424b127c18e014,
0x17989482e6103000008c00019b053800000000000000001f000000000940001590000d5800000009e01d00000000000000000505000000000016500000009240c615880000000000001260800115000000000000000000000000001a200000000000000000000227,
0x38c000000149c00000028b86f812600022a0f580000000000cc400000000000000000001cd099c00030900006f00000001bb89201b800002e11fc034000000000000000000000000000000000000000000000000000000001d015000025500012f02d630e,
0x78200000009d80000000000000a2449c00004d4000000000140445600021c08c00060000000000000000000000003800018f80004a8000000135000000000012cc2424930f10a1c000000000000000000000000000001d800000000003170000000450000,
0xca0a3619a00000000000002690f5c0003f91808c2813014e00010f40004e50000da40c63700000b6839400000000180000000000000000000000000000000016b800000016e000000000044e0600c6800000000000000000000000000000000,
0x1b980000000000000000654000246904c7dc3db082919420e000000000000000016a008435c145025800000052b27d062c60e0000ba0000000000000000020800016580000000000840010000000000063c0003cc00000005c62c80000000a500902858ffc34e11c,
0x124473e1f100000000002800d800000000000000000240000068800090600000000000fa0000da800091800000000009604351ae00000c80000000dd4a1c25809d11f400000000006fc00000026d0a8003011800000000001ee01103240002ad0000000000000,
0x608edc0001692370b104440000000000736000228000000000021c8c0c0000000000afc90a00000000008f03ed00000000004b8000111800000000005580000000968b540000000a4000000000000000000000000000a3429a000,
0x160800000005900000009b00b500000000000000000000000000000000046600019f800000000006c0000000000000000000000000000008c4000000000000000027e90cc0005251da000000009c000000000000016e000000000001a0000000000,
0x2100000000000000082454a000000000000007a11500000000000000000000000000000000000000000000000000000c140000001f301d400033826d93d4000000000000061800007980000003bd00000000002c2187800000000000000000004221590264000000,
0xd4c9ac19c0fc000000023f047000074600000006dc00044907d0504000000000000000026b0b40a900000000cb89587380000000000000000000000046c000000000000000006f818800000000000000000fd00000000004a32830000000000,
0x10f93303de02e000000000019f00005fc34c00004180000000000000c009c4000000000000000000000000000000000000000000000000098c1cb00000000801c200000000001720000000000000000000094c00000000000000002970e340000000000000942000,
0x31323a0e2019c30d05900001fe1750000e0c7e226600000009e40b919e00b400000000011544d02140d994d816009e05e00000000000370e385be28e21f800000000000380000000000000000000000000000000000000000000000000000000a42263,
0x8a600000000002f821300000000002a31a60000000000107800000023d20b800000000000000009880002610000504277000091c00000000000003f6000000000000000000000000000000c68000000000000000099c4ec1f908300000000000000000000,
0x18200000000000000dc84300c22b6000000000000000001280004bf0000000000000000000000000000006780000001f180000000000000f1400000007d8000000000000000000000000007dc09a00000000000000000000e60000000000081c000000,
0x5c00000a4041000000000000000d8000000000000000000000011c000000000000000000000000000000000000000020c00009b8000000000000000000000000000000004b61c88b300000000000000000235000000000043424f0000000000,
0x11280004d12678dc426200023b000000000000000000000001c48e90000000000000000000000001540000000000000000000000000000000000000004e60000000000000000000000000042504a80000000000c600484dc0000000fd883a0000000000000193,
0xcc04c00000260000000786000000137400025a25d000000000014600000000000000f9c0000000b780000bc00000000000000000000000000240000000000000000000008120000000a24000000000013808a00014e83a037631500000000000000000000000000,
0x39826900000004300000000dbc0000000000000000327000000000029800000000000000000000000000086800080e00014d000000000000000007f000000005f40000002288d840000000000f1000000027e000000000000009c085c2290000ef80003f0,
0x1ea85dc1c02d119300000c00e51e500008021790000000000000000000000040a000000000000000000002c60110000000000000000000000000000000000000001cf000000000000000006ce507000000000000000000004340000000ad45ce00000000000de000,
0x1698aa43c003514f000000000000000000000000000000a04000000000089800017d800001c2ef06500000000000000000000000000000084c4cd02e92ac25600025680007a20000001410000000094800000000000000003d600000000000000000000000996080,
0x1681880300000000a46000000042c00025c00000000003b900000003461950a3011015e00000001c40000001aa13a09ce3ce17e110400000013687c00003b51c203c00000001e580000000000000000000000097000000000000000009580002988cb44963e5,
0xaa8a122ff0b200ac25e00027b0e484e40000000d540000001f4800000000028e8d480be0000000000000000000000000046921580006e4302000114800000000014a4a0631b000000026600019200000000000000000150000208088c122000]

def dataP5 : List Nat := [0x80fdad6c6708000000407ed2bd6be7000000203f695c3ff3800000101fb4ae10f9c00000080fda57087c6000000407ed2b8439cc00000203f695c01f3800000101fb4ad9ce1000000080fda56c7708000000407ed2b633c6000000203f695b19c3800000101fb4ad8ce1a00000080fda56c6708000000407ed2b003e7000000203f691b19c2000000101f90cb4ae1000000080fa5af087ce000000407d2d763384000000203e4e7695c2000000101f2734b5e1000000080f8f7da57ce000000407c7bed2b63000000203e3de96bb1800000101f1ef273b4a00000080f8c65a5708000000407c6307bed2800000203e0c7695c20000001017b4ad8ce1000000080ada06c67080000004042d2b63387c00000201f695c21f3800000100fb4ad8ce1f000000807da56c6708000000403d2d763384000000201e4e7695c2000000100f1efb4ad8c0000008075a56c67080000004032d2b67f840000000003695c3ff380000000011e0b4af9c,
0x8f7939da57f800000047bc9ced2bf800000023de4e696bfc00000011e0b4af9cfe00000008f05a57087ce0000004782d2b633fc00000023c1695b19fde0000011e0b4ad8cf9c0000008f05a56c67ad0000004782d2b6338400000023c1695b19bde0000011e0b4abefd8c0000008f025aec670800000047809ced2b8400000023c03df695f380000011e01efb4ad8c0000008f00f7a5aec600000047807bc9ced28000002319695f39fc000000118cb4ae10ff00000008c65a57087f000000046312d7843f800000023183df695fe000000118c1efb4afe00000008c60f7a5aff00000004630782d2b8400000023183c03df69400000114abefd8cfe0000000873da56c67f00000004296d2be73f800000020e7695c21fc0000001063b4af5afe0000000831da5739ff0000000418ed2b843fc00000020c7695c21fc0000001063b4ae00fe0000000831da56007f0000000418d2d7843f800000020c63df695fc000000103fb4ad8ce10,
0xa5ae007ce7f00000005293633843f80000002909b7bc21fc0000001410d8ceb5fe0000000a085a57ce7f000000050412d7e73f800000027ff695f39fc00000013e0b4ad8ce10000000939dad7087f000000049ced2bc63f800000024e7695c21fe0000001273b4ae10fe8000000939da57087f000000049ced2b843f000000024e7695c21c3e000001273b48e10fe0000000939da07087f500000049cd2d7843fc00000024e696bc21fc0000001260b4ae10ff30000009215bdf087f000000047fed2be73f800000023df695f39fe00000011efb4af9cfe00000008f7da57c67f000000047bed2b9cff800000023df695b19fe00000011efb4ad8cfe80000008f7da56c67f000000047bed2b633f000000023df695b19c3e0000011efb4ad8cde00000008f7da55f06c600000047bed23633f800000023df681b19fd40000011ef98cb4afe00000008f7ca56c67f000000047bd2d7e73f800000023de96bb19fe00000011ef4b5d8cfe0,
0xda46c67087f40000006d23633843f80000003691b01b19c20000001b40e10f9cfea000000da06c678c7f00000006d03633843fe8000003681b19c21fd4000001b40d8ce10fe8000000da06c67087e50000006d03623633840000003611eb5f39fc0000001a73b4ae10fe0000000d0fda56c670800000067bed2b633f80000003319695c21fc000000194ad8ce10fe0000000c8fda56c67080000006432d2b843f80000003211b19c21f800000016e0b4ad8ce10000000b085a56c67f00000005782d2b633840000002b19695c21fc00000014bfd8ce10fea000000a5bec67087f000000052d7d6be73f8000000296bc21f39fe00000014b5e10f9cfe0000000a5af087c67f000000052d78439cff8000000296bc01f39fc00000014b5dace10fe0000000a5aece7087f000000052d7633c63f8000000296bb19c21fe00000014b5d8ce10fe8000000a5aec67087f000000052d7633843f0000000296bb19c21c3e0000014b5d84e10fe0,
0xda57087ce7f40000006d2b843e73f80000003695c21f39f80000001b4ae10f8cff0000000da57087c67f00000006d2b8439cffc0000003695c21ce7fc0000001b4ae10e1ff9c000000da57007ce7f00000006d2b6b3843f80000003695b39c21fc0000001b4ad8ee10fe0000000da56c678c7fc0000006d2b633c63fc0000003695b19e31fd0000001b4ad8cf18fe0000000da56c67887f00000006d2b63387ffc0000003695b19c3ff38000001b4ad8ce1ff5a000000da56c670e7f00000006d2b63386bf80000003695b19c21ff0000001b4ad8ce10ff1000000da56c67087f80000006d2b633843fa0000003695b19c21fc0000001b4ad8ce10fd0000000da56c67087e00000006d2b63384387c000003695b19bc1c20000001b4ad84e10fe0000000da56847ce7f00000006d2b07f633840000003695801f39fc0000001b4abeff9cfe0000000da55f06c67080000006d23843e73f80000003691b19c21fe0000001b48d8ce10fea,
0x8055a55afec6708000402ad03633843f8000201497fb19c21fc000100a4b5d8ce10fe0000805139da57087f000040287bed2b633f8000201403f6bfb19c2000100a01fb4ae10f9c00080500fda56c7708000402807ed2b63386800201403f695b19c2000100a01fb40d8ce1000080500fa5aec6708000402807c9ced2b84000201403e3df695b1800100a00fb4ad8ce100008050065a56c67080004022d2b633843f8000201003f695b19c20001005b4ad8ce10ff0000802da56c67087f00004012d2b633843f80002007695c21f39fc0001003b4ad8ce10ff0000801da56c67087f0000400ad2b633843f800000036b7b19c21fc0000001b5ad8ce10fe0000000da57ad7ce7f80000006d2bd6be73f80000003695eb5f19fc0000001b4af50f9cfe0000000da57a57ce7f00000006d2bd03e73f80000003695e31fc1fd8000001b4af18fcefe0000000da578c7ce7f00000006d2b9cfe73f80000003695c3ff39fc0000001b4ae10f9cff0,
0x8078f7da56c6708000403c07ed2b63384000201e03e3df695b1800100eb4ad8ce10fe00008075a56c67087e7000403807ed2b633840002019695c21f39fc000100cb4ad9fe10fe00008065a56c670e7f00004032d2b633843fc0002019695b19c21fd800100cb4ad8ce10fe00008065a56c670870f8004032d2b63367f840002019695b01c21fc000100cb40b4ad8ce100008064845a57087f000040312d7633843f800020184ff695c21fc000100c273b4ae10fe00008060f7da56c67f0000403007ed2b843e7000201803f695b3fc2000100c01fb4ad8ce1c00080600fda56c6708000403007ed2b60384000201803f211695c2000100c01f4b5d8ce1000080600f939da5708000403007c7bed2b63000201801f695b19c2000100ab5fd8ce10fe00008055a57087ce7f0000402ad2b63b843f80002015695b19c35fc000100ab4ad8ce10ff00008055a56c67087f5000402ad2b633843f80002015695b19c21c3e00100ab4ad80d8ce10,
0x80800fda57087ce000404007ed2b67384000202003f695b19c3e00101001fb4ad8ce1000080800fda56c6700000404007d2d763384000202003e4e7695c2000101001f1efb4ad8c000807da57087ce7f8000403ed2b843e73f8000201f695b19c3ffe000100fb4ad8ce1ffe0000807da56c67087fe000403ed2b633843fe800201f695b19c21fe000100fb4ad8ce10fef000807da56c67087f6000403ed2b633843fa800201f695b19c21fc000100fb4ad8ce10fce000807da56c67087ce000403ed2b633843d6800201f695b19c21c3e00100fb4ad8ce00fe0000807da56c6700708000403ed2b63363f84000201f695b01b19c2000100fb4ac00d8ce10000807da55a7ec6708000403ed02d2b63384000201f401695b19c2000100f908b4ad8ce10000807a5aec67087f8000403d2d7633843f8000201e96b695b19c2000100f273b4ae10ff0000807939da57087f0000403c9ced2b63384000201e3df695b19fe000100f1efb4ad8cfe0,
0x80ada56c67087f60004056d2b633843f8000202b681b19c21fd4001015b40d8ce10fe000080ada05a56c670800040552d7633843f8000202a4e7695c21fc00010151efb4ad8cfe000080a80fda56c6708000405407d2d76338400020276b7b19c21fc0001013b4ae10f9cfe0000809da56cff087f0000404ed2b633843fcc002027695b19c21fe0001013b4ad8ce10fea000809da56c67087f0000404ed2b603843f80002027695b01b19c20001013b48d8ce10fe0000809c845a57087f0000404d2d7633843f800020264e7695c21fc00010131efb4ad8cfe000080980fda56c6708000404c07c9ced2b840002023695b19c21fc0001010b5ad8ce10fe00008085a57087ce7f00004042d2b673843f80002021695b19c3ffc0001010b4ad8ce10ff00008085a56c67087f00004042d2b63384387c002021695b19c01fc00010104b5d8ce10fe0000808139da57087f000040407fed2b633f800020203df695b19fc000101001fb5ad8ce10,
0x80f8f7da56006c6000407c7bed2afbf63000203e3df6956bfb1800101f1efb40b4ad8c00080f8f7d005a56c6000407c7be422d2b63000203e3de96bb19fc000101f1ef4b5d8ce1000080f8f7a5ada56c6000407c7bc9ced2bf8000203e3de4e7695c2000101f1ef273b4ad8c00080f8f78ffda56c6000407c782d2b63384000203e3c03df695b1800101f18cb4ae10fe000080f8c65a56c6708000407c6307bed2bf8000203e3183df695c2000101f18c1efb4ad8c00080f8a55a56c6708000407c5287bed2b63000203e14b695b19c2000101f063b4ae10fe000080f831da57087ce000407c18ed2b63384000203e063695b19c2000101cb4ae10f9cfe000080e5a56c67087f0000407007ed2b843e7000203803f695b19c2000101ab4ad8ce10fe000080d00fda56c6708000405ed2b633843fa000202f695b19c21fc0001017908b4ad8ce1000080adafec67087f00004056d2b843e73f8000202b695b19c21fea001015b4ad8ce10ff0,
0x80f939da57087ad000407c9ced2b8439cc00203e4e7695c21c3e00101f273b4ae00e1000080f939da56cff08000407c9ced2b63384000203e4e7695b01c2000101f273b4ac00e1000080f939da55bdf08000407c9ced2ad7f84000203e4e7681695c2000101f273a00b4ae1000080f939c845a5708000407c9cd2d7843f8000203e4e696bb19c2000101f2734b5b4ae1000080f93993fda5708000407c982d2b63384000203e4c04e7695c2000101f242b4ad8ce1000080f921139da5708000407c842d2b63384000203e4204e7695c2000101f1ffb4ad8ce1000080f8f7da57ce7f0000407c7bed2b843e7000203e3df695b19fe000101f1efb4ad8cfef00080f8f7da56c67f6000407c7bed2b633fa800203e3df695b19fc000101f1efb4ad8cfce00080f8f7da56c67ce000407c7bed2b633d6800203e3df695b19c3e00101f1efb4ad8ce1000080f8f7da56c6700000407c7bed2b6337bc00203e3df695b19b3e00101f1efb4ad80d8c,
0x80faffda56c6708000407d2fed2b63384000203e96bc21f39fc000101f4b5d8ce10ff500080fa5aec67087f8000407d2d7633843fb000203e96bb19c21fd400101f4b5d8ce10fe000080fa5aec67087e7000407d2d7633843e7000203e96bb19c21eb400101f4b5d8ce10eb500080fa5aec670870f800407d2d763380384000203e96bb19b7bc2000101f4b5d8cd9fe1000080fa5aec06c6708000407d2d700363384000203e96b6bfb19c2000101f4b5b4ae10f9c00080fa5ada56c6708000407d2d6d0363384000203e96b401b19c2000101f4b5908d8ce1000080fa5aa5fec6708000407d282d2b63384000203e94096bb19c2000101f484b4ad8ce1000080fa4225aec6708000407d042d2b63384000203e82096bb19c2000101f3ffb4ad8ce1000080f93fda56c6708000407c9ced2b843fcc00203e4e7695c21fe000101f273b4ae10fec00080f939da57087f5000407c9ced2b843f8000203e4e7695c21f9c00101f273b4ae10f9c,
0x80fda55f7ec6708000407ed2adef63384000203f6956bfc21f3800101fb4ab5fd8ce1000080fda55ad6c6708000407ed2ad3b63384000203f691b19c21fd800101fb48d8ce10fe000080fda45a56c6708000407ed03633843fa800203f681b19c21eb400101fb40b4ae10f9c00080fda05a56c6708000407ec22d2b843e7000203f611695b19c2000101fa1fb4ad8ce1000080fd085a56c6708000407e82ad2b63384000203f401b19c21eb400101fa00b4ae10f9c00080fd005a57087c6000407e802d2b633d6800203f401695b19c2000101f91fb4ad8ce1000080fc865a57087f0000407e432d2b63384000203f2196956bfc2000101f90ab4ad8ce1000080fc846c67087e7000407e423633843d6800203f2116bfb19c2000101f908b4ae10fec00080fc845a57087e7000407e422d2b843e7000203f211695b19e3000101f908b4ad8ce1000080fc845a06c6708000407e402d2b63384000203f001695b19c2000101f6f7b4ad8ce10,
0x80fda56c67087e5000407ed2b633843f0000203f695b19c21f3e00101fb4ad8ce10f9c00080fda56c67087c8000407ed2b633843e3000203f695b19c21f0000101fb4ad8ce10f5f00080fda56c67087ad000407ed2b633843d4000203f695b19c21e9400101fb4ad8ce10f4000080fda56c670878c000407ed2b633843ad400203f695b19c21ce600101fb4ad8ce10e1f00080fda56c670870e000407ed2b63384386800203f695b19c01fe000101fb4ad8ce00f9c00080fda56c67007ad000407ed2b63380384000203f695b19bdfc2000101fb4ad8cdbde1000080fda56c66cff08000407ed2b63367384000203f695b19b1dc2000101fb4ad88d8ce1000080fda56c07087f6000407ed2b603843f3800203f695b01c21f3800101fb4ad80d8ce1000080fda56846c6708000407ed2b07f63384000203f695821b19c2000101fb4ac0cd8ce1000080fda56007ce7f0000407ed2b003843e7000203f695801b19f3800101fb4ac00d8ce10,
0x80fda57087ce7f5000407ed2b843e73f8000203f695c21f39fbc00101fb4ae10f9cfce00080fda57087ce7cf800407ed2b843e33f8000203f695c21f01f3800101fb4ae10f5af9c00080fda5708739ff0000407ed2b84387fe7000203f695c01f39fc000101fb4ae00e10f9c00080fda57007087c6000407ed2b67f843fb000203f695b3fc21f9c00101fb4ad9fe10f9c00080fda56ce7087f0000407ed2b63b843f8000203f695b19eb5f3800101fb4ad8cf18fe000080fda56c670fff8000407ed2b63387fe7000203f695b19c3feb400101fb4ad8ce1cfe000080fda56c670d7f0000407ed2b633843ff000203f695b19c21ff400101fb4ad8ce10ff500080fda56c67087f9800407ed2b633843fc000203f695b19c21fde00101fb4ad8ce10fee00080fda56c67087f6000407ed2b633843fa800203f695b19c21fd000101fb4ad8ce10fe000080fda56c67087ef800407ed2b633843f7800203f695b19c21f9c00101fb4ad8ce10fcc,
0x8318f7da57ce7f0000418c7bed2b843f800020c63df695b19fc00010631ef273b4afe00008305a57087ce7f00004182d2b633843f800020c00c7695c21fc0001042b4ae10f9cfe00008215a56c67087f0000410818ed2b843f8000207f695b19c21fc000103fb4ad8ce10fce00081fda56c67087e000040d6d2b633843f80002067695b19c21fc0001031b7bd8ce10fe0000818da57087ce7f000040c6d2b6f7843f80002063695b19c21fe2001031b4ad8ce10ff0000818da56c67087f000040c6d2b633843f00002063695b01c21fc0001031908d8ce10fe0000818c845a57087f000040c52d7633843f800020624e7695c21fc00010312734b5e10fe00008188f7da56c67f00004086d2b843e73f80002043695b19c21fc0001020b4ad8ce10fe000080fdafec67087f5000407ed7f633843d6800203f6b5b19c21fc000101fb4af5af9cfe000080fda570ffce7f0000407ed2b843e73ff000203f695c21f39fe000101fb4ae10f9cfec,
0x839da57087c67f000041ced2b803843f800020e7695b19c21fc0001073a00b4ae10fe0000837da56c67087f0000418ed2bd6be73f800020c7695ce7f39fc0001063b4ae10fe0ffc000831da57087f07f8000418ed2b843f83fb00020c7695c21fc1fd4001063b4ae10fe0fe3000831da57087ef7f0000418ed2b843f3bf800020c7695c21f39fe0001063b4ae10f9cfe0000831da57087c07f0000418ed2b843d6bf800020c7695c21ce7fc0001063b4ae00f9cfe0000831da57007087f0000418ed2b7bf843f800020c7695b19eb5fc0001063b4ad8ce73fe0000831da56c67087f8000418ed2b633843f800020c7695b19c01fc0001063b4ad80e10fe0000831da56007ce7f0000418ed2b003843f800020c7695801b19fc0001063b4ab6be10fe0000831da05a57087f0000418ec22d2b843f800020c7401695c21fc0001063908b4ae10fe0000831a5af087ce7f0000418d2d7633843f800020c696b695c21fc0001063273b4ae10fe0,
0x8a50f7a5aec67f000045287bc9ced2bf800022943c1695b19c2000114a1e01efb4ad8c0008a50c65a57087f000045286307bed2bf80002281695b19c21fc00011401efb4ad8cfe00008a00f05a56c670800045007807bed2b630002211695b19c21fc00011081efb4ad8cfe00008840c65a57087f000044206307bed2bf800021cf695b19e31fc00010e7b4ad8ce10fe0000873c845a56c67f000042fed2b633843f8000216b695b19c21fc00010afb4ad8ce10fe0000852df7ec67087f00004296d2bd6be73f8000214b695c21f39fc00010a5b4ad8cf9cfe0000852da56c675aff00004296d2b633843fc000214b695b19c21fc00010a5b4ad8ce00fe0000852da06c67087f00004296803633843f8000214b401695b19fc00010a5908d8ce10fe0000852a5aec67087f000042949ced2b843f8000214a3df695b19fc00010a51ef4b5d8cfe00008505a56c67087f00004212d2b633843f800020ff695c21f39fc000107fb4ad8ce10fe0,
0x8c60f7da56007f000046307bed2afbff800023183df69579dfc000118c1efb40b4afe00008c60f7d005a57f000046307be422d2bf800023183de96bc21fc000118c1ef4b5d8cfe00008c60f7a5ada57f000046307bc9ced2bf800023183c1695c21fc000118c1e0b4ad8ce100008c60f00f7da57f000046307807bed2b8400023183c03df695b18001180b4ad8ce10fe00008c00f7da56c67f00004600782d2b6338400023003c03df695b1800118018cb4ae10fe00008c00c60f7da57f0000452afbf633843f80002295695c21f39fc000114ab4ad8cf5afe00008a55a56c67087f8000452ad2b633843f800022956957dfb19fc000114ab40d8ce10fe00008a55006c67087f0000452a423633843f80002294bffb19c21fc000114a4b5d8ce10fe00008a5139da57087f000045287befbf633f800022943df695f39fc000114a1efb4ad8cff00008a50f7da56c67f000045287bed03633f800022943df401b19fc000114a1ef908d8cfe0,
0x8c65a57087f07f78004632d2b843f83fb0002319695c21fc1fd400118cb4ae10fcefe00008c65a57087ce7f00004632d2b843d6bf80002319695c21ce7fc000118cb4ae00e10fe00008c65a56f7f087f00004632d2b633e73f80002319695b19c21fe000118cb4ad8ce10fe00008c65a56c66f7ff00004632d2b603843f80002319695801c21fc000118cb4abefe10fe00008c65a55e77087f00004632d02d2b843f80002319401695c21fc000118c908b4ae10fe00008c625aec67087f000046312d6d2b843f800023187ff695c21fc000118c273b4ae10fe00008c60ffda57087f000046307bed2bf83fc00023183df695fc1fde00118c1efb4afe0fec0008c60f7da57f07f500046307bed2bf3bf800023183df695f39fc000118c1efb4af5afe00008c60f7da5739ff000046307bed2b843fc00023183df695c21fc000118c1efb4ae00fe00008c60f7da56f7ff000046307bed2b633fc00023183df695b19fc000118c1efb4ad80fe0,
0x8f05a55f56c67080004782d02d2b6338400023c1401695b19c200011e0908b4ad8ce100008f025aec67087f000047812d6d2b6338400023c04e7695c21fc00011e0273b4ad8ce100008f00ffda56c670800047807bed2be73f800023c03df695c21f380011e01efb4ad8cff00008f00f7da56c67f780047807bed2b633fb00023c03df695b19fd40011e01efb4ad8cfe00008f00f7da56c67e700047807bed2b633e700023c03df695b19eb40011e01efb4ad8ce1f0008f00f7da56c670800047807bed2b6338000023c03df695b19bde0011e01efb4ad8cdec0008f00f7da56c06c600047807bed2b0036300023c03df6957dfb180011e01efb4abead8c0008f00f7da05a56c600047807be802d2b6300023c03df211695b180011e01ef4b5d8cfe00008f00f7a5aec670800047807bd2d6d2b6300023c03de4e7695fc00011e01ef273b4ae100008f00f7939da56c6000473ad2b633843f8000239c3df695b19fc000118cb4ae10fe0ff0,
0x8f7939da05a57f000047bc9ce802d2bf800023de4e7211695fc00011ef2734b5e10fe00008f7939a5aec67f000047bc9cd2d6d2bf800023de4e67ff695fc00011ef260b4ad8cfe00008f7930139da57f000047bc90ad2b633f800023de4844e7695fc00011ef210b4ad8cfe00008f7908139da57f000047bc7fed2b633f800023d9695b19c21fc00011ec1efb4ad8cfe00008f55a56c67087f000047a87bed2b633f800023c1695c21f39fc00011e0b4ad8cfe0ff00008f05a56c67f07f78004782d2b633e73f800023c1695b19eb5fc00011e0b4ad8ce10ff00008f05a56c67087f78004782d2b633843fb00023c1695b19c21fd40011e0b4ad8ce10fe00008f05a56c67087e70004782d2b633843e700023c1695b19c21eb40011e0b4ad8ce10e1f0008f05a56c67007080004782d2b6337bff800023c1695b19bdfc200011e0b4ad8cdece100008f05a56c06c67080004782d2b0036338400023c16957dfb19fc00011e0b4abefd8ce10,
0x8f7a5aec67007f000047bd2d76337bff800023de96bb19b7bfc00011ef4b5d80d8cfe00008f7a5ae006c67f000047bd2d6fbf633f800023de96b695f39fc00011ef4b5b4ad8cff00008f7a5ada56c67f000047bd2d6d03633f800023de96b401b19fc00011ef4b5908d8cfe00008f7a5aaffec67f000047bd282d2b633f800023de94096bb19fc00011ef484b4ad8cfe00008f7a4225aec67f000047bd042d2b633f800023de82096bb19fc00011ef3ffb4ad8cfe00008f793fda56c67f000047bc9ced2bf83fcc0023de4e7695fc1fe00011ef273b4afe0fef0008f7939da57f07f600047bc9ced2bf83fa80023de4e7695f9dfc00011ef273b4af9cfe00008f7939da57ad7f000047bc9ced2b9cff800023de4e7695c21fe00011ef273b4ae10fe00008f7939da57007f000047bc9ced2b7bff800023de4e7695b19fe00011ef273b4ad8cfe00008f7939da56c07f000047bc9ced2b003f800023de4e76957dffc00011ef273b4ab7bfe0,
0x8f7d845a57ce7f000047bec22d2b633f800023df401b19eb5fc00011efa00b4af9cfe00008f7d005a57c67f000047be802d2b633fc00023df401695b19fc00011ef9efb4ad8cfe00008f7cc65a57087f000047be632d2b633f800023df3196957dffc00011ef94ad8ce10fe00008f7ca56c66f7ff000047be52ad2b633f800023df211b19f9dfc00011ef908d8cf5afe00008f7c845a57f07f600047be422d2bf3bf800023df211695f39fc00011ef908b4ad8cff00008f7c845a56c67f400047be422d2b633f800023df211681b19fc00011ef900b4ad8cfe00008f7c005a56c67f000047bdbded2b633f800023debff695b19fc00011ef4bfb4ad8cfe00008f7a5af087ce7f000047bd2d7633f83fd40023de96bb19fc1fe00011ef4b5d8cfe0fef0008f7a5aec67f07f600047bd2d7633f83fa80023de96bb19f9dfc00011ef4b5d8cf9cfe00008f7a5aec67ad7f000047bd2d7633ad7f800023de96bb19c21fe00011ef4b5d8ce10fe0,
0x8f7da56c66f7ff000047bed2b6337b3f800023df695b19bc1fc00011efb4ad8cde0e100008f7da56c66f06f780047bed2b63373bf800023df695b19b7bfc00011efb4ad8cd9ffe00008f7da56c46c67f000047bed2b603f83fb00023df695b01f9dfc00011efb4ad80f9cfe00008f7da56c06c67f800047bed2b603633fb00023df695b01b19fc00011efb4ad08d8cfe00008f7da56007ce7f000047bed2b003633fc00023df695801b19fc00011efb4abeff9cfe00008f7da55f7ec67f800047bed2afbf633f800023df6957d5b19fc00011efb4abe0d8cfe00008f7da55f06c670800047bed2af82fbf6300023df69579db19fc00011efb4ab7bd8cfe00008f7da55afec67f000047bed23633f83fb00023df691b19c21fc00011efb48b4ad8cfe00008f7da06c67f07f500047bed03633d6bf800023df681b19c21fd40011efb40b4af9cfe00008f7da05a56c67f800047bed02d2b633fa80023df681695b19fc00011efb40b4ad80d8c,
0x8f7da56c67f57f600047bed2b633f83ff00023df695b19fc1ff40011efb4ad8cfe0ff50008f7da56c67f07f980047bed2b633f83fc00023df695b19fc1fde0011efb4ad8cfe0fee0008f7da56c67f07f600047bed2b633f83fa80023df695b19fc1fd00011efb4ad8cfdefe00008f7da56c67e77f800047bed2b633f3bf800023df695b19f99fc00011efb4ad8cfcafe00008f7da56c67e07f000047bed2b633f03f380023df695b19f39fe00011efb4ad8cf9cfe00008f7da56c67c87f000047bed2b633e33f800023df695b19f01fc00011efb4ad8cf5aff00008f7da56c67ad7f000047bed2b633d43f800023df695b19e95fc00011efb4ad8cf40fe00008f7da56c678c7f000047bed2b633ad7f800023df695b19ce7fc00011efb4ad8ce1ffe00008f7da56c67087f800047bed2b633843fa00023df695b19c21fc00011efb4ad8ce10fc00008f7da56c670870f80047bed2b633803fc00023df695b19c01fc00011efb4ad8cdefff0,
0x908139da5739ff000048409ced2b843fc00024204e7695c21fc0001210273b4ae00fe0000908139da56007f000048409cd2d7843f80002401695b19c21fc0001200273b4ae10fe00008ffda57087ce7f000047fed2b843e33f800023ff695c01f39fc00011ffb4ad8cfe0ff00008ffda56c67ce7f000047fed2b633d6bf800023ff695b19c21fe00011ffb4ad8ce10fe00008ffa5aec67087f000047fc9ced2b843f800023df7dfb19eb5fc00011efb4af9cfe0ffc0008f7da57ce7f07f800047bed2be73f83fbc0023df695f39fc1fd80011efb4af9cfe0fea0008f7da57ce7ef7f000047bed2be73f3bf800023df695f01f39fc00011efb4af5af9cfe00008f7da57087ce7f800047bed2b843e73f800023df695c21f19fc00011efb4ae10e73fe00008f7da57007ce7f000047bed2b803e33f800023df695bdff39fc00011efb4ad8cff0ffc0008f7da56c67f87fd00047bed2b633fbffc00023df695b19fd9fe00011efb4ad8cfeaff0,
0x930139da57087f800049809ced2b843fa80024c04e7695c21fc0001260273b4ad80e10000930139a5af087f0000494ad2b633843f800024a44e7695c21fc000124ab4ad8ce10fe00009215bdec67087f0000490ad2b843f83fcc002485695c21fc1fd8001242b4ae10fcefe00009215a57087ce7f0000490ad2b8439cff80002485695b19c21fe0001242b4ad8ce10fe00009215a55bdf087f0000490a423633843f80002484defb19c21fc00012424b5d8ce10fe0000921139dbdf087f000049089ced2b843fc00024844e7695c21fc0001242273908e10fe0000921139a5af087f00004902d2b633843f800024804e7695c21fc0001210b5ad8ce10fe00009085a57087ce7f00004842d2b8439cff80002421695b19eb5fc0001210b4ad8ce73fe00009085a56c67087f80004842d2b633843f80002421695b19c01fc0001210b4ac00d8cfe000090825aec67087f00004840ffed2b633f800024204e76b5c21fc0001210273b4af5afe0,
0x939a5aedef087f000049cd2d7633843fc00024e696bb19c21fc00012734b5d80e10fe0000939a5ae007087f000049cd2d6def843f800024e696b695c21fe00012734b5b4ae10fe0000939a5ada07087f000049cd2d6803843f800024e696b211c21fc00012734b56f7e10fe0000939a505a57087f000049cd2812d7843f800024e6909695c21fc00012734844b5e10fe0000939a085a57087f000049cd0412d7843f800024e67ff695c21fc000127327fb4ae10fe00009385a56c67087f800049c2d2b633843f800024e04e7695c21fe0001270273b4ae10fe00009315a56c67087f000049889ced2b843f800024c1695c21fc1fe6001260b4ae10fe0fec0009305a57087e77f00004982d2b843e73f800024c1695c21ce7fc0001260b4ad8ce10ff30009305a56c67087f80004982d2b633843fa80024c1695b19c21fc0001260b4ad80d8ce100009305a55bdf087f000049812d7633843f800024c04ff695b19c20001260273b4ae10ff3,
0x939da07087f07f500049ced03843d6bf800024e7681b19c21fd4001273b40b7be10fe0000939da05a57087f980049ced02d2b843fc00024e7681695c21fd4001273b40b4ae10fe0000939da05a56c070800049cec22d2b843f800024e74e7695c21fc0001273a42b4ae10fe0000939d085a57087f000049ce803843d6bf800024e7401695eb5fc0001273a00b4ae10ff0000939d005a57087f000049ce423843f3bf800024e7211c21eb5fc0001273908b4af18fe0000939c845a57087f800049ce422d2b843fa00024e7211695c21fc0001273908b40e10fe0000939c805a57087f000049ce002d2b843f800024e6def695c21fc00012735ffb4ae10fe0000939a5fda57087f000049cd2d7843f83fd40024e696bc21fc1fe60012734b5e10fe0ff0000939a5af087f07f600049cd2d7843f83fa80024e696bc21f9dfc00012734b5e10f9cfe0000939a5af087ad7f000049cd2d7843ad7f800024e696bc21ce7fc00012734b5e00e10fe0,
0x939da5708739ff800049ced2b8439cff800024e7695c21ce1fc0001273b4ae10e60fe0000939da57087297f000049ced2b84387ff800024e7695c01fc1fe0001273b4ae00f9cfe0000939da57007ad7f000049ced2b803843fc00024e7695c01c21fc0001273b4adefe10fe0000939da56def087f000049ced2b67f843f800024e7695b19e31fc0001273b4ad8ce10ff0000939da56c67087f400049ced2b633843f800024e7695b19c21f80001273b4ad8ce10e1f000939da56c47087f000049ced2b603843fc00024e7695b01c21fd8001273b4ad80e10fe0000939da56847087f000049ced2b003e73f800024e7695801c21fe0001273b4ac00e10fe0000939da55f7f087f000049ced2adef843fc00024e76956f7c21fc0001273b4ab73e10fe0000939da55b57087f000049ced2ad83843f800024e76956bfc21fc0001273b4ab5ae10fe0000939da47087f07f600049ced23633843f800024e7691695c21fc0001273b42b4ae10fe0,
0x939da5739fce7f000049ced2b843fc3ff00024e7695c21fe1ff4001273b4ae10ff0ff3000939da57087f67f980049ced2b843fb3fc00024e7695c21fd5fe0001273b4ae10feafec000939da57087f07fe00049ced2b843f83fec0024e7695c21fc1ff4001273b4ae10fe0ff5000939da57087f07f980049ced2b843f83fc00024e7695c21fc1fde001273b4ae10fe0fee000939da57087f07f600049ced2b843f83fa80024e7695c21fc1fd0001273b4ae10fe0fe2000939da57087ef7f000049ced2b843f3bfc00024e7695c21f9dfc0001273b4ae10fccfe0000939da57087e57f000049ced2b843f03f800024e7695c21f81f9c001273b4ae10f9cff0000939da57087ce7f000049ced2b843e43f800024e7695c21f19fc0001273b4ae10f80fe0000939da57087bdff000049ced2b843d6bfc00024e7695c21eb5fc0001273b4ae10f50fe0000939da57087a57f000049ced2b843d03f800024e7695c21e31fc0001273b4ae10eb5fe0,
0xa085a56c67087f80005042d2b633843f80002821695b19c01fc0001410a00b4ad8cfe0000a082ffda56c67f000050412d7843e73f8000282096bb39c21fc00014104b5d8cf9cfe0000a0825aec675aff000050412d7633843fc000282096bb19c21fc00014104b5d8ce00fe0000a0825ada57ce7f000050412d6803633f80002801695b19c21fc00014004b5d8ce10fe00009ffda57087ce7f00004ffed2b633e73f800027ff695b19c21fe00013ffb4ad8ce10fe00009ffda56007ce7f00004ffd2d7633843f800027c1695b19c21fc00013e0b4ac00d8ce100009f01ffda56c67080004d2ad2b633843f800025ef695b19c21fc000127fb4ae10fe0fec00093fda57087e77f000049fed2b843e73f800024ff695b19c21fe000127fb4ad8ce10fec00093fda56c67087f000049fed02d2b6338400024fe96bb19c21fc0001277b4ad8ce10fe0000939dbdf087e77f000049cedef843d6bf800024e76b5b19c21fc0001273b4af5af9cfe0,
0xa5025fda56c670800052812d7843e73f8000294096bb59c21fc00014a04b5d8ce10ff5000a5025aec67087f800052812d7633843fb000294096bb19c21fc00014a04b5b40d8ce10000a4a5a57087ce7f00005252d2b633843f8000292896bc21f39fc00014944b5d8ce10fe0000a465a56c67087f00005213633843f3bf80002909b19c21eb5fc0001484d8ce10eb5fe0000a426c66def087f00005212d2b843e73f80002909695b7bc21fc0001484b4ad8ce10ff0000a425a56c67087f00005212d2b603843f80002909681b19c21fc0001484908b4ae10fe0000a4237bda57087f000052112d7843e73f8000290896bb7bc21fc00014844b5d8ce10ff0000a4225aec67087f000052112d7603843f8000290896b211c21fc00014844a0d8ce10fe0000a405a56c67087f000052012d7633843f80002821b19c21eb5fc0001410d8ce10eb5fe0000a085a57087ce7f00005042d2b673843f80002821695b19f39fc0001410b4ad8ceb5fe0,
0xa5ada06c67087f000052d6d0360363384000296b611c21f39fc00014b5b08d8ce10fe0000a5ad007087ce7f000052d6803843e33f8000296b401b19eb5fc00014b5a00d8ce10ff0000a5ad006c67087f000052d6423843f83fb000296b211c21f9dfc00014b5908e10f9cfe0000a5ac846c678c7f000052d6423633843fc000296b211b19c21fd00014b5908d8ce10fe0000a5ac806c67087f000052d6003633843f8000296adefb19c21fc00014b55ffd8ce10fe0000a5aa5fec67087f000052c2d2b633843fc0002961695b19c21fc00014b04b5d8ce10ff0000a5825aec67087f00005293633843f83fb0002949695b19c21fc00014a44b5d8ce10fe0000a506c67087f07fa8005283633843f83fa8002941b19c21eb5fc00014a0d8ce10eb5fe0000a505a57087ce7f00005282d2b6b3843f80002941695b19c21fea0014a0b4ad8ce10ff0000a505a56c67087f60005282d2b633843f80002941681695b19c200014a0908d8ce10fe0,
0xa5aec27087f07fa80052d7613633843f8000296bb01c21fc1fd80014b5d80e10fcefe0000a5aec07087ce7f000052d7603633843fd400296bb01b19c21fe00014b5d80d8ce10fec000a5aec06c67087f000052d7423633843f8000296b96bb19c21fc00014b5c84d8ce10fe0000a5ae086c67087f000052d7003843e73f8000296b801b19f39fc00014b5c00d8ce10ff0000a5ae006c67087f000052d6fbf633843f8000296b6f7b19c21fc00014b5b5fd8ce10fe0000a5ada57ad7ce7f000052d6d2b843e73fc000296b695c21f39fc00014b5b4ae10f8cfe0000a5ada5708739ff000052d6d2b803e73f8000296b695b59c21fc00014b5b4ad9ce10fe0000a5ada56c678c7f000052d6d2b633843fc000296b695b19c21fd00014b5b4ad8ce10fe0000a5ada56c67087e000052d6d2b63384387c00296b695b09c21fc00014b5b4ac00f9cfe0000a5ada46c67087f000052d6d03843e73f8000296b681b19c21fe00014b5b40d8ce10fea,
0xa5aec67087ef7f000052d7633843f3bfc000296bb19c21f9dfc00014b5d8ce10fccfe0000a5aec67087e57f000052d7633843f03f8000296bb19c21f81f9c0014b5d8ce10fbdfe0000a5aec67087ce7f800052d7633843e73f8000296bb19c21f21fc00014b5d8ce10f8cfe0000a5aec67087c07f000052d7633843d6bfc000296bb19c21eb5fc00014b5d8ce10f50fe0000a5aec67087a57f000052d7633843d03f8000296bb19c21e31fc00014b5d8ce10eb5ff0000a5aec670875aff000052d7633843ac3f8000296bb19c21d41fc00014b5d8ce10e94fe0000a5aec6708739ff000052d763384387ff8000296bb19c01fc1fe00014b5d8ce00f9cfe0000a5aec67007ad7f000052d7633803843fc000296bb19c01c21fc00014b5d8cdefe10fe0000a5aec66def087f800052d76336f7843f8000296bb19b6bc21fc00014b5d8cdace10fe0000a5aec66d07087f000052d763367f843f8000296bb19b39c21fc00014b5d88d8ce10fe0,
0xa5bec67087f07f600052ded2b633843f8000296f691b19c21fc00014b5e10f9cfe0ffc000a5af087ce7f07fa80052d7843e73f83fc000296bc21f39fc1fd80014b5e10f9cfe0fea000a5af087ce7ef7f000052d7843e73f3bf8000296bc21f39f7bfc00014b5e10f80f9cfe0000a5af087ad7ce7f000052d7843ad7e73f8000296bc01c21f39fc00014b5e00e10f8cfe0000a5aedef087f07f600052d76f7843f3bf8000296bb7bc21f39fc00014b5d8cf5af9cfe0000a5aec675afad7f000052d7633843fc3ff000296bb19c21fe1ff40014b5d8ce10ff0ff5000a5aec67087f67f800052d7633843fabfd400296bb19c21fd5fe00014b5d8ce10feafec000a5aec67087f07fe80052d7633843f83ff000296bb19c21fc1ff40014b5d8ce10fe0ff5000a5aec67087f07f980052d7633843f83fc000296bb19c21fc1fde0014b5d8ce10fe0fee000a5aec67087f07f600052d7633843f83fa800296bb19c21fc1fd00014b5d8ce10fe0fe4,
0xb7fda56c67087f00005bdf633843f3bf80002defb19c21eb5fc00016f7b4ae10fe0fec000b7bda57087e77f00005bded2b843e73f80002def695b19e31fc00016f7b4ad8ce10ff0000b7bda56c67087f40005bded2b633843f80002def681b19c21fc00016e0b4ad8ce10fe0000b704845a56c67080005b81bded2b633840002c21695b19c21fc0001610908b4ad8cfe0000b0837bda56c67f000057ff633843d6bf80002bff695c21f39fc00015ffb4ae10f8cfe0000affda56c67ad7f000057fed2b633843fc0002bff695b19c21fc00015e0b4ad8ce10fe0000af05005a56c670800057817fed2b633840002b19695b19c21fc000158ca00b4ae10fe0000ac62ffda57087f000053ded2b843e73f800029ef695b19c21fc00014bfd8ce10fe0fea000a5fec67087ad7f000052fed2b843e73f8000297f695b19c21fe00014bfb4ad8ce10fea000a5fda56c67087f000052fed2b60363384000297f681b19c21fd40014bf908d8ce10fe0,
0xc845a56c67087e00006422d2b63384387c003211695801f39fc0001908b4ab7be10fe0000c845a47087f07f60006422d23633843fa0003211691b19c21fc0001908b40e10fe0fec000c845a07087e67f00006422d03843e73f80003211681b19e31fc0001908b40d8ce10ff0000c845a06c67087f50006422d03633843fa0003211681b19c21fc0001908b40d80d8ce10000c844f7da56c67f0000642247ed2b633840003201b19c21f95fc0001900d8ce10f5afe0000c805a57087f07f60006402d2b843f3bf80003201695c21f99fc0001900b4ae10f9cfe0000c805a56c678c7f00006402d2b633c43f80003201695b19c21fe0001900b4ad8ce10fe8000c805a56c67087f00006402d03633843fa8003001b19c21eb5fc0001800d8ce10f4afe0000c005a57087ce7f00006002d2b843e33f80003001695b19e31fc0001800b4ad8ce10ff0000c005a56c67087f40006002d2b633843f80003001695801f39fc00017ffb4ad8ce10fe0,
0xc846c67087ad7f00006423633843d43f80003211b19c21e95fc0001908d8ce10f40fe0000c846c670875aff000064236336f7843f800032116bfb19c21fc0001908b4af5af9cfe0000c845a578c7f07f60006422d2bc63f3bf80003211695e31f39fc0001908b4ae10ff0ffc000c845a57087f67f80006422d2b843fabfb0003211695c21fd1fd8001908b4ae10fe0ffc000c845a57087f07f98006422d2b843f83fb8003211695c21fc1fd8001908b4ae10fdefe0000c845a57087e77f80006422d2b843f3bfa0003211695c21f9dfc0001908b4ae10fccfe0000c845a57087e07e70006422d2b843e73fc0003211695c21f39fd0001908b4ae10f9cfe0000c845a57087c67f00006422d2b8439cff80003211695c01f39fc0001908b4ad8cf18ff8000c845a56c678c7f80006422d2b633c63fa0003211695b19e31fc0001908b4ad8cf10fe0000c845a56c67087fc0006422d2b633843fc0003211695b19c21fd0001908b4ad8ce10fe0,
0xd005a57087c67f80006802d2b843e33f80003401695c21ce7fc0001a00b4ae00f9cfe0000d005a56c67ad7f80006802d2b633d6bf80003401695b19ea1fc0001a00b4ad8cf18fe0000d005a56c67087f80006802d2b633843fa0003401695b19c21fc0001a00b4ad8ce10fc0000d005a56c670870f8006802d2b003e73f800034016957dfb19fc0001a00b48d8ce10fe0000d005a06c67087f500068029ced2b843f8000340143f695b19c200019efb4ad8ce10fe0000cc65a56c67087f00006632d2afbf843f80003295b19bdfc21fc000194ab4ad8ce10fe0000c8fda56c67087f00006432d2b633843f800032196956bfc21fc000190ab4ad8ce10fe0000c846c67ad7ce7f00006423633c63f3bf80003211b19e31eb5fc0001908d8ce10fdefe0000c846c67087e77f80006423633843f3bfa0003211b19c21f9dfc0001908d8ce10fccfe0000c846c67087e57f00006423633843f03f80003211b19c21f81f9c001908d8ce10f5afe8,
0xd846c67087ad7f00006c22d2bd6be73f80003611695e31f39fc0001b08b4ae10fe0ffc000d845a57087f07f60006c22d2b843f7bf80003611695c21f9dfc0001b08b4ae10f9cff0000d845a57087ce7f40006c22d2b843e73f80003611695c21f19fc0001b08b4ae00f9cfe0000d845a56c67ad7f00006c22d2b633c63f80003611695b19c21fe0001b08b4ad8ce10fe8000d845a56c67087f00006c22d2b003e73f80003611681c21f39fc0001b08b40d8ce10fe0000d805a57087ce7f00006c02d2b633843f800034e7695b19c21fc0001a42b4ae10e73fe0000d215a56c67087f0000687ed2b633843f80003421695b19c21fc0001a0ab4ad8ce10fe0000d055a56c670870f8006803843d6be73f80003401c21eb5f19fc0001a00d8ce10fcafe0000d006c67087ad7f80006803633843d6bf80003401b19c21e95fc0001a00d8ce10eb5fe0000d005a57ad7ce7f00006802d2bd6be33f80003401695c21f39fe0001a00b4ae10f9cfe0,
0xda06c06c67087ad0006d03423633843f80003681801b19c21fd4001b40b7bd8ce10fe0000da05a57ad7ce7f00006d02d2bd43e73f80003681695c21f39fe0001b40b4ae10f9cfea000da05a57087ce7f00006d02d2b843e33f80003681695c21f01f38001b40b4ae10e73fe0000da05a57007ce7f00006d02d2b633c63f80003681695b19e21fc0001b40b4ad8ce10ffa000da05a56c67087f98006d02d2b633843fc0003681695b19c21fd4001b40b4ad8ce10fe8000da05a56c67087f00006d02d2b633843f28003681695b19c21f80001b40b4ad8ce10f90000da05a56c67087c00006d02d2b63384387c003681695b11b19c20001b40b4ad80e10fce000da05a56c07087e60006d02d2b603843e70003681695b01b19c20001b40b4ac00f9cfe0000da05a55afec67080006d02d23633843f80003611c21f39fbdfc0001b08e10f9cfcefe0000d847087ad7ce7f00006c23633d6be73f80003611b19c21fbdfc0001b08d8ce10fcefe0,
0xda46c07087f07f60006d23603633843fb0003691b01b19c21fc0001b48c00d8ce10fe0000da45a57087ce7f00006d22d2b633843fc0003691695b19c21fd4001b48b4ad8ce10fe8000da45a56c67087f00006d22d2b603633840003685695b19c21fc0001b40e10f9cfe0fea000da07087ad7ce7f00006d03633d6be73f80003681b19c21fe1ff4001b40d8ce10feaffa000da06c67087f57f80006d03633843fabfb8003681b19c21fd5fd8001b40d8ce10fe0ffa000da06c67087f07fa8006d03633843f83fa8003681b19c21fc1fd0001b40d8ce10fcefea000da06c67087e67f50006d03633843f2bf80003681b19c21f39fd4001b40d8ce10f5affa000da06c67087ad7f80006d03633843d6bfa8003681b19c21eb5fc0001b40d8ce10f50fea000da06c67087a57f00006d03633843c63f80003681b19c21d6bfc0001b40d8ce00e10fea000da06c46c67087f50006d03623633843f80003681b01b19c21fd4001b40d80d8ce10fca,
0xda55bfec67087f00006d2adef843e73f800036956f7c21ce7fc0001b4ab7bd8ce10ff0000da55bdec67087f00006d2adef603843f800036956e7b19c21fc0001b4ab6be10f9cfe0000da55b5ec67087f00006d2adab633843f800036956c1b19c21fc0001b4ab5fe10f9cfe0000da55afec67087f80006d2ad7f633843fb00036956bfb19c21fc0001b4ab5fd8ce10e1f000da55afec66cff080006d2ad6f633843f800036956b5b19c21fc0001b4ab4fd8ce10ff0000da55a7ec67087f00006d2ad3b633843f80003691c21f39fc1ff8001b48e10f9cfe0fec000da46c67087f87fe0006d23633843fb3fc0003691b19c21fd5fd8001b48d8ce10fe8fec000da46c67087f07fe0006d23633843f83fc0003691b19c21fc1fdc001b48d8ce10fe0fec000da46c67087f07f50006d23633843f83fa0003691b19c21f9dfc0001b48d8ce10fccfe0000da46c67087ce7f00006d23633843d6bf80003691b19c21eb1fc0001b48d8ce00e10fe0,
0xda56086c67087f00006d2b033633843f80003695819b19c21c3e001b4ac00f9cfe0ffc000da56007ce7f07f80006d2b003e73f83fb0003695801f39fc1fd4001b4ac00f9cfdefe0000da56007ce7e77f00006d2b003e03e73f80003695801eb5f39fc0001b4ac00f4af9cfe0000da56007087ce7f80006d2b003843e73f80003695801c21f19fc0001b4ac00e10e73fe0000da56007007ce7f00006d2b003633e73fc0003695801b19f39fc0001b4ac00d8cf90fe0000da56006c678c7f00006d2b003633843fc0003695801b19c21fd0001b4ac00d8ce10fe0000da56006c67087e00006d2b00363384387c003695801b19bdffc0001b4ac00d80f9cfe0000da560060fec67080006d2afff633843f800036957dfc21f39fc0001b4abefd8cf9cfe0000da55f7ec67087f80006d2afbf633843f800036957dfb19c01fc0001b4abefd8cdeffe0000da55f56c67087f00006d2af83633843f800036957c17dfb19c20001b4abced8ce10fe0,
0xda56c07087ef7f00006d2b603843f3bfc0003695b01c21f9dfc0001b4ad80e10fccfe0000da56c07087e07e70006d2b603843e73ff0003695b01c21f39fe0001b4ad80e10f9cfec000da56c07087ce7f00006d2b603843e33f80003695b01c21ce7fc0001b4ad80e00f9cfe0000da56c06c678c7f00006d2b603633c43f80003695b01b19c21ff8001b4ad80d8ce10ff5000da56c06c67087f80006d2b603633843fb0003695b01b19c21fd0001b4ad80d8ce10fe0000da56c06c67087e60006d2b603633843f00003695b01b19c21ea0001b4ad80d8ce10f40000da56c06c670870f8006d2b60363367f840003695a11eb5f39fc0001b4ad08e10fe0fec000da56847087ef7f00006d2b423843f3bf80003695a11c21f39fc0001b4ad08d8cf9cfe0000da56846c678c7f00006d2b423633843fc0003695a11b19c21fd0001b4ad08d8ce10fe0000da56806c67087f00006d2b2d7633843f80003695909b19c21fc0001b4ac1fd8ce10fe0,
0xda56c66f7f087f00006d2b6337bf803f80003695b19bd9c21fc0001b4ad8cde0e10fe0000da56c66f06f7f080006d2b63373b843f80003695b19b7fc21fc0001b4ad8cdbde10ff0000da56c66def087f00006d2b6336d7843f80003695b19b5bc21fc0001b4ad8cdace10fe0000da56c66d07087f00006d2b63367f843fc0003695b19b3fc21fd4001b4ad8cd9fe10fe0000da56c66cff0870f8006d2b633677843f80003695b19b39c21fc0001b4ad8cd8fe10ff0000da56c66c7f087f00006d2b63363b843f80003695b11c21fd5fd8001b4ad88e10fe0fee000da56c47087f07f60006d2b623843f3bf80003695b11c21f39fc0001b4ad88d8ce10ff0000da56c46c67087f60006d2b623633843fa0003695b11b19c21fc0001b4ad84e10fe0ff5000da56c26c67087f00006d2b603d6be73f80003695b01c21fe1ff8001b4ad80e10fecff0000da56c07087f07fe0006d2b603843f83fcc003695b01c21fc1fdc001b4ad80e10fe0fec,
0xda56c6708739ff00006d2b6338439c3f80003695b19c21cc1fc0001b4ad8ce10e52fe0000da56c6708718ff00006d2b63384387ffc0003695b19c21c3ffd8001b4ad8ce10e1ffea000da56c670870fff00006d2b63384387ff38003695b19c21c3ff3e001b4ad8ce10e1ff9c000da56c670870ffaf8006d2b63384387fd68003695b19c21c39fc0001b4ad8ce10e1afe0000da56c670870aff00006d2b63384384ff80003695b19c01fd9fe0001b4ad8ce00feaff0000da56c67007f07fe0006d2b633803f83fe8003695b19c01fc1fe0001b4ad8ce00fe0fef000da56c67007ef7f00006d2b633803e73fc0003695b19c01f39fc0001b4ad8ce00f90fe0000da56c67007ad7f80006d2b633803d6bf80003695b19c01ea1fc0001b4ad8ce00f18fe0000da56c67007087f80006d2b633803843fa0003695b19c01c21fc0001b4ad8ce00e10fc0000da56c670070870f8006d2b6337ff843f80003695b19bdfeb5fc0001b4ad8cdefe10ff0,
0xda56c67087c67f80006d2b633843e33f80003695b19c21f11fc0001b4ad8ce10f80ffc000da56c67087c07f80006d2b633843e03fb0003695b19c21f01fc0001b4ad8ce10f7bfe0000da56c67087afff00006d2b633843d6bfc0003695b19c21eb5fd0001b4ad8ce10f5afe0000da56c67087ad7e00006d2b633843d63f80003695b19c21ea1fe0001b4ad8ce10f50fea000da56c67087a87f00006d2b633843d2bfc0003695b19c21e95fc0001b4ad8ce10f48fe0000da56c67087a07fd0006d2b633843d03fc0003695b19c21e81fd4001b4ad8ce10f40fe0000da56c670878c7fc0006d2b633843c63fc0003695b19c21e31fd0001b4ad8ce10f18fe0000da56c67087887f00006d2b633843c23f80003695b19c21e01fc0001b4ad8ce10ef7fe0000da56c670875fff00006d2b633843ad7fc0003695b19c21d6bfc0001b4ad8ce10eb0fe0000da56c67087507f00006d2b633843a53f80003695b19c21cfffc0001b4ad8ce10e73ff0,
0xda56c67087f07f20006d2b633843f83f8c003695b19c21fc1fc4001b4ad8ce10fdffe0000da56c67087ef7f80006d2b633843f7bf80003695b19c21fb9fc0001b4ad8ce10fdafe0000da56c67087e87f00006d2b633843f3bfc4003695b19c21f9dfe0001b4ad8ce10fcefe8000da56c67087e77f00006d2b633843f3bf40003695b19c21f99fe0001b4ad8ce10fccfea000da56c67087e67f00006d2b633843f2bfc0003695b19c21f95fd8001b4ad8ce10fcafe0000da56c67087e07f80006d2b633843f03fb8003695b19c21f81fd8001b4ad8ce10fc0fea000da56c67087e07f00006d2b633843f03f78003695b19c21f81fa0001b4ad8ce10fc0fce000da56c67087e07e60006d2b633843f03f28003695b19c21f7bfc0001b4ad8ce10f9ffe0000da56c67087ce7f80006d2b633843e73fa0003695b19c21f39fc0001b4ad8ce10f9cfc0000da56c67087cc7f00006d2b633843e43fc0003695b19c21f21fd8001b4ad8ce10f90fe0,
0xda56c670fff07f80006d2b63387fe73f80003695b19c3feb5fc0001b4ad8ce10ffaffc000da56c67087f87ff0006d2b633843fc3ff0003695b19c21fe1ff4001b4ad8ce10ff0ff8000da56c67087f87fa8006d2b633843fc3fcc003695b19c21fdffe0001b4ad8ce10feeff0000da56c67087f67fd0006d2b633843fb3fcc003695b19c21fd9fe0001b4ad8ce10feaffc000da56c67087f57fa8006d2b633843fabfc0003695b19c21fd5fd8001b4ad8ce10fe8ff8000da56c67087f47f80006d2b633843fa3fb0003695b19c21fd1fd4001b4ad8ce10fe0ffe000da56c67087f07fe8006d2b633843f83ff0003695b19c21fc1ff6001b4ad8ce10fe0ffa000da56c67087f07fc0006d2b633843f83fdc003695b19c21fc1fea001b4ad8ce10fe0ff3000da56c67087f07f88006d2b633843f83fc0003695b19c21fc1fde001b4ad8ce10fe0fee000da56c67087f07f60006d2b633843f83fa8003695b19c21fc1fd0001b4ad8ce10fe0fe5,
0xda57007ce7f07f50006d2b803e73f7bf80003695c01f39f9dfc0001b4ae00f8cfe0ff0000da57007c67ce7f00006d2b803e03e73f80003695c01eb5f39fc0001b4ae00f5af8cfe0000da57007a57ce7f00006d2b803843e73fc0003695c01c21f39fc0001b4ae00e10f8cff0000da57007087c67f00006d2b8038439cff80003695bdfc21f39fc0001b4adbde10fe0fec000da56def087e77f00006d2b6f7843e73f80003695b3fc21fc1fd8001b4ad9fe10fcefe0000da56cff087ce7f00006d2b633d6be73fc0003695b19eb5f39fc0001b4ad8cf5af90fe0000da56c67ad7c67f00006d2b633d6be03f80003695b19ea1f39fc0001b4ad8cf4af9cfe0000da56c67a07ce7f00006d2b633c63f83fe0003695b19e31fc1fe0001b4ad8cf18fe0fec000da56c678c7f07f50006d2b633c63f83fa0003695b19e31f9dfc0001b4ad8cf18f9cfe0000da56c678c7ad7f00006d2b633c03c63f80003695b19d6beb5fc0001b4ad8ce73f9cfe0,
0xda57087c87ce7f00006d2b843e33f83fc0003695c21f19fc1fd8001b4ae10f8cfe0fea000da57087c67e77f00006d2b843e33e73f80003695c21f11f39fc0001b4ae10f80fe0ffc000da57087c07f07f60006d2b843e03f7bf80003695c21f01f9dfc0001b4ae10f80f9cffc000da57087c07ce7f80006d2b843e03e73fb0003695c21f01f39fc0001b4ae10f80f8cfe0000da57087ad7ce7f80006d2b843d6be73f80003695c21eb5f19fc0001b4ae10f50f9cfe0000da57087a57ce7f00006d2b843d2be33f80003695c21e81f39fc0001b4ae10f18fe0fec000da570878c7e77f00006d2b843c63e73f80003695c21d6bf39fc0001b4ae10e73fe0ff3000da5708739ff07f80006d2b8439cff83fb0003695c21ce7fc1fd4001b4ae10e73fcefe0000da5708739fce7f00006d2b8439cfdeff80003695c21ce7eb5fc0001b4ae10e60e73fe0000da570870ffce7f00006d2b803e73f83ff0003695c01f39fc1fe0001b4ae00f9cfe0fec,
0xda57ad7ce7f07f60006d2bd6be73f83fa8003695eb5f39fbdfc0001b4af5af9cfcefe0000da57ad7c07ce7f00006d2bd03d6be73f80003695e31eb5f39fc0001b4ae10f9cff0ffc000da57087ce7f87fd0006d2b843e73fb3fc0003695c21f39fd5ff8001b4ae10f9cfeaff0000da57087ce7f57f60006d2b843e73f83ff8003695c21f39fc1ff8001b4ae10f9cfe0ffa000da57087ce7f07fa8006d2b843e73f83fcc003695c21f39fc1fe0001b4ae10f9cfe0fef000da57087ce7f07f70006d2b843e73f83fb0003695c21f39fc1fd4001b4ae10f9cfe0fe8000da57087ce7f07f18006d2b843e73f7bfc0003695c21f39fbdfc0001b4ae10f9cfdcfe0000da57087ce7e77f80006d2b843e73f3bf80003695c21f39f99fc0001b4ae10f9cfcafe0000da57087ce7e07f00006d2b843e73f03f78003695c21f39f81f9c001b4ae10f9cfbdfe0000da57087ce7cfff00006d2b843e43f83fb0003695c21f21f9dfc0001b4ae10f90f9cff0,
0x1befd8ce10f5afe0000dbdec67087e77f00006def633843d6bf800036bfb19c21fc1fd4001b5fd8ce10f5afe0000dadec67087f07f60006d2bd6be73f83ff0003695eb5f39fc1ff4001b4af5af9cfe0ff0]

def hashP5 : List Nat := [0x407800000000000000001b80000000000000000000000020000000000001140000000000000139000000000068d25d899c000000000000000000000000000000002238bb80007900d2800000000000000002da0001ef8d6423a0e1,
0x302000000000000018180000000000000000000000000000000000003d8000000000000000000000000000000000000000000000000000000000037a000077e000000000000000000000000007ee306800000070108080004b054000003f4000000,
0x234001fa422e08f0000000000000393000000000013c00000000000001dfc00019e0000000a28000000000082000000010780008372488490000000000000000000000000000000000001f2c0007e70000000000000000000044c6eb37b0000000000,
0xb903740000000000892000000000000086141b126476200000013c800000000020bc0007a2000000000000000000000000000000710000191000000000000000000000000003990000dce00000011fc000000000000000000000000000000000000000000000,
0x45c00000008640000d4000000000000000000000001d700000000004bf177800000000000008a800000010800000002c1000000000000044e800082a00000000000000000001eb4bf000000000000004b600000000000000000000638000,
0x2da030c000074000000000000000000002e60000001894000000069000000000000000000000000000000646000000000000000002980000008340000d7c9ac47100000000000000fd00000008c61dd800000000000000000005f410500000000002058000000000,
0x40a8000000000000068800000000000000000000000000000000000000000000040c9720a0000043a98685782aa00018880000001e8800000000000000000005bb00022208683fc09780000000000000f08000000000000000015f0000000000000,
0x15200000004ad18416dc00000000000000000001a200000000002730000000000000198400075f2ce9c004f800000000000008250001d900004e424f8000b2e4311ba1f1ca7204f0000000000000000000000000000000000001a400000000000000340000000000,
0x20786b47e00000000000000000000000000000000000010a67b640d80000000000000000e1400000000000000000000000000313000000000000000000000000000000b7c000808000020c0000000000000000000000154400000000000000000003748a580003e8,
0x4220000000000000000000000000001f000000000000000000000002fd00000000000000000000f1817c0001f64b100000000000000000000000089800000000000000000cd8d1800000000000000002d500012700000002b4080c1960000000000000000,
0x3330000000000000000033800000000000000002d6000000063d000000000049a00000008940000000000000000000000000029400000000000000000fd40000000000000000000000165000000000007b4000000000000000000000008f8000596,
0x1b000001540001a406ac0000000000000000000000000000000005540000000000000000000000000000000000000000001f90000000e5017433e942400000000000000000000000000f0e00000000010ca68100000000000004468000000000000222c3a8531,
0xfac6bf2cf81e89722a20000000acc342000000000000000000000000000000428c000000000000000000000000000034700000008c666300000000007770000000000000000000087000000000000000000001f8011800000000009d20000000000000000,
0x116c0000001e4993400000036a00fc0000003c6800000000000000000000000000000bac2dd00019685741ab000016400000000000000000002ab0000dda000000000000051800000002780000000f64c265c2000000000000000000000000000000000000000,
0x11e40000002508aa04e00000000000000000000000000060b00000006ce00000013a90820000000000000000189000000000000009c8000000000000000016200000000000000508000000000000000000000000000000000000000000000000,
0x72a00000000002c700000000000000001df8000000000000000000000000004280000000000000000000000000000000000009ec4320000000000000000000000000000007c48063af0000000db2704000000000000000000000000000000000000000,
0x5c10000000000000000000000080200000000000002f6800000000000000000000000000a5cbf600000000000000000000000000000000002400000000000000006a225a80000007ed1d48d2000000004a0000fbe2c80d08000000000000000091a000,
0xc6c000000000105c00000000000000000000000000000000000000000000036400000006fd0e18000000360000000000000000000000000000f3800000000000000000b8000000000000032000000000004011ad91d86ca0002c500000000000c20000bf2000,
0x7b32b002a800087d19c0000000000150800000000020280000000000660000000000000000000000030900000000003e11bd4c920000ee00000000cf28b0000aca00000000000000000000000000000000000000000000000000000000000000000000,
0x5af000000000000000000000006df2ec00009c20000000000000000000000030a00000000000000000001ec00005a70000000000000000000000000000000000000002fd0000000000000000000000010d800000000021f92a4000000,
0x1bc047c00000041f8000000092000000063c00000022e06a27101c019180840723fe00000000001630000000650000042c0000000488000000638000000000033d000000000000000000000000000000000000843000000000000000015f426853a00008087603b3,
0x1531a800000003b88000000000000000000078500000000000002f280000000001fc800000000000000005260000001ffce8c48e0000000d4e37e0000000000000000000000012d000000000000000020440000001d7000000000000000000000000000000000000,
0x3040ee08ae00003b000000067323680000000000000000a7c0000001cd861e00043480000000000000000000000000000000055300000000000000000000a860000000000f6432901380009ee0000000000000000000073c000000000000036200000000000003b5,
0xda800084e0003a600000005b912480000002f800000000002040000680000511000000000000000002680000001078000000000000000000000000020b80000001c989786160000410000000000000145511e0000000000a4400017c9b401667db0000000000000,
0x410000367000000000000000008080cd0000a6c0000003ea0000000000000000000003b0b60000000000000000000058321c8cb800000000000000000002a500003fe000000000000000000000000000000002124d4235a16600000002da0000000000000,
0xb1a000000148c0000003b280c80005e945e80000000000000000000000165000000010d2158000000000000000000000036e80000000001db067400000000000000000000001f0400000000000000000003d70c98c7e0000000824000000,
0x1e785140000000000000000000000000047812800015880000000001498000000000000000000043d800097a6ee19e11540960000000ad81d60001bc9fc40007f63418f601b2000000000000000000000000007380000000716000000000000000044b1d38000000,
0x158000062263a000114cb200003cd1e444e8000020800000000000011a8aba00000000000920000000000000248000000000000000000000006dc0000000d2a06700000000000000000000000000000181c00061f000000000000026500000000000000000000000,
0x2288ef80df0000000000000000000000000000000000005d5062a31c000000000000000008600000000000000000000cf84a3000076cb6c702000000000000000000000008551e600000006410000000000000,
0x2e4800000000000000000ee60f249800000000042003e800000000000000006b20001c4862a0000000000a1e26d000000000000000000000000000000000ad679f27880000000000000000000126000000000000000000000000000000000b4c0002b70000000000,
0x1b700000000000002c8901829e0000000000000000000000000000035d800085e35204e8000c58000000000000000000003cc0000000001d2800000000000000000001a2884c000000000000000000000018e400000000000000001062808000aa4000,
0x47b171030000e0000000000ed6000000000000000013400000008ae000000000077a000000000000000000000000000000000f502830f180002b6000000000000000020c000000000000000000000000000000000000000000000000000000001a6713,
0x880000000ee000000000000000000000005c30000000000000000000000000036100003fa00000000003065d9000000000000000019609f412706b1ab40000000ae80007fe6600001dd400000000000000000004331ea40000000000e98000000,
0xb5000000000002641020001fb8000bd6398000000000001900007a80000000000000000000257000000000000000000000000000000000000239000000074814300001bc0000000d5c0000000000000000000079000000081205f0000f12000,
0x4e000000000000017900006d60004451e700000000000000e2c0000000000e9a6860000000000000000000089a0002bf00000000000001ef026200000000000000000000000000000000000000000000000000005750fb80000000000000000000000,
0xafe0001c480000000000000000000000000000000000000013180000000000000000000000000000000000000000000000000000b480002d68704f4e000000000000000000000005f60003f31abcde267630d800000025a07a1774b7800028d0000000000,
0xf4c3c80811560000000000000000000000000000000000000f04000468000000000000024b000000000000000000008701d180000003dd11c000000000000000000000000001b300000003868b1400000000000000000000000c007dc000,
0x1080003e5000000066f0001db80004b23360000dca00008b000108c00000000000002000000000000000000000117e5814350cac5023040000000000000000021c03c00000007580004e2000000000085e0000000450000,
0x134c0007f438f16f8000000161800101a000000000000000000010d800000000019890fc00000000000000001f3800000000000000000000000000000000000402000000000000000011344d222080000004f017b0000000327000097c0000000000000000880,
0x2281e00004370a80000000000000000000000000000000000000000000858303000000000000000000009f00003fa80002de000365189c00000000000000000000000aa40004192cd8000cbe000000000000000000000000000000000000000715000000000084c,
0x39816cccac00023600001cc251425000000000018d000000000000000000000000f3000000000000000000000000000000aa00000000001106000000000000000000000000000000000000000000000136108e00000007c000083200000000000000000000000707,
0x1310b6000000000008880005b800000003f80000000000000582000000094078300000000000004508000e364cb0000000000000000000000000000007a060e35e36b826000000045000000000000000000000000026000000000005d80000007a3,
0x18c400000000000000004621de8a646c24234120000000000000000000000000000000000000000000000000000000000000017b8000b2600012e06d80000000000000dde00027d8000000000000000000000000000000000000000000674000,
0x34d00000000000001780d780000000f580006cb34500000000000000000000000000173c00000000000007960001bd00000000002ff00000b627d0001fa878c0000000000f000000000ac8000000000000000034e2ef8000000000000000000000026007ad13e0c1,
0x3903dc80001a000000000000000000002150000000000000000000040d000048c000000000000000000000000be0000000000000000000000005a8c802680000000000000000000000000000000000044b80000000000000000000000,
0x20cc0000000000000000000000000000084d0000000000000000000110a7ec00000007c4000000140800000036d178c0000003e900011300001c200000008282fb0000d160000000000000000000000000000000000010c00003a29504000000,
0x20a00000000000000000000000000000015600000000010de5ba15d800c00000042e00000002e90000000000000000000000000000020800000000000000000000000000000000000000000000000000000000071000000024677800000008c202c,
0x88800000073b0000000252000000000083624e0000928a6e00000000000004ee26380000000e91fd85ac000172000000042a00000000000006f700000000000000000000000000310000000000000000000000000000000000000000000000000007d8000448000,
0xd620000cf800094e4a23af0000000000000000000034f436800000000000000000000000001f8cf7044334d9cb4000000000093062c00022e000000000000018840008132f3800043a000000000000000000022bcf88000000000102e0000000aac000599,
0x1f507f80000000001c2c00000023c1d680000000d480005e600000000000004d400000000006be0000000b8c00001080000000000000000a5c000000000000033f0000000e84164000000037200000020e40002800000000e8e63c2fa99200000000000000000000,
0x7480000000d600d65732628000000000000000000000000000000000004060000000000000000000000000000010e679204e038c00065b24d9eb00000000000000a8a00001414302fa6d60001e4c00000000000000000002f300003300000000000000000,
0xae441600000000006c132008e400000000020f08c00003cb011000000000008600000000000a607b482b26d0a103344810001bfc000000000000000067538a00000ac0000001c440000000000000000000000000000000000014f40000000000000000000,
0x55f000208c000000000000030000000000000000003c2000000000000000000000002bb8000000000000000000083a00000000000000000c640100001f1800000000000000000000001318000458000000000000046b00000000006a600000000003e9,
0x3410d2800000042280008260000000000052038000000000000000000000001783f980000000003b916f40003cd000000000000009080000006b60000000000000053a224000000000000000000000000009fe00000000000000001f29dcc84c0000000000000759,
0x15200000000000000002a7800000000004400000000000000000000000000000000000000000000000000000000ac638e14aa12000000000000000001aa0000c88000000000000000000000000000000003ef00006fe0000000000000000000000066a40a,
0x144a01c48a4940000000000000000000074407000000000000003ea80000000000e020500000001b4851826400023a810000057a00000000008300000000000000000000000000000000000000000000430000136000000000000043400000000000000000000000,
0x2c48000000000362800000000000000000000003f400142f400000000000007412d182c00002e600000000000000001fec0000003849600000000000000000000000000000005d400000000001f600000000000000000000000000000000000000005e8000000353,
0xe0c5ff1a0862ca3a0002880adc00072723a0949054000000000000000000000000000000000dc40003e1369000000073535a8000d8c5de2b5054c0ca18e27600000000000ac800000000000000000000000000000000000000000099000000007bc000000,
0x290800000013039480000000001998000000000000213cf74000000000000000000000000005f300000000000001cd800000000000000000000000000000cb8000000000000000000016c8016000000000000000000000000003a80000000000000,
0x8e31d00000000a400000010304ae0000001f1800000000000000004a4000000000000000016800000000000000000000329000000043a00000003925ea00000006fa0000000000b6000000000000003ed00000000007ef000000000000000000006ee000,
0x33d00000000000c4800000000030700000000000001944000000000000000000000014cc90a1880000000000000000000000000000000000000000ab80000006ae000061c000000000000000029a3f21cc4844000000000000000000000000000003bb0000000000,
0x17400002c02e70000000000000000000000000000000000000000000000000000000000000000000000000002d72ce00000003f135296780004b7000000000000010b00000000000000338000000000000000000000000000007b11e906b80000000000000000000,
0x89400004b839c53f00000000000000000000000095000000000000000000000000001a1800000000029b000000063e0001cfc366000032000000000000000000000000001a480003281e196d40000000000000c6e00000005d800000000000000ba000,
0x951254c460002ad80000000000001d100000000000000de400000000000003c71960000000000000111401a0000000000000000000000000000000000000005e2000000021c00043c00000000004470b580000000000000000000249000000000000000000004d5,
0x2f780000000000001e1818400002f053000000000000000000003e722b000000000002a00004351da00000000000000000718000000000000000000000000003b70000000d3e2e000015f0000000234868c2205030000000000000000000090866e3060000b4a876,
0x43e171c22a000335000000000000000000000000000000000000000000000083100010386c8000000000016e0002948000000000000000000000000000000000000000000a7000000016b84fc000000000000072210613f4000000,
0xa1c231000000106a000260800056a000317800000057b0001a30000000000000000000000018a00000004370000000000000000037a0000000000bd80000000a387a8000000000000000001122f800000045d961000030e0001be00000000000000000000,
0xece00000004200004be0000000000000000000000079500000000000000000000000000000000000000009c00000000000000000000000000000000000000000000000000000000000000000000000000038412600005ee000119c0fc0002b8000072c546,
0x800000002e2000000000000000005f80000001208000000000133c5d600000000000000004580000000000000000104c0000000000000000128000000000040c00000000000000000000000121800000000000013400da000000074c000000,
0x181000000000029c00000009ea00000020e00000000000000000000000000000000000000000002d21ea83b06f80000000000b167a400000000007eb21e0000c120000001cd00007cc0000000000000000104800000000000003780000000000000000,
0x1100000279000125c00000000000000007e100000000000000001748000000000122400000000000000005d700000000003a00c600000000000000000000000000000055e00000000000000003b79a3c000000000000000000005ca0380000000000000000000,
0x32b80000000000000000ce055c4611b6c0007c026b800000000000000003ca00000000000000002450000df82ad00000002d43b90000000ab27982150000000000000000000000000000000000000000000a6a000000000000073700000000000000308ef000007d,
0xef82c4000000000000000000001300000000000001a3832a74318a00008f816e00000000000000000000000000000195000000010395c400015a00000000000000000000df20001c51a5c6ea1f200000010f20000000000c8400000020f40000000000000000000,
0x504000000000000034f1ac00000003cf065c000000000107c000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000002660000000000000000000000000000005300000000000000ae00008a6,
0x461a09c000000000000000030a2380e482fc00030b80f8000000091000000000038d144c97400037100000000000000000000000000230484a33b0b40000000000449800000000000000007e400000016a8000000000000007400009f000000000000011748420d8,
0x2d00000bb0000000000010c1b659a00000000000000000a747560000001e740000000000b640007d712d8000000000000000000080b0000000206000000000000000010b99649561c5000000000000000000000001b200000000000003348000000000,
0xc6821f00000000000003bc812000005700000000000003ae00ac3d80000000000000000000000048e000000000000000008c00005ea00000002d800000024e800000000000002b4000000000218c000000000000000000000000000000000001b80000000,
0x40f0000000000125800029c10900000000000003ca00e4000000198800000000000000000000633ac00000000000da1cbc000000000000012c00030e00000000000000db870c0000001e8000000000000000000000000ab8000465133071c5140004161fe80005bf,
0x7220000000d985b6167000000057a0000d4000000056716700000000000000000ae83050000000000000000000000000030c8000000000000000000000000014a0e48000000147800078a00008c80003b2000000000084e0000000000000000000070e1f5,
0x3ec000000000000013640000003400000000242000000000000000000010e223400000000000000000000be088c00023240000000000000000000000000000000000000007100002b619e000000016584ec00084b000043c00000000014ec00085b,
0x8c800000000002a8000000000000000000000000000004b20000000000b5000000000000004580b3000000030c0000000000000000024c00000011b800000000000000bc0000003358000384000000000118a000442000015e0000000000d506350000000000000,
0x27c80000000dd2d080000005b12ee11383f01be0000000000000000000010a00000000000007bf1a58fd08500000000000fb80000001f74c94000000000000000000000000000000000000000000000000000000017a00000000000000000000000,
0x1c0800000000000022d09b6000000000000000000010c00000003622004000739000000000000000022088c8000000000000000000023010a24bc25994bc4241de00a86580000003b408e800000000500000000000000000aa8000,
0x1b103441460000008000236000000161c0004df000000000000000000000000000001edcd0e00000000003580000000000aec000000000000000000000000000000001f3516e00000018c82e01402d59b1c00000000000000000002779ce80000003080c5c304000,
0xf491dcdd800000000000008b200010f800000000009ec0000000000000fe40000000dbc5f400000000007ae8ba00000011020b50000000000000000000000000000000001d00bc0000f98000000000000000000000003f800000000009740004fc0000000000000,
0x2f100017f478a000000000000000000000000000000000000958000000000069a0000000000000752000000000000030100000003821008000000000000000000000000000008be00000a151c29a00044c8b78000000351976c0000003e4800000072b,
0x1090cda0a21148000ee074b00000000000690000000000000082a1c800000040e0000c60000000000000000000000004341da0000000a1a00000000000000000000000000809000000000000000000000000000001a901740000000000000000052000060c269,
0x41480580001cc0000000000000000000000000000000000000000000001156000000000000000000000000000000c900000000000000000000000000000000000000005ec1e00002bc9330000000000000000000000000000000000000000000000,
0x17080000000000000e680000000000000000000000000000017f000000000000000000000003500001bcc000000000000077c000000000000000000000000000003ab000000000000000000000000001db400052d3dd800000000000000000004b40e58000a38000,
0xc301e400070e0000000c304fe0d780000003ba08d00000000000001ef8d5669c217004c00055a000000000000000000000000000000000be2000000000000000000000000006552c294f037677d39e0e783f664e14817f00007c800018540000000000000000000,
0x1ee0000000000059181400000000008d806806600000000007fd3e800000000000000000cf228f00010b400000000000000003250000000f8a1ee000000000000000000000000a5000000103e0000000000000000000000000000000000000005f244a8478e4a000,
0x1ca000000000000040700780000000000000000000762000000006e85200000000006c30000000000000000000083a00035c00000000000001e5c000000000000000000000000000000003388000000000000000000000000018584820000000000000000,
0x3e88000000000000000000000007c00000001d00000000f105061cb80000180000000000000000000000000000036680010b0633279800000000000000000b01f300013080006fa0000000e9262a1468000000000000069c0000000000000000000,
0x15c80000000000000000c4836300000000000001678000000000000000066e00000000000000000000000000000000000071a6360ec00000000000000000000000000000000000036a80000000000000000a5425600000009061610000000000000,
0xa0e0000000000f3244622c80000000001f99dd0ce800000000007d8000000000000072c000000000000039f000000000000000008a82881e80698c3a0000000000000000000000000000000000000000000000000000000000000000000000000004aa000,
0x2b00007a11100000000000000000000000000007640004e0000000000000000000000000000000001120000000000000000032287281400002b2000000000000000000000000002028e3870f00010440000ae0001d6c8960000000000000000,
0x455081400020b00e00007d600000022900000003170ff833200000000002903ca00000000000000001dec0000000000000000850000000000000000000000006d11439070000000000000000026a00000006f600013b9da43c000000002d100c22b,
0x1909a240000003ff00003ba0000000000000000000000000000009280000000000000000cba5253da8000000000000089c00000000000000000000000000000000000000000000000000000000000289eac0000000001becf160000000000000169000079049a72e,
0xa400000000000000000000000000033200000007540000000000eba14a000000073a00000010680000003148000a0a0000000eb40005cb000038000000000000000004440000000000000000000000000000000000000001caa26d0ac8b900000009a23ce,
0xfe00000002198a9405c0000000000000206000191c0000000000000000000000000000000000000000001e2172800000000000000000000000000af8000000000000000000000000000002bf00001280000000000db45e000000000000f87500000bb4b80000,
0x11bc00000000000000004e70000000dbc64f2330e0c0000000000000000000000000800000023700000000000000a440000002c700000000000000000c0200000000000001490000000000000000000000000000000000000000000000dc6000,
0x6a800000015840000000000000000000214800000000000000000000000000e50000000000000000000000013380000001410000d9e8423d79e04a4e4aa244005c8a2000000000000000000000000006430001b600000000000000bc2000,
0x11f92a000081607a80000001d500000000200000ba800000000028f80000003fd00000000006991e00000000000228000000076c0000000000000000000000000035500000000000648000c9848b00000000000000000000000000000000041c4cd0000000000000,
0x22100008a40000000000000000000000090c025000000000036c000000000052b000000056264b00008c00008a729600180005ca00000000000000001d8c0000004110000000000000000091800000000000000003fb973400000000000000005c50000000000000,
0x9c4000696000000031a00000000000000000001ba00000001809c801b400000000000001351ed800073e6b933d80000000000001530000000000000000000000000000000000001c7c000000000000000000044f00006e44a5,
0x137822c000000000000000000000001b000000000000000000001b40000aaa2b42d1000000000000000000000000001e3c0000000000000e0a0b8000000000087a0000000000000248000000000000000000c400000000000006ac17f000115a0000000000000000,
0x67c000000000000000000000000000003998f80000000000065000000000000000000000000000de062b11780009d01e10001178ec20000000000ada0000000000000000000000000000000000003e8000000000000000000000009c68a80000000000000,
0x52c0006b40000354b5256923f0000e9e000000000026e000000000000000000000000000004221e08000000000000000000000021ac0006ba00000000007513aa000000000000000004a635c00000000007f8000000000000000000000002610000990000000,
0x3420b4c00085f0b280009700e70000000000000000000000000000000000000000000cd053c26e0000000dc248f000000000000000000000007cf0000000bee00000000000006770001ba8988339000044c00027a000000000000000000007ec000,
0x6980003298000ade6940000000cce0003e1825c0000000000000cfe000000000000000000000000004481d080000ea8a30000000000718432000000000000000000000000000000d22036000000000000000d01ece805e8000000000000000020b40000ea,
0x86c0000000000000000000000000000000000000000000000000000000000000081d31d8000000000000000000000000000000000002ab91cc00000000000000000000e880f4eae000000000000000043a00000000000000000000000,
0x272800000043d3598000a9644f1e2000000000000009d40000003698000000000000130c47a0001b8000000000000012010ba00000000000000000000000000000000000080400000000000000003860000000292000000000000000008d40006e6000000000015e,
0x4528000000000145800095e45a13583900000000000000b9c000000000000000000000000000000dc0000390000000201441a00028b85dc00000000000000000000000000000000018000000000000000000003a700000000000000000000000000,
0x1440000000fca0003de80000000003e980000000001bb000000038f354915800000008399c80000000000000000000000000000000000000002b81120000000000000000000000000034280000000000001fc037e00000000000000000000000000000,
0x2a0000000000000000000000043b80000000000000000000000000000000076a28c80000000000000000000000000000000000000000000000000000f904a82230a0800000000000000000000000378000000000,
0x197800093c00000022d4000000000000000000043f8000000273000000000058f0000c08314000000000000000001a81a80000000000180732000000000000000000000000000000000000a88000344000038c0002c6000000089c00000000003240000000000000,
0x5120001374fc40000000000000000000000000000000000001941b000000000000002041c0c612000000000000000000000001880460000000000000000000000000015600000000000000000000719258902400000000000000000000001c5cc06000,
0x5481538a8c03a0000000ca800054200000000000002f200000000000000000000000000000000000016105e400000000000009e8000007000000026c000000058800000000007de0003220000000000000000000000000000000000000000000b24000,
0x152400027600000006603ac0000000000000000000000000000000000000000001fe4c3c18f0000000000000000016800000000015e00000001e98000f6813f0000c6000000001e1c74000000285800000060a00000000007660000000000000,
0x47d000000000000033200a8b0c3730a19578000000000000074a12c000000000023300000000000003cd92c000000004d8000a9c36a00000000000000000748000000000000000000000000000000d7171800000000041080000000000000140000244,
0x51b00004e823800034e800047676000000000000000001898000000000000000000000000006ba00019680005b80000000000738000164800000000000000000000000000000000000000219c00031f1200000dc862d00000002b00000000000000000,
0x67e064000011a0000000000000163000000000083b2cc00000000002758000000000264893cf5469800000000000004588000000000000000000075300000000000000000000000000000221800000000000000000000000acc0000003c70000000000,
0xba25d0000000000000000019780000004488000000221000000053e0000000000e4600000000000000000000000000000090000000000000000000006c90000000c2259500000000004de000000000000000000000000000000000000000000000116c385,
0xdfc00000000000000000000000000000000000000007f0000000a600000000000000000000000000085a000000000083e000000000000044384ac13c000000000081a00000000000002ea00000000002d10000000000487000000000000000000000000ef,
0x34980000480000000000000000000087013e000000000000000000000000000001a4a310f4a43b1500a3032015600008940001cd1ef09800000000b880000006b700014c800000016680000000000000cd8228104000000000053400000000008a90000000000000,
0x1cc00006e0000000000000000000000000000004f400000000003880000000000000000000000000000000000000000000000001af400000006397308f400005f85081e21510000000000000285000000000043100001f80000000000000508000000018c012,
0x1b00000000000002ed0000000000000000000081010f1d54c2831018680cc03072129213708402650448000000000334100000000000022f000000004703b400000016000002a40002e980000000000002248000000000000000000000000001007da,
0x215c0000000000000000000000001000027f000024045a0000000d0000000000000000000000000fe80002ff000000000000000000000003550c9a2cc28e80307c999400073d00003dc000000000000006200042c80000000000001298a9a00000013b450a000]

def dataP6 : List Nat := [0x80600fda56c6708000402ad2b633843f8000201403f695b19c20000001b4af5af9cfe0000000da57087ce7f80000006d2b843e73f80000003695c21f19fc0000001b4ae10e73fe0000000da57007ce7f00000006d2b633c63f80000003695b19c21fe0000001b4ad8ce10fe8000000da56c67087f00000006d2b633843f00000003695b19c21c3e000001b4ac00f9cfe0000000da46c67087f00000006d03633843fa800000296bc21f39fc00000014b5d8ce10ff0000000a5aec67087f000000049ced2b843fc00000024e7695c21fc00000012734b5e10fe00000008f7da57ce7f000000047bed2b633fc00000023df695b19fc00000011ef4b5d8cfe00000008f7939da57f00000004782d2b6338400000023c03df695b1800000118cb4ae10fe00000008c60f7da57f0000000418ed2b843f8000000203f695c21f3800000101fb4ad8ce1000000080fa5aec6708000000407c9ced2b84000000203e3df695b1800000100fb4ad8ce10,
0x8f00f7da56c67080004632d2b633843f800023183df695c21fc000118c1efb4ad8cfe00008a55a56c67087f000045287bed2b633f8000214b695b19c21fc0001063b4ae10f9cfe0000831da56c67087f000040c6d2b633843f8000203f695c21f39fc000101fb4ad8ce10ff000080fda56c67087f6000407ed2b633843fa800203f695b19c21fc000101fb4ad8ce10fce00080fda56c67087ce000407ed2b633843d6800203f695b19c21c3e00101fb4ad8ce00e1000080fda56c66cff08000407ed2b60363384000203f695801b19c2000101fb4ab5fd8ce1000080fda05a56c6708000407e802d2b63384000203f211695b19c2000101f4b5d8ce10fe000080fa5ada56c6708000407c9ced2b843f8000203e4e7695b19c2000101f1efb4ad8cfe000080f8f7da56c67080004056d2b633843f80002027695b19c21fc0001010b4ad8ce10fe000080800fda56c6708000403ed2b633843fc000201f695b19c21fc000100cb4ad8ce10fe0,
0x939da56c67087f000049ced2b603843f800024e7695801c21fc0001273b4ab7be10fe0000939da05a57087f000049ce802d2b843f800024e7211695c21fc00012734b5d8ce10fe0000939a5ada57087f00004982d2b633843f800024c04e7695c21fc0001242b4ad8ce10fe0000921139da57087f00004842d2b633843f800024204e7695c21fc00011ffb4ad8ce10fe00008f7da57087ce7f000047bed2b633f83fc00023df695b19fc1fde0011efb4ad8cfe0fec0008f7da56c67f07f500047bed2b633f3bf800023df695b19f39fc00011efb4ad8cf5afe00008f7da56c67087f800047bed2b633843f800023df695b19c01fc00011efb4ad8cdeffe00008f7da56c06c67f000047bed2b003633f800023df6957dfb19fc00011efb40b4ad8cfe00008f7d005a56c67f000047be422d2b633f800023de96bb19c21fc00011ef4b5b4ad8cfe00008f7939da57087f000047bc9ced2b633f800023c1695b19c21fc00011e01efb4ad8cfe0,
0xc005a56c67087f00005bded2b633843f80002bff695b19c21fc00014bfb4ad8ce10fe0000a5aec67087f07fa80052d7633843f83fc000296bb19c21fc1fd80014b5d8ce10fe0fea000a5aec67087e77f000052d7633843e73f8000296bb19c21eb5fc00014b5d8ce10eb5fe0000a5aec67007087f000052d76336f7843f8000296bb01b19c21fc00014b5c00d8ce10fe0000a5ada57087ce7f000052d6d2b633843fc000296b695b19c21fc00014b5b40d8ce10fe0000a5ad006c67087f000052d6423633843f80002941695b19c21fc00014a04b5d8ce10fe0000a425a56c67087f000052112d7633843f80002821695b19c21fc00014104b5d8ce10fe00009ffda56c67087f000049fed2b633843f800024e7695c21fc1fe6001273b4ae10fe0ff0000939da57087f07f600049ced2b843f83fa80024e7695c21f9dfc0001273b4ae10f9cfe0000939da57087ad7f000049ced2b8439cff800024e7695c01c21fc0001273b4ad8ce10ff0,
0xda56c07087ce7f00006d2b603633843fc0003695b01b19c21fd8001b4ad80d8ce10fe0000da56846c67087f00006d2b003843e73f80003695801b19f39fc0001b4ac00d8ce10ff0000da56006c67087f00006d2afbf633843f800036956f7b19c21fc0001b4ab5fd8ce10fe0000da46c67087f07f60006d22d2b633843f80003681b19c21fc1fd4001b40d8ce10f5afe0000da05a57087ce7f00006d02d2b633843fc0003681695b19c21fd4001b40b4ad8ce10fe0000da05a56c06c67080006c22d2b843e73f80003611695b19c21fc0001a00d8ce10f5afe0000d005a57087ce7f00006802d2b843e33f80003401695b19eb5fc0001a00b4ad8ce10ff0000d005a56c67087f00006423633843f3bf80003211b19c21eb5fc0001908b4ae10fe0fec000c845a57087e77f00006422d2b843e73f80003211695b19e31fc0001908b4ad8ce10ff0000c845a56c67087f40006422d2b633843f80003211681b19c21fc0001900b4ad8ce10fe0,
0xda56c67087f07fa8006d2b633843f83fcc003695b19c21fc1fe0001b4ad8ce10fe0fef000da56c67087f07f70006d2b633843f83fb0003695b19c21fc1fd4001b4ad8ce10fe0fe8000da56c67087ef7f00006d2b633843f3bfc0003695b19c21f9dfc0001b4ad8ce10fccfe0000da56c67087e57f00006d2b633843f03f80003695b19c21f81f9c001b4ad8ce10f9cff0000da56c67087ce7f00006d2b633843e43f80003695b19c21f19fc0001b4ad8ce10f80fe0000da56c67087ad7f80006d2b633843d6bf80003695b19c21ea1fc0001b4ad8ce10f4afe0000da56c67087a07f00006d2b633843c63f80003695b19c21d6bfc0001b4ad8ce10e73fe0000da56c670870fff00006d2b633803f83fc0003695b19c01f39fc0001b4ad8ce00f5afe0000da56c67007087f80006d2b633803843f80003695b19bdfc21fc0001b4ad8cdbde10fe0000da56c66cff087f00006d2b623633843f80003695b01c21fc1fd8001b4ad80e10fcefe0,
0x80fda56c67087f07f5407ed2b633843f3bf8203f695b19c21f39fc101fb4ad8ce10f5afe080fda56c670870fff0407ed2b633803843f8203f695b19b3fc21fc101fb4ad80d8ce10fe080fda56006c67087f0407ed2ad7f633843f8203f681695b19c21fc101fa00b4ad8ce10fe080fc845a56c67087f0407d2d6d2b633843f8203e4e7695b19c21fc101f1efb4ad8ce10fe080ada56c67087f07f5404ed2b633843f83fb202003f695b19c21fc100fb4ad8ce10fe0ff080600fda56c67087f0402807ed2b633843f80003695c21f39fc1ff8001b4ae10f9cfe0ff0000da57087ce7f07f60006d2b843e73f83fa8003695c21f39fbdfc0001b4ae10f9cfcefe0000da57087c07ce7f00006d2b843d6be73f80003695c01c21f39fc0001b4ae00e10f8cfe0000da56c67ad7ce7f00006d2b633843fc3ff0003695b19c21fe1ff4001b4ad8ce10fecff0000da56c67087f57f80006d2b633843fabfb0003695b19c21fc1ff8001b4ad8ce10fe0ffa,
0x939da56c67087ce7f049ced2b633843d6bf824e7695b19c21ce7fc1273b4ad8ce00e10fe0939da56c06c67087f049ced2b003633843f824e76956f7b19c21fc1273b40b4ad8ce10fe0939d005a56c67087f049ce422d2b633843f824e696b695b19c21fc1260273b4ad8ce10fe0921139da56c67087f048409ced2b633843f823ff695b19c01c21fc11efb4ad8ce10fe0ff08f7da56c67087f07f7c7bed2b633843f83fb23df695b19c21fc1fd51efb4ad8ce10fcefe08f7da56c67087ce7f047bed2b633843d6bf823df695b19c01c21fc11efb4ad8cdefe10fe08f7da56c06c67087f047bed2b003633843f823df6957dfb19c21fc11efb40b4ad8ce10fe08f7d005a56c67087f047be422d2b633843f823de96b695b19c21fc11ef273b4ad8ce10fe08f00f7da56c67087f046307bed2b633843f822943df695b19c21fc10a5b4ad8ce10f5afe0831da56c67087ce7f040c6d2b633843f3bf8203f695b19c21fc1fe101fb4ad8ce10fe0fec,
0xc845a56c670878c7f06422d2b633803843f83211695b01b19c21fc1908b4ac00d8ce10fe0c845a05a56c67087f06422802d2b633843f83201695b01b19c21fc1900b40b4ad8ce10fe0c804845a56c67087f06002d2b003633843f83001401695b19c21fc1800908b4ad8ce10fe0b7bc845a56c67087f057fe802d2b633843f8297f681695b19c21fc14b5b4ad8ce10fe0ff5a5ada56c67087f07f852d6d2b633843f83fb296b695b19c21fc1fd54b5b4ad8ce10fcefe0a5ada56c67087ce7f052d6d2b633843d6bf8296b695b19c21d6bfc14b5b4ad8ce00e10fe0a5ada56c66def087f052d6d2b603633843f8296b695801b19c21fc14b5b40b4ad8ce10fe0a5ad005a56c67087f052d6422d2b633843f8294096b695b19c21fc14844b5b4ad8ce10fe0a0825ada56c67087f04ffed2b003633843f824ff695b01b19c21fc1273b4ad8ce10fe0ff3939da56c67087f07f849ced2b633843f83fb24e7695b19c21fc1fd5273b4ad8ce10fcefe0,
0xda56006c67087f07f86d2b003633843f83fb3695801b19c21fc1fd5b4ac00d8ce10fcefe0da56006c67087ce7f06d2b003633843d6bf83695801b19c21e95fc1b4ac00d8ce00e10fe0da56006c06c67087f06d22d2b633843f83fb3681695b19c21fc1fe1b40b4ad8ce10fe0fecda05a56c67087f07f56d02d2b633843f3bf83681695b19c21f99fc1b40b4ad8ce10f9cfe0da05a56c67087ad7f06d02d2b633843d43f83681695b19c01c21fc1b40b4ad80d8ce10fe0da05a56006c67087f06c22d2b633843e73f83401695b19c21fc1fe1a00b4ad8ce10fe0fecd005a56c67087f07f56802d2b633843f3bf83401695b19c21f39fc1a00b4ad8ce10f8cfe0d005a56c67087ad7f06802d2b633803843f83401695b01b19c21fc1a00b4ac00d8ce10fe0d005a05a56c67087f06422d2b633843f83fc3211695b19c21fc1fd9908b4ad8ce10fe0feac845a56c67087f07f46422d2b633843f3bf83211695b19c21f39fc1908b4ad8ce10f5afe0,
0xda56c67087e77f07f86d2b633843f3bf83fbb695b19c21f9dfc1fd9b4ad8ce10fcefe0feada56c67087e77ef7f06d2b633843f03f3bf83695b19c21f39fc1ff9b4ad8ce10f9cfe0ff0da56c67087ce7f07f66d2b633843e73f83fab695b19c21f39fbdfc1b4ad8ce10f9cfcefe0da56c67087c07ce7f06d2b633843d6bf83feb695b19c21eb5fc1fe1b4ad8ce10f5afe0fecda56c67087ad7f07f56d2b633843d6bf7bf83695b19c21eb5f9dfc1b4ad8ce10f5af9cfe0da56c67087a07ad7f06d2b633803843f83fc3695b19c01c21fc1fd9b4ad8ce00e10fe0feada56c67007087e77f06d2b633803843e73f83695b19c01c21f19fc1b4ad8ce00e10f5afe0da56c67007087a57f06d2b623633843f83fab695b01b19c21fc1fe1b4ad80d8ce10fe0fecda56c06c67087f07f56d2b603633843f3bf83695b01b19c21f95fc1b4ad80d8ce10f9cfe0da56c06c67087c87f06d2b603633843d6bf83695b01b19c01c21fc1b4ad08d8ce10f5afe0,
0x1b4ad8ce10fe0ff0ffcda56c67087f07f87fd6d2b633843f83fb3ff3695b19c21fc1fd9fe1b4ad8ce10fe0fecfeeda56c67087f07f57fd6d2b633843f83fabfc3695b19c21fc1fd5fddb4ad8ce10fe0feafec]

def hashP6 : List Nat := [0xc1053428811007f80e404200f002800033c00000000003301a300000000000000c680b40501a405a00000000000ba800000012b000038800000002186a80000000000000000000099800000000006d8000000000000000003a00000003e81640000558000000000,
0x2f0654290193070012c36c1ad00000000000000d100003420000000000000000000000002c00000000001300000bf800000019609306300000000da05841ae11a000000001c0000cb800026a1b90068000230000000000000000004800000001bd00002f40001b7,
0x55400019f00003441c219003b800000010807e05580000000000000188000000000025e0ac0d28000000000000000000011e000000000009900003d00000000000000000000000000000000000000000000000000000000000000000000000000000000001a8,
0x184000000000061c00e000000000000010a00003cc0000000d9056c28614107900f035e00000004f80b8000000000006207000003400ac0930000540000000000000000000000002f014416f05682cc0000d9050000000007f01e805402808c03581d0000000,
0x64826c00000003a800010209c0000000146000000000015e05301bc1ba1b80d385ac09a15d032800000000000000000000f500003b40440000000000002000022000000015100005b400000000002d40000f7000000000000000000000000000a480000be12c,
0x254000000000000000000000000000000000000000000000034800029c00000000000000000000000000125000069818417e04f01e81040000c402dc11c04700004801ec0ca04300100da000000000000017b0b8859814a09d0b102e0000000033800007e000,
0x3400e7000000018e0c300000001c80d8000000000000000001a80000620000000000000000037c358000000000000008a0000000228000000023400010d02d000000000001200000000c600482bc000080000016400017000f80000000000ae0000000066,
0x36019a077800c0000340c3052c0e200603d859c000185000000006c000000039820012405d805c05600000000000000ec000000000000003e80002ee157074800025200c0000000000000000021000000006f06f80000bf084854c0000000080000000000,
0x2a40c000005b000004c0000ac041408a00006d03480600c1074000000000006000782fa00000002e8000000000070400008f000046c0000000c0800000000004481300000e300002c40a60370b003140001940ad059014818b000000005c000000000033205d,
0x4c407600000004a00001ab09800480001c002c03c0070000049000000000000000080e600000001e400002900000002d019d000000000013f00000000001ae0000000000000000022006600000000000000000da835019e04e00c800000000000000e82ec0fe,
0x8583b833609c00000002c6107000000037401108881241d603e06a80001a600000001d40e404800001d80d814a000000000000009681b809412a02a00000000000000000000000000000000007c0000250000000000000000000000000000000000000000000000,
0x160000c785e8122064045816c08c000005000000000000000000ae17909a026c00000000000000000f80000000000000054050800016e07d80000000000b500000000000d8849c000000000000000019c00000002760dc00000000000000000000000000,
0xb600002f80d60b480000000550a9060c0300000c4800022a0000b28470000000000000000000000000000a0000000000000000000000000001730408000232000000000029800000004f42e80000000000172051000000000008700000000000a30000000000137,
0x244013000029c0001b304f84c821e0a101600200000000000000218113000000009e000000000000000000000000000fd0c2053c2720f90118268000172000000000000006682c015c0000000458000000000000037e000000000000008300003c4280097,
0xd480000001bc00000a800002f066000000015f0a284e8034000072800000000004b00000000be00001f80000000830564000000055009c064000000045c000000000000000017808f82142060cb087010400000000000000000000a380000000c80000000246000,
0x6c04000000006440d000000003240800000c700d425c10103c0000278000000000000000000000000000000c000000000ce02906ec00011d00000000000000000000000063000055000018a000048422401c0820108000000000000004a000]

def dataP7 : List Nat := [0x6d2b633843f83fc0003695b19c21fc1fd8001b4ad8ce10fe0fea000da56c67087e77f00006d2b633843e73f80003695b19c21eb5fc0001b4ad8ce00e10fe0000da56c06c67087f00006d2b003633843f80003681695b19c21fc0001a00b4ad8ce10fe0000c845a56c67087f000052d6d2b633843f800024e7695b19c21fc00011efb4ad8ce10fe000080fda56c67087f00000006d2b843e73f80000003695b19c21fe0000001b4ad8ce10fe0000000a5aec67087f000000049ced2b843f800000023df695b19fc000000101fb4ad8ce10]

def hashP7 : List Nat := [0x5c0000000098054000000000800c000000000000000000000b000002800f005001800000d000000000000000000000000000000000000000003800000000b0000000004000000000000001200800380000000000000000005008802000800c0000000012000]

def dataP8 : List Nat := [0x1b4ad8ce10fe0]

def hashP8 : List Nat := [0x1]

def decP : List Nat := [0x777777770000ffff07f666666660000f0ff073555555550000ffff06f444444440000f0ff063444444440000f00006044444444000000f0042333333330000ffff03f333333330000f00f035222222220000f0ff033222222220000f00f031111111110000ffff02f000000000000f00f021000000000000f0000203333333300000fff01f3333333300000ff001e3333333300000f0001c2222222200000ff001a33333333000000ff017333333330000000f01522222222000000ff013222222220000000f01122222222000000000101111111100000fff00f1111111100000ff000e1111111100000f0000c0000000000000ff000a0000000000000f0000811111111000000ff007111111110000000f005111111110000000000400000000000000ff00300000000000000f0002,
0x444444440f000000240333333330f000fff21f222222220f000000210000000000f0000002007777777700ffffff1ff6666666600fff0001f05555555500ffffff1ef5555555500ffff001ec4444444400fffff01ea4444444400ffff001e85555555500fff00f1e54444444400fff0ff1e34444444400fff00f1e14444444400fff0001e05555555500ff0ff01ce4444444400ff00001c03333333300ff0f0019c1111111100ff0f0018c0000000000ff00001804444444400f00ff014a4444444400f000001400000000000f00f0010855555555000fffff0ef55555555000ff0ff0e744444444000ff0ff0e344444444000ff0000e033333333000fffff0bf33333333000ff00f0b511111111000fffff0af11111111000ff00f0a500000000000ff0000a011111111000f0000084,
0x99999999000ff00f4a599999999000ff0004a488888888000ff0004a0bbbbbbbb000f000049499999999000f0f0048c99999999000f000048488888888000f0000480bbbbbbbb00000fff41faaaaaaaa000000004108888888800000000400777777770fffffff3ff666666660ffff0003f0444444440ffff0003e0333333330fff0f0039c444444440ff00ff034a777777770f0ff0ff2f7444444440f0ff0002e0777777770f00ffff27f666666660f00ffff27b777777770f00f0ff277666666660f00f0ff273666666660f00f00f271666666660f00f000270555555550f00ff0026c444444440f00f0ff263444444440f00f0f0262444444440f00f000260666666660f0000ff253666666660f0000f0252555555550f000ff024e444444440f000ff024a444444440f0000f0242,
0xf0f00ff090a00000000f0f00f0090811111111f0f0000090400000000f0f0000090033333333f0000fff81f00000000f0000000800ffffffff0fffffff7ffcccccccc0ffff0007e0ffffffff0f0fffff6ffffffffff0f0ff0ff6f7eeeeeeee0f0ff0ff6f3eeeeeeee0f0ff0006f0dddddddd0f0ff0006e4cccccccc0f0ff0006e0dddddddd0f0f00f06c6bbbbbbbb0f0ff00f6b5eeeeeeee0f00f0ff673aaaaaaaa0f000000610ffffffff00ffffff5ffeeeeeeee00fff0005f0cccccccc00fff0005e0bbbbbbbb00ff0f0059c9999999900ff0f0058ceeeeeeee00f00ff055affffffff000ff0ff4f7cccccccc000ff0004e0bbbbbbbb000fffff4bfbbbbbbbb000ff0ff4b7bbbbbbbb000ff00f4b5bbbbbbbb000ff0004b4aaaaaaaa000ff0004b088888888000ffff04aa,
0x55555555fff00f00b4c44444444fff00fffb4b44444444fff00ff0b4a44444444fff00f00b4844444444fff000f0b4244444444fff00000b4033333333fff00fffb1f33333333fff00f00b1c00000000fff00f00b0800000000fff00000b0011111111ff0ff00faa566666666ff00f0ffa7344444444ff00f0ffa6344444444ff000ff0a4a44444444ff0000f0a4233333333ff000fffa1f22222222ff000000a1011111111ff000fffa0f00000000ff000ff0a0a00000000ff000000a0055555555f0ffffff9ef44444444f0ffff009e844444444f0fff0009e011111111f0ff0f0098c44444444f0f00ff094a44444444f0f00f0094822222222f0f0ff0f93933333333f0f00fff91f22222222f0f00fff91b11111111f0f00fff90f11111111f0f00ff090e11111111f0f00f0090c,
0x99999999f0f00f00d0c88888888f0f00f00d0888888888f0f00000d00bbbbbbbbf00ff00fcb599999999f00f0000c84ccccccccf000f0ffc63bbbbbbbbf0000fffc1faaaaaaaaf0000000c1099999999f0000fffc0f99999999f0000f00c0c88888888f0000000c0077777777ffffffffbff55555555ffffffffbef44444444fffffff0bea44444444ffffff00be844444444fffff000be055555555ffff0ff0bce44444444ffff0ff0bca44444444ffff0000bc011111111ffff0f00b8c77777777fff0ffffb7f66666666fff0ffffb7b66666666fff0f0ffb7344444444fff0ffffb6b44444444fff0fff0b6a44444444fff0f000b6077777777fff00fffb5f66666666fff00fffb5b66666666fff00ff0b5a77777777fff0000fb5555555555fff00fffb4f55555555fff00ff0b4e,
0xaaaaaaaaff0000f0e12aaaaaaaaff000000e1099999999ff000fffe0f99999999ff000ff0e0e88888888ff000000e00fffffffff0ffffffdffddddddddf0ffffffdefddddddddf0ffff00decccccccccf0fff000de0ddddddddf0ff0ff0dceccccccccf0ff0000dc0bbbbbbbbf0ffffffdbfbbbbbbbbf0ffff0fdbdbbbbbbbbf0ffff00dbcbbbbbbbbf0fff00fdb5aaaaaaaaf0fff00fdb199999999f0ffff0fdad99999999f0ffff00dac88888888f0fff000da0bbbbbbbbf0ff0fffd9fbbbbbbbbf0ff0ff0d9ebbbbbbbbf0ff0f0fd9dbbbbbbbbf0ff0f00d9caaaaaaaaf0ff00ffd9399999999f0ff0fffd8f99999999f0ff0ff0d8e99999999f0ff0f00d8c88888888f0ff0ff0d8a88888888f0ff0f00d8899999999f0ff0000d8488888888f0ff0000d80bbbbbbbbf0f00fffd1f,
0xaaaaaaaafff00ff0f1aaaaaaaaafff00f00f18bbbbbbbbfff00000f14aaaaaaaafff00000f1088888888fff00f00f0888888888fff00000f00ffffffffff0ff0ffef7eeeeeeeeff0ff000ef0ccccccccff0ff000ee0bbbbbbbbff0fffffebfbbbbbbbbff0ff00feb5aaaaaaaaff0ff000eb088888888ff0ff000ea0bbbbbbbbff0f0000e94ffffffffff00ffffe7feeeeeeeeff00f0ffe73eeeeeeeeff00f000e70ccccccccff00f0ffe63ccccccccff00f000e60eeeeeeeeff0000f0e52bbbbbbbbff00ffffe3faaaaaaaaff00f00fe31aaaaaaaaff00f000e30bbbbbbbbff000fffe1fbbbbbbbbff000ff0e1ebbbbbbbbff000f00e1caaaaaaaaff000ff0e1aaaaaaaaaff000f00e18bbbbbbbbff0000ffe17bbbbbbbbff00000fe15bbbbbbbbff000000e14aaaaaaaaff0000ffe13,
0xffffffffffff0f00fdceeeeeeeeffff0ff0fdaeeeeeeeeffff0000fd0ddddddddffff0ff0fceddddddddffff0f00fccccccccccffff0ff0fcaccccccccffff0f00fc8ccccccccffff0000fc0bbbbbbbbffffff0ffbdbbbbbbbbffffff00fbc99999999ffffff00facbbbbbbbbffff0ffff9fbbbbbbbbffff0ff0f9ebbbbbbbbffff0f00f9caaaaaaaaffff0f00f98bbbbbbbbffff0000f94aaaaaaaaffff0000f9099999999ffff0ff0f8e99999999ffff0f00f8c88888888ffff0f00f8888888888ffff0000f80eeeeeeeefff0fffff7bfffffffffff00ffff5feeeeeeeefff00ff0f5aeeeeeeeefff00f00f58eeeeeeeefff00000f50ccccccccfff00ff0f4accccccccfff00f00f48ccccccccfff00000f40bbbbbbbbfff00ffff1fbbbbbbbbfff00ff0f1ebbbbbbbbfff00f00f1c,
0xfffffffffffffff0ffeffffffffffffff0fffdffffffffffffff00ffceeeeeeeeffffffffffbeeeeeeeefffffff0ffaeeeeeeeeffffff00ff8fffffffffffff0ffff7fffffffffffff00fff5eeeeeeeefffff0ffff3eeeeeeeefffff00fff1eeeeeeeefffff000ff0ddddddddfffffffffefddddddddfffffff0feeddddddddffffff00fecccccccccfffffff0feaccccccccffffff00fe8ddddddddfffff00ffe5ddddddddfffff000fe4ccccccccfffff0fffe3ccccccccfffff0f0fe2ccccccccfffff00ffe1ccccccccfffff000fe0ffffffffffff0ffffdfffffffffffff0ff0fde]

def Parent : Certificate :=
  ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], 1108, [2890, 3468, 3600, 4064], [(0, 2), (0, 4), (0, 6), (0, 10), (1, 2), (1, 4), (1, 6), (1, 10), (3, 2), (3, 4), (3, 6), (3, 10), (5, 2), (5, 4), (5, 6), (5, 10), (7, 2), (7, 4), (7, 6), (7, 10), (8, 2), (8, 4), (8, 6), (8, 10), (9, 2), (9, 4), (9, 6), (9, 10), (11, 2), (11, 4), (11, 6), (11, 10)], [0, 0, 5, 100, 1336, 2249, 449, 23, 1],
    [dataP0, dataP1, dataP2, dataP3, dataP4, dataP5, dataP6, dataP7, dataP8], 73, 12, 4095, true, [1, 1, 16, 256, 4096, 8192, 1024, 64, 2], [hashP0, hashP1, hashP2, hashP3, hashP4, hashP5, hashP6, hashP7, hashP8],
    12, 32, 312, decP⟩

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

theorem cachedOK (i : Nat) (hi : i < Parent.cacheCount) : cacheTest Parent i = true :=
  (range_split (range_split (range_split (range_split cacheCheck0 cacheCheck24) (range_split cacheCheck48 cacheCheck72)) (range_split (range_split cacheCheck96 cacheCheck120) (range_split cacheCheck144 cacheCheck168))) (range_split (range_split (range_split cacheCheck192 cacheCheck216) (range_split cacheCheck240 cacheCheck264)) cacheCheck288)) i (Nat.zero_le i) hi

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked2_0 : ∀ j, 0 ≤ j → j < 5 → testState Parent emptyCut 2 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 2) 5 0 = true)

theorem level2 : ∀ j, 0 ≤ j → j < 5 → testState Parent emptyCut 2 j = true := checked2_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked3_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 3) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked3_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 3) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked3_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 3) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked3_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 3) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked3_96 : ∀ j, 96 ≤ j → j < 100 → testState Parent emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 3) 4 96 = true)

theorem level3 : ∀ j, 0 ≤ j → j < 100 → testState Parent emptyCut 3 j = true := (range_split (range_split (range_split checked3_0 checked3_24) (range_split checked3_48 checked3_72)) checked3_96)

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

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_360 : ∀ j, 360 ≤ j → j < 384 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_384 : ∀ j, 384 ≤ j → j < 408 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_408 : ∀ j, 408 ≤ j → j < 432 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 408 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_432 : ∀ j, 432 ≤ j → j < 456 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 432 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_456 : ∀ j, 456 ≤ j → j < 480 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 456 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_480 : ∀ j, 480 ≤ j → j < 504 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 480 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_504 : ∀ j, 504 ≤ j → j < 528 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 504 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_528 : ∀ j, 528 ≤ j → j < 552 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 528 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_552 : ∀ j, 552 ≤ j → j < 576 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 552 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_576 : ∀ j, 576 ≤ j → j < 600 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 576 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_600 : ∀ j, 600 ≤ j → j < 624 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 600 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_624 : ∀ j, 624 ≤ j → j < 648 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 624 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_648 : ∀ j, 648 ≤ j → j < 672 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 648 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_672 : ∀ j, 672 ≤ j → j < 696 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 672 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_696 : ∀ j, 696 ≤ j → j < 720 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 696 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_720 : ∀ j, 720 ≤ j → j < 744 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 720 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_744 : ∀ j, 744 ≤ j → j < 768 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 744 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_768 : ∀ j, 768 ≤ j → j < 792 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 768 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_792 : ∀ j, 792 ≤ j → j < 816 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 792 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_816 : ∀ j, 816 ≤ j → j < 840 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 816 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_840 : ∀ j, 840 ≤ j → j < 864 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 840 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_864 : ∀ j, 864 ≤ j → j < 888 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 864 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_888 : ∀ j, 888 ≤ j → j < 912 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 888 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_912 : ∀ j, 912 ≤ j → j < 936 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 912 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_936 : ∀ j, 936 ≤ j → j < 960 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 936 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_960 : ∀ j, 960 ≤ j → j < 984 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 960 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_984 : ∀ j, 984 ≤ j → j < 1008 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 984 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1008 : ∀ j, 1008 ≤ j → j < 1032 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1008 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1032 : ∀ j, 1032 ≤ j → j < 1056 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1032 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1056 : ∀ j, 1056 ≤ j → j < 1080 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1056 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1080 : ∀ j, 1080 ≤ j → j < 1104 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1080 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1104 : ∀ j, 1104 ≤ j → j < 1128 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1104 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1128 : ∀ j, 1128 ≤ j → j < 1152 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1128 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1152 : ∀ j, 1152 ≤ j → j < 1176 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1152 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1176 : ∀ j, 1176 ≤ j → j < 1200 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1176 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1200 : ∀ j, 1200 ≤ j → j < 1224 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1200 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1224 : ∀ j, 1224 ≤ j → j < 1248 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1224 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1248 : ∀ j, 1248 ≤ j → j < 1272 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1248 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1272 : ∀ j, 1272 ≤ j → j < 1296 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1272 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1296 : ∀ j, 1296 ≤ j → j < 1320 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 1296 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_1320 : ∀ j, 1320 ≤ j → j < 1336 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 16 1320 = true)

theorem level4 : ∀ j, 0 ≤ j → j < 1336 → testState Parent emptyCut 4 j = true := (range_split (range_split (range_split (range_split (range_split (range_split checked4_0 checked4_24) (range_split checked4_48 checked4_72)) (range_split (range_split checked4_96 checked4_120) (range_split checked4_144 checked4_168))) (range_split (range_split (range_split checked4_192 checked4_216) (range_split checked4_240 checked4_264)) (range_split (range_split checked4_288 checked4_312) (range_split checked4_336 checked4_360)))) (range_split (range_split (range_split (range_split checked4_384 checked4_408) (range_split checked4_432 checked4_456)) (range_split (range_split checked4_480 checked4_504) (range_split checked4_528 checked4_552))) (range_split (range_split (range_split checked4_576 checked4_600) (range_split checked4_624 checked4_648)) (range_split (range_split checked4_672 checked4_696) (range_split checked4_720 checked4_744))))) (range_split (range_split (range_split (range_split (range_split checked4_768 checked4_792) (range_split checked4_816 checked4_840)) (range_split (range_split checked4_864 checked4_888) (range_split checked4_912 checked4_936))) (range_split (range_split (range_split checked4_960 checked4_984) (range_split checked4_1008 checked4_1032)) (range_split (range_split checked4_1056 checked4_1080) (range_split checked4_1104 checked4_1128)))) (range_split (range_split (range_split checked4_1152 checked4_1176) (range_split checked4_1200 checked4_1224)) (range_split (range_split checked4_1248 checked4_1272) (range_split checked4_1296 checked4_1320)))))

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
theorem checked5_1056 : ∀ j, 1056 ≤ j → j < 1080 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1056 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1080 : ∀ j, 1080 ≤ j → j < 1104 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1080 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1104 : ∀ j, 1104 ≤ j → j < 1128 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1104 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1128 : ∀ j, 1128 ≤ j → j < 1152 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1128 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1152 : ∀ j, 1152 ≤ j → j < 1176 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1152 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1176 : ∀ j, 1176 ≤ j → j < 1200 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1176 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1200 : ∀ j, 1200 ≤ j → j < 1224 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1200 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1224 : ∀ j, 1224 ≤ j → j < 1248 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1224 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1248 : ∀ j, 1248 ≤ j → j < 1272 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1248 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1272 : ∀ j, 1272 ≤ j → j < 1296 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1272 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1296 : ∀ j, 1296 ≤ j → j < 1320 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1296 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1320 : ∀ j, 1320 ≤ j → j < 1344 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1320 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1344 : ∀ j, 1344 ≤ j → j < 1368 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1344 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1368 : ∀ j, 1368 ≤ j → j < 1392 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1368 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1392 : ∀ j, 1392 ≤ j → j < 1416 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1392 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1416 : ∀ j, 1416 ≤ j → j < 1440 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1416 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1440 : ∀ j, 1440 ≤ j → j < 1464 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1440 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1464 : ∀ j, 1464 ≤ j → j < 1488 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1464 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1488 : ∀ j, 1488 ≤ j → j < 1512 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1488 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1512 : ∀ j, 1512 ≤ j → j < 1536 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1512 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1536 : ∀ j, 1536 ≤ j → j < 1560 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1536 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1560 : ∀ j, 1560 ≤ j → j < 1584 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1560 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1584 : ∀ j, 1584 ≤ j → j < 1608 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1584 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1608 : ∀ j, 1608 ≤ j → j < 1632 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1608 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1632 : ∀ j, 1632 ≤ j → j < 1656 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1632 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1656 : ∀ j, 1656 ≤ j → j < 1680 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1656 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1680 : ∀ j, 1680 ≤ j → j < 1704 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1680 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1704 : ∀ j, 1704 ≤ j → j < 1728 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1704 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1728 : ∀ j, 1728 ≤ j → j < 1752 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1728 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1752 : ∀ j, 1752 ≤ j → j < 1776 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1752 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1776 : ∀ j, 1776 ≤ j → j < 1800 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1776 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1800 : ∀ j, 1800 ≤ j → j < 1824 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1800 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1824 : ∀ j, 1824 ≤ j → j < 1848 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1824 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1848 : ∀ j, 1848 ≤ j → j < 1872 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1848 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1872 : ∀ j, 1872 ≤ j → j < 1896 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1872 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1896 : ∀ j, 1896 ≤ j → j < 1920 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1896 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1920 : ∀ j, 1920 ≤ j → j < 1944 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1920 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1944 : ∀ j, 1944 ≤ j → j < 1968 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1944 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1968 : ∀ j, 1968 ≤ j → j < 1992 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1968 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1992 : ∀ j, 1992 ≤ j → j < 2016 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1992 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_2016 : ∀ j, 2016 ≤ j → j < 2040 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 2016 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_2040 : ∀ j, 2040 ≤ j → j < 2064 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 2040 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_2064 : ∀ j, 2064 ≤ j → j < 2088 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 2064 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_2088 : ∀ j, 2088 ≤ j → j < 2112 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 2088 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_2112 : ∀ j, 2112 ≤ j → j < 2136 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 2112 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_2136 : ∀ j, 2136 ≤ j → j < 2160 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 2136 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_2160 : ∀ j, 2160 ≤ j → j < 2184 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 2160 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_2184 : ∀ j, 2184 ≤ j → j < 2208 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 2184 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_2208 : ∀ j, 2208 ≤ j → j < 2232 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 2208 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_2232 : ∀ j, 2232 ≤ j → j < 2249 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 17 2232 = true)

theorem level5 : ∀ j, 0 ≤ j → j < 2249 → testState Parent emptyCut 5 j = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split checked5_0 checked5_24) (range_split checked5_48 checked5_72)) (range_split (range_split checked5_96 checked5_120) (range_split checked5_144 checked5_168))) (range_split (range_split (range_split checked5_192 checked5_216) (range_split checked5_240 checked5_264)) (range_split (range_split checked5_288 checked5_312) (range_split checked5_336 checked5_360)))) (range_split (range_split (range_split (range_split checked5_384 checked5_408) (range_split checked5_432 checked5_456)) (range_split (range_split checked5_480 checked5_504) (range_split checked5_528 checked5_552))) (range_split (range_split (range_split checked5_576 checked5_600) (range_split checked5_624 checked5_648)) (range_split (range_split checked5_672 checked5_696) (range_split checked5_720 checked5_744))))) (range_split (range_split (range_split (range_split (range_split checked5_768 checked5_792) (range_split checked5_816 checked5_840)) (range_split (range_split checked5_864 checked5_888) (range_split checked5_912 checked5_936))) (range_split (range_split (range_split checked5_960 checked5_984) (range_split checked5_1008 checked5_1032)) (range_split (range_split checked5_1056 checked5_1080) (range_split checked5_1104 checked5_1128)))) (range_split (range_split (range_split (range_split checked5_1152 checked5_1176) (range_split checked5_1200 checked5_1224)) (range_split (range_split checked5_1248 checked5_1272) (range_split checked5_1296 checked5_1320))) (range_split (range_split (range_split checked5_1344 checked5_1368) (range_split checked5_1392 checked5_1416)) (range_split (range_split checked5_1440 checked5_1464) (range_split checked5_1488 checked5_1512)))))) (range_split (range_split (range_split (range_split (range_split checked5_1536 checked5_1560) (range_split checked5_1584 checked5_1608)) (range_split (range_split checked5_1632 checked5_1656) (range_split checked5_1680 checked5_1704))) (range_split (range_split (range_split checked5_1728 checked5_1752) (range_split checked5_1776 checked5_1800)) (range_split (range_split checked5_1824 checked5_1848) (range_split checked5_1872 checked5_1896)))) (range_split (range_split (range_split (range_split checked5_1920 checked5_1944) (range_split checked5_1968 checked5_1992)) (range_split (range_split checked5_2016 checked5_2040) (range_split checked5_2064 checked5_2088))) (range_split (range_split (range_split checked5_2112 checked5_2136) (range_split checked5_2160 checked5_2184)) (range_split checked5_2208 checked5_2232)))))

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
theorem checked6_432 : ∀ j, 432 ≤ j → j < 449 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 17 432 = true)

theorem level6 : ∀ j, 0 ≤ j → j < 449 → testState Parent emptyCut 6 j = true := (range_split (range_split (range_split (range_split (range_split checked6_0 checked6_24) (range_split checked6_48 checked6_72)) (range_split (range_split checked6_96 checked6_120) (range_split checked6_144 checked6_168))) (range_split (range_split (range_split checked6_192 checked6_216) (range_split checked6_240 checked6_264)) (range_split (range_split checked6_288 checked6_312) (range_split checked6_336 checked6_360)))) (range_split (range_split checked6_384 checked6_408) checked6_432))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_0 : ∀ j, 0 ≤ j → j < 23 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 23 0 = true)

theorem level7 : ∀ j, 0 ≤ j → j < 23 → testState Parent emptyCut 7 j = true := checked7_0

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

  · exact fun i hi => level2 i (Nat.zero_le i) hi

  · exact fun i hi => level3 i (Nat.zero_le i) hi

  · exact fun i hi => level4 i (Nat.zero_le i) hi

  · exact fun i hi => level5 i (Nat.zero_le i) hi

  · exact fun i hi => level6 i (Nat.zero_le i) hi

  · exact fun i hi => level7 i (Nat.zero_le i) hi

  · exact fun i hi => level8 i (Nat.zero_le i) hi

theorem low : Lower (dom Parent) Parent.roots Parent.target 9 :=
  verifiedLower (C := Parent) (cut := emptyCut) (cap := 8) (start := 3)
    (by decide) (by decide +kernel) (by simp [emptyCut])
    cachedOK allP (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide)

def sampleRows : List Nat := [0, 1, 2, 3, 4, 8, 9, 10, 11, 13, 14, 15]
def domain : Nat := dom Parent
def roots : List Nat := Parent.roots

def pt4 (r : Nat) : Fin 4 → Bool := fun i => (sampleRows.getD r 0).testBit i.val
theorem roots_bits : ∀ r : Fin 12, roots.map (·.testBit r.val) = List.ofFn (pt4 r.val) := by decide +kernel
theorem domain_lt : ∀ r : Fin 12, domain.testBit r.val = true := by decide +kernel
theorem lower_to_circuit4 (f : (Fin 4 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 12, T.testBit r.val = f (pt4 r.val))
    (hncT : ¬ IsConst domain T)
    (hlow : Lower domain roots T lb) :
    ∀ t : ℕ, HasCircuitSize 4 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots, Avail mask256 roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots hfan 0 roots roots rfl hsup0
  set out := (execN C.gates roots).getD C.output 0
  have hout : out &&& domain = T &&& domain := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 12
    · rw [domain_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt4 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : domain.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : domain < 2 ^ 12 := by decide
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



def fn (x : Fin 4 → Bool) : Bool := (21076 : Nat).testBit (tableIndex x)
theorem target_ok : ∀ r : Fin 12, Parent.target.testBit r.val = fn (pt4 r.val) := by decide +kernel
theorem lower : ∀ t : Nat, HasCircuitSize 4 fn t → 9 ≤ t :=
  lower_to_circuit4 fn Parent.target 9 target_ok (by
    change ¬ (Parent.target &&& domain = 0 ∨ Parent.target &&& domain = domain)
    decide +kernel) low

end PEqualNP.Outside.V_meta_126420__k11.Data


namespace PEqualNP.Outside.V_meta_126420__k11.Rename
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

end PEqualNP.Outside.V_meta_126420__k11.Rename


namespace PEqualNP.Outside.V_meta_126420__k11.Cofactor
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

end PEqualNP.Outside.V_meta_126420__k11.Cofactor


namespace PEqualNP.Outside.V_meta_126420__k11

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def table : Nat := 0x5555008055555500

def fn (x : Fin 6 → Bool) : Bool := table.testBit (tableIndex x)

def circuit : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 12]⟩], 16⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 fn 11 :=
  ⟨circuit, by simp [circuit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_126420__k11
namespace PEqualNP.Outside.V_meta_126420__k11

open PEqualNP.MetaComplexity

def pi : Fin 6 → Fin 6 := ![0, 5, 4, 1, 2, 3]
def f6 (x : Fin 6 → Bool) : Bool := fn (x ∘ pi)
def f5 (x : Fin 5 → Bool) : Bool := f6 (Fin.snoc x true)
def f4 (x : Fin 4 → Bool) : Bool := f5 (Fin.snoc x true)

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

theorem baseEq : ∀ x : Fin 4 → Bool, f4 x = Data.fn x := by decide +kernel

theorem lo4 : ∀ t : Nat, HasCircuitSize 4 f4 t → 9 ≤ t := by
  rw [funext baseEq]
  exact Data.lower

theorem lo5 : ∀ t : Nat, HasCircuitSize 5 f5 t → 10 ≤ t :=
  lift f5 true ⟨pt 9, by decide⟩ ⟨pt 0, pt 2, by decide⟩ lo4

theorem lo6 : ∀ t : Nat, HasCircuitSize 6 f6 t → 11 ≤ t :=
  lift f6 true ⟨pt 25, by decide⟩ ⟨pt 0, pt 2, by decide⟩ lo5

theorem lower (t : Nat) (ht : HasCircuitSize 6 fn t) : 11 ≤ t :=
  lo6 t (Rename.preserves pi ht)

end PEqualNP.Outside.V_meta_126420__k11

theorem PEqualNP.Outside.V_meta_126420__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148821417431749888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148821417431749888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126420__k11.upper, PEqualNP.Outside.V_meta_126420__k11.lower⟩
