import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126504__k10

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

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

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
  let x := (w + seed) % 18446744073709551557
  (((x * x % 18446744073709551557 * x + w) % 18446744073709551557) >>> 16) &&& 4294967295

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 18446735275603276799
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(10, 0), (10, 2), (10, 3), (10, 6), (10, 8), (10, 9), (10, 12), (10, 27), (10, 34), (10, 40), (10, 42), (10, 46), (10, 58), (11, 2), (11, 8), (11, 31), (11, 42), (14, 6), (14, 7), (14, 12), (14, 13), (14, 42), (15, 3), (15, 9), (15, 27), (15, 31), (15, 47), (16, 0), (16, 2), (16, 8), (16, 12), (16, 48), (16, 49), (16, 50), (17, 1), (17, 48), (18, 58), (19, 7), (19, 27), (19, 51), (20, 4), (20, 36), (21, 7), (21, 53), (22, 6), (22, 7), (22, 52), (23, 27), (23, 31), (24, 0), (24, 8), (24, 12), (25, 27), (25, 49), (25, 57), (26, 8), (26, 27), (26, 31), (26, 48), (26, 50), (26, 58), (28, 60), (29, 13), (29, 27), (29, 31), (29, 57), (30, 27), (30, 31), (30, 62), (43, 27), (43, 35), (43, 39), (43, 41), (43, 42), (43, 45), (43, 46), (43, 47), (43, 51), (43, 57), (43, 58), (43, 59)]
def r1sG : List Nat := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 17, 17, 18, 19, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26, 26, 28, 29, 29, 29, 29, 30, 30, 30, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
def r2sG : List Nat := [0, 2, 3, 6, 8, 9, 12, 27, 34, 40, 42, 46, 58, 2, 8, 31, 42, 6, 7, 12, 13, 42, 3, 9, 27, 31, 47, 0, 2, 8, 12, 48, 49, 50, 1, 48, 58, 7, 27, 51, 4, 36, 7, 53, 6, 7, 52, 27, 31, 0, 8, 12, 27, 49, 57, 8, 27, 31, 48, 50, 58, 60, 13, 27, 31, 57, 27, 31, 62, 27, 35, 39, 41, 42, 45, 46, 47, 51, 57, 58, 59]
def mpG : Nat := 0x1ffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def WD : List Nat := [0xaaaaa0a0aaaaa0a0ffffffffffffccccffffcccc000000000000333300003333ff00cc00ff00cc00f0f0c0c0f0f0c0c0aaaa8888aaaa8888ffffffffffffaaaaffffaaaa000000000000555500005555ff00aa00ff00aa00f0f0a0a0f0f0a0a0cccc8888cccc88880000ffffffffffffffffff00ff00ff00fffff0f0f0f0f0f0ffffccccccccccccffffaaaaaaaaaaaafffffffffff0fff0fff0fff000000000fffffff0fffffff0fff00000fff00000000f000f000f000fccc0ccc0ccc0ccc0aaa0aaa0aaa0aaa0ffffffffffccffccffccffcc00000000ffffffccffffffccffcc0000ffcc00000033003300330033f0c0f0c0f0c0f0c0aa88aa88aa88aa88ffffffffffaaffaaffaaffaa00000000ffffffaaffffffaaffaa0000ffaa00000055005500550055f0a0f0a0f0a0f0a0cc88cc88cc88cc88ffffff00ffff000000ff00fffffffffffff0fff0f0f0f0f0ffccffccccccccccffaaffaaaaaaaaaaffffffffff000000ff0000000000000000ffffff00fffffffff0f0f0fff0f0f0ffccccccffccccccffaaaaaaffaaaaaafffffffffcfcfcfcfcfcfcfc00000000fffffcfcfffffcfcfcfc0000fcfc0000fffcfffcfffcfffcfc00fc00fc00fc000303030303030303a8a8a8a8a8a8a8a8fffffffffafafafafafafafa00000000fffffafafffffafafafa0000fafa0000fffafffafffafffafa00fa00fa00fa000505050505050505c8c8c8c8c8c8c8c8fffff0f0ffff0000fff0fff0ff00ff000f0f0f0ffffffffffcfcfcfcccccccccfafafafaaaaaaaaafffffffff0f00000f0f0000000000000fff0ff00fff0ff000f0fffff0f0ffffffcfcccccfcfcccccfafaaaaafafaaaaafffffffff000f000f000f00000000000fffff000fffff000f0000000f00000000fff0fff0fff0ffffcccfcccfcccfcccfaaafaaafaaafaaaffffffffeeeeeeeeeeeeeeee00000000ffffeeeeffffeeeeeeee0000eeee0000ffeeffeeffeeffeeee00ee00ee00ee00fefefefefefefefee0e0e0e0e0e0e0e01111111111111111ffffccccffff0000ffccffccff00ff00fcfcfcfcf0f0f0f033333333ffffffffeeeeeeeeaaaaaaaaffffffffcccc0000cccc000000000000ffccff00ffccff00fcfcf0f0fcfcf0f03333ffff3333ffffeeeeaaaaeeeeaaaaffffffffcc00cc00cc00cc0000000000ffffcc00ffffcc00cc000000cc000000fcf0fcf0fcf0fcf033ff33ff33ff33ffeeaaeeaaeeaaeeaaffffffffc0c0c0c0c0c0c0c000000000ffffc0c0ffffc0c0c0c00000c0c00000ffc0ffc0ffc0ffc0c000c000c000c0003f3f3f3f3f3f3f3feaeaeaeaeaeaeaeaffffaaaaffff0000ffaaffaaff00ff00fafafafaf0f0f0f0eeeeeeeecccccccc55555555ffffffffffffffffaaaa0000aaaa000000000000ffaaff00ffaaff00fafaf0f0fafaf0f0eeeecccceeeecccc5555ffff5555ffffffffffffaa00aa00aa00aa0000000000ffffaa00ffffaa00aa000000aa000000faf0faf0faf0faf0eecceecceecceecc55ff55ff55ff55ffffffffffa0a0a0a0a0a0a0a000000000ffffa0a0ffffa0a0a0a00000a0a00000ffa0ffa0ffa0ffa0a000a000a000a000ecececececececec5f5f5f5f5f5f5f5fffffffff888888888888888800000000ffff8888ffff88888888000088880000ff88ff88ff88ff888800880088008800f8f8f8f8f8f8f8f880808080808080807777777777777777ffffffff555555555555555500000000ffff5555ffff55555555000055550000ff55ff55ff55ff555500550055005500f5f5f5f5f5f5f5f55050505050505050dddddddddddddddd4444444444444444ffffffff333333333333333300000000ffff3333ffff33333333000033330000ff33ff33ff33ff333300330033003300f3f3f3f3f3f3f3f33030303030303030bbbbbbbbbbbbbbbb2222222222222222ffffffff0f0f0f0f0f0f0f0f00000000ffff0f0fffff0f0f0f0f00000f0f0000ff0fff0fff0fff0f0f000f000f000f00cfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0cafafafafafafafaf0a0a0a0a0a0a0a0affffffff00ff00ff00ff00ff00000000ffff00ffffff00ff00ff000000ff0000f0fff0fff0fff0ff00f000f000f000f0ccffccffccffccff00cc00cc00cc00ccaaffaaffaaffaaff00aa00aa00aa00aaffffffff0000ffff0000ffff00000000ff00ffffff00ffff0000ff000000ff00f0f0fffff0f0ffff0000f0f00000f0f0ccccffffccccffff0000cccc0000ccccaaaaffffaaaaffff0000aaaa0000aaaaffff0000ffffffff00000000ffff0000ff00ff00ffffffff00000000ff00ff00f0f0f0f0ffffffff00000000f0f0f0f0ccccccccffffffff00000000ccccccccaaaaaaaaffffffff00000000aaaaaaaa00000000ffffffffffffffffffff0000ffff0000000000000000ffff0000ffffffffffffff00ff00ff00ff0000000000ffffff00ffffff00ff000000ff00000000ff00ff00ff00fffffffffff0f0f0f0f0f0f0f000000000fffff0f0fffff0f0f0f00000f0f00000fff0fff0fff0fff0f000f000f000f0000f0f0f0f0f0f0f0fffffffffcccccccccccccccc00000000ffffccccffffcccccccc0000cccc0000ffccffccffccffcccc00cc00cc00cc00fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c03333333333333333ffffffffaaaaaaaaaaaaaaaa00000000ffffaaaaffffaaaaaaaa0000aaaa0000ffaaffaaffaaffaaaa00aa00aa00aa00fafafafafafafafaa0a0a0a0a0a0a0a0eeeeeeeeeeeeeeee88888888888888885555555555555555ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa, 0xd0d0d0d0d0d0d0d0f5f5f5f500000000fffff5f5fffff5f5f500f500f500f500c4c4c4c4c4c4c4c4f5f5f5f555555555f555f555f555f555dd55dd55dd55dd55d5d5d5d5d5d5d5d5ffff5555ffff0000ff55ff55ff00ff00f5f5f5f5f0f0f0f0ddddddddccccccccff55ff00ff55ff00f5f5f0f0f5f5f0f0ddddccccddddccccf5f0f5f0f5f0f5f04400440044004400f4f4f4f4f4f4f4f43f3f3f3f00000000ffff3f3fffff3f3f3f003f003f003f002a2a2a2a2a2a2a2affffffff33ff33ff33ff33ff00000000ffff33ffffff33ff33ff000033ff0000f3fff3fff3fff3ff30f030f030f030f0bbffbbffbbffbbff22aa22aa22aa22aa3030f0f03030f0f0f3f3f3f3ffffffff3333333333003300f0f0f0f0303030303333330033333300ffff33333333333333303330333033303322332233223322f3f3f3f300000000fffff3f3fffff3f3f300f300f300f300a2a2a2a2a2a2a2a2f030f030f030f030aa22aa22aa22aa22f3f3f3f333333333f333f333f333f333bb00bb00bb00bb00b0b0b0b0b0b0b0b0bb33bb33bb33bb33b3b3b3b3b3b3b3b3ffff3333ffff0000ff33ff33ff00ff00f3f3f3f3f0f0f0f0bbbbbbbbaaaaaaaaff33ff00ff33ff00f3f3f0f0f3f3f0f0bbbbaaaabbbbaaaaf3f0f3f0f3f0f3f0bbaabbaabbaabbaaff30ff30ff30ff30babababababababaff22ff22ff22ff22f2f2f2f2f2f2f2f2ff11ff11ff11ff11f1f1f1f1f1f1f1f10fff0fff00000000ffff0fffffff0fff0ccc0ccc0ccc0ccc0aaa0aaa0aaa0aaaffff0f0fffffffff0f0f0000ffff00000f000f00ff00ff000c0c0c0ccccccccc0a0a0a0aaaaaaaaa0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0affff0f0f00000000ff000f00ff000f00cccc0c0ccccc0c0caaaa0a0aaaaa0a0affff0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0acc0ccc0ccc0ccc0caa0aaa0aaa0aaa0aff0f0f0fff0f0f0f0e0e0e0e0e0e0e0ecf00cf00cf00cf008a8a8a8a8a8a8a8acfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0fafaf0f0fafaf0f0fffff0f0fffff00000f000f0000000000ffff0f00ffff0f000c0c0c0c00000000ffff0c0cffff0c0c0c000c000c000c000a0a0a0a00000000ffff0a0affff0a0a0a000a000a000a000808080808080808ff03ff03ff03ff03abababababababab00f0f0f000f0f0f0f0fff0ffffffffff00ff00ff00cc00ccf0f0f0f000f000f000ff00cc00ff00ccffff00ff00ff00ff00fc00fc00fc00fcf0fff0ff00000000fffff0fffffff0ffc0ccc0ccc0ccc0cca0aaa0aaa0aaa0aaf0fff0ff00ff00ff00ee00ee00ee00eec0f0c0f0c0f0c0f088aa88aa88aa88aac0ffc0ffc0ffc0ffa0f0a0f0a0f0a0f088cc88cc88cc88cca0ffa0ffa0ffa0ff88ff88ff88ff88ffffff00ffffff0000f0fff0fff0f0f0f0ccffccffccccccccaaffaaffaaaaaaaaf0fff0f0f0fff0f0ccffccccccffccccaaffaaaaaaffaaaaccfcccfcccfcccfcaafaaafaaafaaafaf0fcf0fcf0fcf0fcaaeeaaeeaaeeaaeef0faf0faf0faf0facceecceecceecceef0f5f0f5f0f5f0f5ccddccddccddccddf0f3f0f3f0f3f0f3aabbaabbaabbaabbcccfcccfcccfcccfaaafaaafaaafaaaf0000ff00ff00ff000000f0f0f0f0f0f00000cccccccccccc0000aaaaaaaaaaaaf0f0f0f00000f0f0f000f0f0f000f0f0cc00cccccc00ccccaa00aaaaaa00aaaaf0f0ffff0000ffffcc00ff00cc00ff00c0c0f0f0c0c0f0f08888aaaa8888aaaacc00ffffcc00ffffaa00ff00aa00ff00a0a0f0f0a0a0f0f08888cccc8888cccc0000f0f0000000000000f0000000f000aaaafafaaaaafafa0000cc000000cc000000c0c00000c0c00000a0a00000a0a0f0f0f5f5f0f0f5f5ffffffff00003333ff00ff33ff00ff33f0f0f3f3f0f0f3f3aaaabbbbaaaabbbb00000f0f0000000000000f0000000f0000000c0c00000c0c00000a0a00000a0affffffff000000fff0f0f0fff0f0f0ffccccccffccccccffaaaaaaffaaaaaaff00000000ffffff0000000000ffffccccff000000ffff0000f000f000f0f0f0f0cc00cc00ccccccccaa00aa00aaaaaaaafffff0f0fffffffff000f000ff00ff00c0c0c0c0cccccccca0a0a0a0aaaaaaaaf000f000ffffffffcccc0000ffff0000cc00cc00ff00ff00c0c0c0c0f0f0f0f088888888aaaaaaaacc00cc00ffffffffc0c0c0c0ffffffffaaaa0000ffff0000aa00aa00ff00ff00a0a0a0a0f0f0f0f088888888cccccccca0a0a0a0fffffffff0f0f0f0fffff0f0f0f0f0f0fff0fff000000000cc00cc00f0f0f0f0fcfcfcfcf0f0f0f0fafafafaf0f0f0f0f5f5f5f5ff00ff00ff33ff33f0f0f0f0f3f3f3f3aaaaaaaabbbbbbbbf0f0f0f0f0fff0ffccccccccccffccffaaaaaaaaaaffaafff0f0f0f0f0f0ffffaaaaaaaaaaaaffff000000000000ffffff00ff00ff000000f0f0f0f0f0f00000cccccccccccc0000aaaaaaaaaaaa00000000000000ff00ffffff0000ff000000f0f0f0f0f000f000cccccccccc00cc00aaaaaaaaaa00aa00000000000f0f0f0fffff0000f0f00000ff00ff00f000f000ccccccccc0c0c0c0aaaaaaaaa0a0a0a00000000033333333ffff0000cccc0000ff00ff00cc00cc00f0f0f0f0c0c0c0c0aaaaaaaa888888880000000055555555ffff0000aaaa0000ff00ff00aa00aa00f0f0f0f0a0a0a0a0cccccccc88888888ffffffffffffff00ffffff0000000000000000ff000000fff0f0f000f0f0f000cccccc00cccccc00aaaaaa00aaaaaa00fffffffffffff0f0fffff0f00000000000000f0f00000f0fff00f000ff00f000ccccc0c0ccccc0c0, 0xff00ff33ff33ffff00f0000000000000ff0fff00ff0fff00ff33ff00ff33fffff0f0f0f0f0f0f0ffccccccccccccccffaaaaaaaaaaaaaafe00fe00fe00fe00fc00cc00fc00cc00a8a88888a8a8888803ff03ff03ff03ff0f0f0f0f0f0ffffffffff0f0fffff0000f0f0f0f0fff0ffffffff0f0ffffc0c00f0f0f0f3f3f3f3ffffff0f0ffffa0a00f0f0f0f5f5f5f5ffff0f0f0ff000000fc00fc00cc00cc000303030333333333a8a8a8a888888888fa00fa00aa00aa000505050555555555c8c8c8c888888888000f000f00ff00ffccc0ccc0cc00cc00aaa0aaa0aa00aa0000000f0f0000fffffffffff0ffffff00ff00f000ff000000fffffcfcffffccccccccc0c0cccc0000fffffafaffffaaaaaaaaa0a0aaaa0000f0f0f000000000000f0f0fff0f0f0ffff0f0c0c0000000000f0f3f3f0f0f3f3ff0f0a0a0000000000f0f5f5f0f0f5f5ffff0ff00ff00ff00fcfcccccccccccccfafaaaaaaaaaaaaaf0c0f0c000000000fffff0c0fffff0c00f3f0f3f0f3f0f3ff0a0f0a000000000fffff0a0fffff0a00f5f0f5f0f5f0f5ff000f000f0000000f000f000c000c000f000f000a000a000fffff0000000000000000fff00000fffccccc000ccccc000aaaaa000aaaaa000f000c000f000c000f000a000f000a000fffff000f000f000a888a888a888a888fffff000ffff00000fff0ffffffffffffcccfcccccccccccfaaafaaaaaaaaaaaeeeee0e0eeeee0e0ee00ee00cc00cc00e0e0e0e0c0c0c0c0e0e0e0e0a0a0a0a0ee00cc00ee00cc00e0e0c0c0e0e0c0c0e0e0a0a0e0e0a0a0fefef0f0fefef0f011ff11ff11ff11ffe0e0e0e000000000ffffe0e0ffffe0e0e000e000e000e0001f1f1f1f1f1f1f1f3333333333ff33ff333333ff333333ffccccc0c00000000033333f3f33333f3ffcfcf0f000000000fc00f000fc00f00003030f0f03030f0fa8a8a0a0a8a8a0a0fcfcf0f0cccc0000fcccf000fcccf000ffccff00ff00ff00fcfcf0f0f0f0f0f0eeeeaaaaaaaaaaaa333f333f333f333f3377337733773377cc00cc00cc000000cc00cc00c000c0000000000033ff33ffffff0000cc000000f0f0f0f0c000c000aaaaaaaa88008800cc00cc0088008800cc00c000cc00c000ffffffffffffcc00ffffcc0000000000000033ff000033fff0f0c000f0f0c000aaaa8800aaaa8800cc008800cc008800ffffcc00cc00cc00fffffffffcf0fcf0fcf0fcf000000000fffffcf0fffffcf0fcf00000fcf00000030f030f030f030fa8a0a8a0a8a0a8a0fcf0fcf0cc00cc00fcf0cc00fcf0cc00ffffffffeeaaeeaaeeaaeeaa00000000ffffeeaaffffeeaaeeaa0000eeaa0000fefafefafefafefae0a0e0a0e0a0e0a01155115511551155ffffcc00ffff0000fcf0fcf0f0f0f0f033ff33ffffffffffeeaaeeaaaaaaaaaaffffffffcc000000cc00000000000000fcf0f0f0fcf0f0f033ffffff33ffffffeeaaaaaaeeaaaaaac800c800c800c800c0c0c0c0c0c00000c0c0c0c0c000c000c0c0c0c080808080c0c0c000c0c0c000ffffc0c00000000000003f3f00003f3fff00c000ff00c000aaaa8080aaaa8080c0c08080c0c08080ffffc0c0c0c0c0c0aa80aa80aa80aa80c080c080c080c080ffc0c0c0ffc0c0c0ffffc0c0ffff0000ffc0ffc0ff00ff003f3f3f3fffffffffeaeaeaeaaaaaaaaaffffffffc000c000c000c00000000000ffffc000ffffc000c0000000c00000003fff3fff3fff3fffeaaaeaaaeaaaeaaa555555555555ffff5555555555ff55ff5555555577777777eeaaeeaacc00cc00555555ff555555ffaaaaa0a00000000055555f5f55555f5f5555777755557777fafaf0f000000000fa00f000fa00f00005050f0f05050f0fc8c8c0c0c8c8c0c0fafaf0f0aaaa0000faaaf000faaaf000eeaacc00eeaacc00eaeac0c0eaeac0c0ffaaff00ff00ff00fafaf0f0f0f0f0f0eeeecccccccccccc555f555f555f555f5577557755775577aa00aa00aa000000aa00aa0088008800f0f0f0f0a000a000aa008800aa008800f0f0a000f0f0a000ffffaa00aa00aa00e0c0e0c0e0c0e0c0aa00a000aa00a000faf0faf0aa00aa00faf0f0f0faf0f0f0a800a800a800a8005757575757575757a0a0a0a0a0a00000a0a0a0a0a000a000a0a0a0a080808080a0a0a000a0a0a000a0a08080a0a08080ffffa0a00000000000005f5f00005f5fff00a000ff00a000cccc8080cccc8080ffffa0a0a0a0a0a0a080a080a080a080cc80cc80cc80cc80ffa0a0a0ffa0a0a0ec00ec00ec00ec00ececa0a0ececa0a0eca0eca0eca0eca0ffffa0a0ffff0000ffa0ffa0ff00ff00ececececcccccccc5f5f5f5fffffffffa000a00000000000ffffa000ffffa0005fff5fff5fff5fff88888888888800008888888888008800f0f0f0f0808080808888880088888800f0f08080f0f08080ffff8888888888888880888088808880f080f080f080f0808888808088888080f8f8f8f888888888f8f8f0f0f8f8f0f0ffffffff880088008800880000000000ffff8800ffff88008800000088000000f8f0f8f0f8f0f8f077ff77ff77ff77ff8080808000000000ffff8080ffff808080008000800080007f7f7f7f7f7f7f7f7700770077007700f7f7f7f7f7f7f7f75f5f5f5f00000000ffff5f5fffff5f5f5f005f005f005f004c4c4c4c4c4c4c4cf5fff5fff5fff5ff44cc44cc44cc44cc5050f0f05050f0f0f5f5f5f5ffffffff555555555555000055555555550055005555555544444444f0f0f0f05050505055555500555555005555444455554444ffff55555555555555505550555055505544554455445544f050f050f050f050cc44cc44cc44cc445454545454545454dd00dd00dd00dd00, 0xfcf0f0f000000000030f0f0f030f0f0fa8a0a0a0a8a0a0a0fcf0f0f0cc000000fcf0f0f0f0f0f0f0eeaaaaaaaaaaaaaac0c0c000c000c00000003f3f0000ffffc000c000c0000000c000c00080008000ffffc0000000000000003fff00003fffaaaa8000aaaa8000c0008000c0008000ffffc000c000c000ffffc000ffff00003fff3fffffffffffeaaaeaaaaaaaaaaa5555555577ff77ff555577ff555577ffc800c000c800c000eaaac000eaaac000eeaacc00cc00cc00aa00880088008800a800a80088008800575f575f575f575fa0a0a0a080008000a0a08000a0a08000cc008000cc008000eca0a0a0eca0a0a0ec00ec00cc00cc00cc80cc80cc00cc0000005f5f0000ffffeca0eca0cc00cc00ffffa000ffff0000888888008800880088808880880088008800880088000000f0f0f0f080008000f0f08000f0f08000ffff8800880088008800800088008000f8f0f8f088008800ffffffff88000000f8f0f0f0f8f0f0f0ffff8080ffff00008000800000000000ffff8000ffff80007fff7fff7fff7ffff7fff7fff7fff7fff7f7f7f7777777775f005f00ff00ff004c4c4c4cccccccccf5fff5ff55ff55ffdd00dd00cc00cc00dd00cc00dd00cc00fffff5f500000000fffff5f555555555f500f50055005500c4c4c4c444444444fffff5f5ffff0000cc44cc44cc00cc00cc44cc00cc44cc00f555f55555555555555555554400440055554400555544005450545054505450d050d050d050d050d5d5d5d555555555c400c400c400c400d555d555d555d555dd55dd55cc00cc00dd55cc00dd55cc00f5f0f5f0550055004c004c004c004c00f4f4f4f444444444ffff4400ffff4400f4f0f4f0f4f0f4f03fff3fff00000000ffff3fffffff3fff2aaa2aaa2aaa2aaa3f003f00ff00ff002a2a2a2aaaaaaaaa30f0f0f030f0f0f0f3fff3fffffffffff0f0f0f030f030f0ffff33ff33ff33fff3fff3ff00000000fffff3fffffff3ffa2aaa2aaa2aaa2aaf3fff3ff33ff33ffbbff0000bbff0000b0f0b0f0b0f0b0f0b3ffb3ffb3ffb3ffffff33ffffff0000f3fff3fff0f0f0f0bbffbbffaaaaaaaaf3fff0f0f3fff0f0bbffaaaabbffaaaafffff3f333333333f300f30033003300fbfbfbfbbbbbbbbbfffff3f3ffff0000fff3fff3ff33ff33f333f33333333333b3b3b3b333333333f3f0f3f033003300bafabafabafabafaf2faf2faf2faf2faf1f5f1f5f1f5f1f50ccc0ccccccccccc0aaa0aaaaaaaaaaa0f0f0f0f0c000c000f0f0c000f0f0c00cc000c00cc000c000e0a0e0a0e0a0e0a8a0a8a0a8a0a8a0acf0f0f0fcf0f0f0faa000a00aa000a0088880808888808080c000c00cc00cc000c000c0000000000ffff0c00ffff0c000a000a00aa00aa0008080808888888880800080008000800abafabafabafabaffffff0ff00ff00fffcfffcffccffccffc0ccc0cc00cc00ccfafffaffaaffaafffffff0ffffff0000c0ffc0ff00ff00ffa0ffa0ff00ff00fff0fcf0fc00cc00ccc000f0f0c000f0f08800aaaa8800aaaa8800cc008800cc005555f5f55555f5f50000cc00cc00cc000000c0000000c000ffffffff000033fff0f0f3fff0f0f3ffaaaabbffaaaabbff00000f00ff00ff0000000c0ccccccccc00000a0aaaaaaaaa00000c0000000c0000000000ffffcc00cc000000ffff0000c000c000f0f0f0f088008800aaaaaaaac000c000cc00cc00c000c000ffffffff88008800cc00cc00f0f0f0f0fcf0fcf0f0f0f0f0f3fff3ffaaaaaaaabbffbbfffffff0f0ff00f000fffff0f0ccccc0c0fffff0f0aaaaa0a0ffccf0c0ffccf0c0ffaaf0a0ffaaf0a0f0f0f0f0f0f0f000cccccccccccccc00aaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0ff00ff00ff00cc00f0f0f0f0f0f0c0c0aaaaaaaaaaaa8888f0f0f0f0f0f0a0a0ccccccccccc0ccc0aaaaaaaaaaa0aaa0f0f0f0f0f0c0f0c0aaaaaaaaaa88aa88f0f0f0f0f0a0f0a0cccccccccc88cc88f0f0f0f0f0000000aaaaaaaaaa000000ff00ff00fc00fc00aaaaaaaaa8a8a8a8ff00ff00ee00ee00f0f0f0f0e0e0e0e0f0f0f0f0c0c00000aaaaaaaa88880000f0f0f0f0a0a00000fffffff000000000ccccccc0ccccccc0aaaaaaa0aaaaaaa0ffffffcc00000000f0f0f0c0f0f0f0c0aaaaaa88aaaaaa88ffffffaa00000000f0f0f0a0f0f0f0a0cccccc88cccccc88f0f0f000f0f00000aaaaaa00aaaa0000000000ff00ff00fff0f0f000f000f000cccccc00cc00cc00aaaaaa00aa00aa00000000fffffffffffffffcfc00000000ff00fc00ff00fc00aaaaa8a8aaaaa8a800000f0f0f0f0f0fff00f000f000f000ccccc0c0c0c0c0c0aaaaa0a0a0a0a0a000000f0ffffffffffffffff0ff00ff00fffffcfcccccccccfffffafaaaaaaaaaffffeeee00000000ff00ee00ff00ee00f0f0e0e0f0f0e0e0f0f0c0c0f0f00000aaaa8888aaaa00000000333333333333ff00cc00cc00cc00f0f0c0c0c0c0c0c0aaaa88888888888800003333fffffffff0f0a0a0f0f000000000555555555555ff00aa00aa00aa00f0f0a0a0a0a0a0a0cccc888888888888fffff0f0fff0f0f0fffff0f0fcfcf0f0fffff0f0fafaf0f0aaa8aaa8aaa8aaa8ccc8ccc8ccc8ccc8ccc0cc00ccc0cc00aaa0aa00aaa0aa00fff0f0f000000000000f0f0f000f0f0fccc0c0c0ccc0c0c0aaa0a0a0aaa0a0a0f0e0f0e0f0e0f0e0f0c0f0c0f000f000aa88aa88aa00aa00f0c0f0c0c0c0c0c0aa88aa8888888888f0c0f000f0c0f000aa88aa00aa88aa00f0c0c0c0f0c0c0c0aa888888aa888888fffcf0f0fffcf0f0f0a0f0a0f000f000cc88cc88cc00cc00f0a0f0a0a0a0a0a0f0a0f000f0a0f000cc88cc00cc88cc00f0a0a0a0f0a0a0a0fffaf0f0fffaf0f0, 0xaaaaa8a0aaaa8800aaaa2aaaaaaa2aaacc000c00cc00cc00aaaa0800aaaa0800ffffe0a0ffff00008a0a0a0a8a0a0a0a00003fff0000ffff880088008800cc00ffff8000ffff0000f7fff7ff00000000f7fff7ff77ff77ffc400c40044004400d555d555555555554c004c00cc00cc00f4f0f4f0440044002aaa2aaaaaaaaaaafffff3ff33ff33fffbfffbffbbffbbfffffff3ffffff0000b3ffb3ff33ff33ff8800080088000800080008008800880000000c00cc00cc00aa00aa00aa00ff00888888888888ccccff00fc00cc00cc00fc00cc00cc00cc00ee00cc00cc00cc00ccccccc0cccccc00aaaaaaa0aaaaaa00ff00fc00ff00cc00aaaaa8a8aaaa8888aaaa2a2aaaaa2a2aaaaa0aaaaaaa0aaaff000f00ff00ff00cccc0c0cccccccccaaaa0a0aaaaaaaaaaaaa0a0aaaaa0000aaaa0a00aaaa0a00aaaa0808aaaa0808aa0a0a0aaa0a0a0accccccc0cc00cc00cc88cc00cc00cc0000ff33ff33ff33ffccc0cc00cc00cc0003ff03ff33ff33fff000c000c000c000fffff0c0ffff0000fffff0a0ffff000000000fff0000ffffffffe0e0ffff00008a8a0a0a8a8a0a0a333333ff33ff33ff333f333f33ff33fffffff0f0cc00c000f0f0f0f0f0f0c000aaaaaaaaaaaa8800aaaaaaaaa8a0a8a0f0f0f0f0e0a0e0a0f0f0f0f0c0000000aaaaaaaa88000000fffffcf000000000aaaaa8a0aaaaa8a0ffffeeaa00000000f0f0e0a0f0f0e0a0f0f0c000f0f00000aaaa8800aaaa0000000033ff33ff33fff0f0c000c000c000aaaa880088008800cc00880088008800fffff0f0fcf0f0f0a8a08800a8a08800030f030f33ff33ffa8a0a8a088008800c800c80088008800fcf0cc00cc00cc00eeaae0a0eeaae0a0e0a0e0a0c000c000e0a0e0a0a0a0a0a0e0a0c000e0a0c000e0a0a0a0e0a0a0a0fefaf0f0fefaf0f0cc00c000c000c000fffffcf0cc00cc00000033fffffffffffffff0f0ffffc0000f0f0f0f3fff3ffffffffcf0ffffcc00cc00c000cc000000f0f0c000000000000f0f3fff0f0f3fffe0a0e0a000000000ffffe0a0ffffe0a01f5f1f5f1f5f1f5fcc00c0000000000033ff3fff33ff3fff]
def wireAt (i : Nat) : Nat := fld (WD.getD (i / 256) 0) 64 (i % 256)
def stateIds : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => fld ids 12 0 :: stateIds n (ids >>> 12)
def INP : List Nat := [0, 1, 2, 3, 4, 5]
def selIn : List Nat → Nat → List Nat
  | [], _ => []
  | i :: is, m => if m &&& 1 == 1 then i :: selIn is (m >>> 1) else selIn is (m >>> 1)
def unpk (p : Nat) : List Nat := selIn INP ((p >>> 3) &&& 63) ++ stateIds (p &&& 7) (p >>> 9)
def P1D : List Nat := [0xfff1e038ffffffe0f00000000000633b000000003ffc0000000000fffffffffe00000000000000000ffffffff000003fffffffff80000000001fffffffffffc003fe000ffffffe00000000000007fe0000fffe0fc0f87803fffffffff80000000001fffffffffc780e319d80fffffffffe00000000007c1e000000fffffffffffffffff8007fffffffffe0000003fffffffffffffffffffe001ffffe000007ffffff000fffffffffffffffff8007f8007fc001ff80003fffffffffffffffffffe001c1f81f0f007ffffffffffffffffffffffffff8000f01c633b01f078000003ffffffffffffffffffffffffffffff8000000000000000000000000007ff80000000001ffffffffffffffc00000fffffffffe00000000000000000ffffffffffffffffffff8007ffff800000000000000000003fffff0000001ffffe001ff0007fe0000000000000000000000000007ffffffffffff80000003fc003fe0000000001ffffffffff0007ffffff000ff000000003ff00007ff807ff803ffe007fffffff83f03e1e00fffffffffe00000000000000000ffffffffffffffffffff800707e07c3c000000003ffffffffe1e00ffffffffffc1f80000007ffffffffffffc0fff803ffffff800700007c0001ff800000007c0fc1e1ff0000001ffe3c0718cec07c1e000fff000000000000000007ffffffffffffff078000000780e319d800000001ffffffff8cec07fffffffff1e038000003e0f0007ffff81c7ffb01fff80000007800318000f800001ffffdff1fcfc07fffffffff00000c07003e0f00000070fe39cc4fe0f87fffffc00000000000000000001ffffffffff8000000ffffffff000003ffffff8007f8007fc001ff80003fff83f03e1e00fffffffffe3c0718cec07c1e000, 0xffffeff8fe7e03ffffffffff0fe39cc4fffffffffffc780e000000f83c001ffe00000000000000000ffffffffffffffe0f0000000f01c0000000000003ffffc0e3fe000fffc001ffffdff1f0f007ffffff000e1fc7fffffc1f0ffffff8f000630001f00000000000000000000000000001fffffffffffc000000001e000c600000000007fffffffe30001ffffffc0007800000000f800001ffffdf81fcf007fffffffffe1fff39fffc1ffffffff80000603801f078003ffc00000000000000001ffffffffffffffc1e00000000000c070000000007fffffffe03801fffffffffc0000000000f83c001ffffe001ffe007ffe00000000000c00003e000000007ffff9fc7fe0f87ffffff87f1ce627f07c3ffe00000000000000000000000ffffffffffc1f0fff80070fe39cc4fe0000003fffffffce627fffffffe001c3f8e0000003e1fff000fffc7ff89ffff0fff800708001cc0000f80003fff87f1fe7e7fffffffe001c1f807010003e1ffffff1f03f0787fc000000000000000000000000000003ffffffffff00000000003e07e0f0ff8000000ffffffff0787ffffffff8000f81f8000000000000003fc0fffe1ffffc00000003e0000f0000000000fff1f03fc7f7ffe0f0000000f01c0303000000003ffc03ffc01fff003ffffffe00000000000000000fffffffffffffc00ffff800007ff803ffe0000003fffffffc01ffffffffffffe01ffe00000001fffffffe0ffff87ffffffffffff807e0003c00007ffffffc7bfff19ffff83ffffffe0007000ec0001e000fff00000fffffc000000000000000000000000000003ffffffffff000000000000001fffff8000000000ff000ffffffff0000000000007fc0000000003fff83f03fffffffffffe00000001f0f000000000, 0xfc70009fc000fffffff00007c3801fff8000003ffffffffff0000001fffffffe000007ffffffffffffffffffffffffffffff07e07c3c01fffffffffc780e319d80f83c001ffffe001ff0000000000000000000000000000007fffffffffc001fffffffffc03ffc01ffffffffffffffff81fff007fffffffffff038fff603e0f0007ffff800000001ff8000000000000000000000000001ffffffffffffe0000000ff0000000000000007ff807fffffffe007ffffffffff03e1e00fffffffffffe0718cec07ffe000ffffeff8fe7e03fffffffff800000000000000003fffffffffffffffffffe001fdff1fcfc00000000fffffffffe7e03fffffffffff7fc000001fffffffffffffe3fff80ffffffe001fc001fc0007fe0000000010070181fc0000007ffffffffffffe0000003fffffffc00000fffffffffffe001ff0007fe0000000ffffffffffffffffffff8f01c633b01f078003fff83f03e1e00000000000000000000000000000fffffffff87803ffffff8007ffe07ffc01ff80003ffc7c0fc1e1fffffffffffffdff1fcfc07c1e000fffe0fc0000003fffffffff800000000000000003fffffffffffffffffffe001c1f80000000000000ffffffc0ff8003ffffff8000f81ffffffe0000003ffffbfe319d80ffffffffffc0001f00007fe0000000000000000000000000007ffffffffffff8000000380003e00000000001fffffffff00007ffffff000e0000000003ff00007ff8ffff83fffe007ffffffff80e3f9d80fffc001fffffffffffff8000000ffffffff000003fffffffffff8007fc001ff80003fff83f03e1e00ffffffe001ffffffffffffffffffff1e038c67600000000000000000000000000003ffffffff19d80ffffffe001fe071ffec07fe0000, 0x1e038c67603e000007ffffffffffffffffffffffc0000000000000000000000000000000000000ffffffff000003ffffff8007f8007fc001ff80003ffc780e319d80f83c001ffffffffffffffc1e000fff00000000000000000000000000000000f87ffffffffffc00000f83c000001fe001ff0007c00000fffe0fc0f87803e0f0007fffffffffffffffffffffffffffc00000ffffffe001fe001ff0007fe0000fffe0fc0f87803fffffffff8f01c633b01f078003fffffffffe000fffffffffe00000000000000000ffffffffffffffffffff8007ffffffc00000000000000000001fff0000001fffc1f81f00007fffffffff1e038c60003e0f0007ffffffffc3c01fffffffffc00000000000000001ffffffffffffffffffff000ffffff878000000000000000003c3fe0000000003fc003e0000ffc0001ffe3c07180e007c1e000ffffffffc67603fffffffff800000000000000003fffffffffffffffffffe001fffff8cec00000000000000003989fc0000000007f800630001ff80003fff83f0301c00ffffffffffffffffffff8000000000ffffffffffffffffffffff8007fc001ff80003fff83f03e1e00fffffffffe3c0718cec07c1e000ffffffff000000000000000000000000000000003ffc00003fffffffffffe001fffffff0007fe0000fffffffff87803ffffffffffffffe33b01f078003ffffff03ffe00fffffffffe00000000000000000ffffffffffffffffffff8007ffe07ffc000000003ffffffffffe00fffffffffffff80000007ffffff0000003f0007fc0000007ff8f000633801f078003ffffc0e3ffd80fffc001ffe00000000000000000fffffffffffffffff0000007f81c7ffb000000003ffffffffffd80fffffffffffe070000007ffe000, 0xe0fc0f87803ffffff8000f01c633b01f078000003ffffffffffffffffe001ffffffffff8000000ffffffff000003ffffff8007f8007fc001ff80003ffc780e319d80f83c001ffffffffffffffffffff000fffffffffffffffff8007fffffffffe0000003fffffffc00000ffffffe001fe001ff0007fe0000fffe0fc0f87803ffffff8007ffffffffffffffffc003ffffffffffffc0000001fffffff0007ffffff000e0fc0000003ffffff8007ffe07ffc01ffffffc003fc0e3ffd80fffc000001fff8fff13fffe1fffffffffff0787ffffffff8007f81fffc3ffff80003ffc7c0ff1fdfff83c000001fe001fffffffe0000fffe0fc0fffffffffffffff8f01c7ffffff078000003fc003fe000fffffffffe3c0718cec07ffffff00000000000003ffffffffffffff8000000000000003fc003fe0000000001fffc1f81f0f000000000fff1e038c67600000000000000007ffffe0000000003ffffc000000000000001fe000000007fe0000fffe0fc0000003fffffffff8f01c000001f07800000003ffc01fff003fffe001fe001ff0000000000fffff000000003ff00007fff00007c0001ff80003ffc7800318000f8000000003e07e0f0ff8000000000e0fc0f878000000007fff07e0000001ffffffc00380003e0000ffc0001ffe0000180e007c1e000000e1fc73989fc1f0fff8000f01c633b000000003ffc780e000000f83c0000003c0018c0007c00000fff00000c07003e0f0007ffffffffffffffffffffffc0000000000000000000000000000000000000000ff000ff8003ff00007fff07e07c3c01fffffffffc780e319d80f83c001fffffffffffffffe0000000000000000000000007ff80000000000007fffc003ffffc00000ffc0000001c1f81f0f007fe0000, 0x1e000ffffffe000007ff800007ffffff078000003ffffffffff0000000001fe001ff0007fe0000fffe0fc0f87803fffffffff8f01c633b01f078000003fc003fffffffc0001fffc1f81fffffffffffffff1e038ffffffe0f0007fff07e07ffc01fffffffffc780e3ffd80f83c000001fe001fff007fe0000fff1e038fe7e03e0f0000007f8007ffb01ff80003fff83f03f9f80ffffffe001fe001ff13fffe0000fffe0fc0f9f9ffffffff8007f8007fc3ffff80003ffc780e31fdfff83c001fffc1f81f0fffffffffffff1e038c67fffe0f0007fffffff800001ffffffc003fc003fe000ffc0001fffc1f81f0f007fffffffff1e038c67603e0f00000000000000001ff80000003fc00000000ffc0001fffc1f80000007fffffffff1e038000003e0f0007ff80000000001ffffffffff83f0000000ffffffe001c0001f00007fe0000fff00000c07003e0f0007fff07e0000001fffffffffc780e000000ffffffe0003c0018c0007fe0000fff00000c07003ffffff8000000000000000000000000000000000ffc0001ffe3c0718cec07ffe000fff00000000003ffffff80000000000001ff800000000000000000f800000001fe001ff0007fe1ffffff000000000000000007fffffff800001ffffffc003fc003fe000ffc0001ffe3c0718cec07c1e000fff000000000000000007ff80000000000007ffffffc0000000000003ffffffe0000000000001e000fff000000000000000000007f8007fc001ff80003fff83f03e1e00fffffffffe3c0718cec07c1e000000fffffffffffffffff8007ffffffffffffffffc003ffffffffff0000000001fe001ff0007fe0000fffe0fc0f87803fffffffff8f01c633b01f078000003ffffffffffffffffe001ffffe000007ffffff, 0xffffffff0181ffffffff8007f803ffc0ffff80003ffc00000000000000001fffffffffffff801fffffff00fc0f8780000fffffff8001c633b000078003fffffffffffffffffffe001ffffffffff8000000ffffffff000003ffffffffff07e07c3c01fffffffffc780e319d80f83c001ffe01ffe00fff8000000fff00fff00000000fffffff807e0003c00007ffffffc000e001d80003c001ffe01ffe00fff801fffffff00fff007ffc00fffffff807ff803ffe0078003ffc00000000000000001fffffffe00000001fffffffe0fc0f8780000fffffff8f01c633b000078003ffc03ffc01fff003ffffffe01ffe00f00001fffffff00fff00760000ffffffff07e0003c01fffffffffc780e001d80f83c001fffffffe00fff801fffffff00ff8007e0000ffffffff07ff800001fffffffffc000e301d80f83c001fffc1ffff0fff801fffffffe0fff007ffffffffffff8f7ffe33ffe007fffffffffffffffff0000001ffe00000000000000000fffffffffffffc00fffffff800000000000000003fffffffffffff003ffffffe01f8000000001fffffff000000000000000007ffffffffffffe0078003ffc000e000000003c001ffe0000000e00001e000ffffffff0007fffffffffff8f01fe33bfff07800000000003fe000ffc0000001fffffffffffffffff00000000f87800000000000000007fc000000000000000003fffff000000000000001fffff800000000000000fff800000000000000000000000000000003ffffffffffffc0000001c0001f0f007fe00000001e000c67603e00000000000007ffffe000000000000003f9f800000000001c0001ff0007fe0000fff00000c67603e0f000000700007fffffff8000000078003fe000f800001ffe00001f0f007c1e000, 0xe1000f98003ff0000000000000000000000000003ffffffffffffc3ffe001fff8e000007fe1fff000e0fc0f80803ff0fff80070fe39cc4fe0f87ffc003fff1ce627fffc3ffffffc3f8e7313ffffffff000e1fc7f989ffff0fff8007fffffffffe0000003fffffffc00000ffffffe001fe001ff0007fe0000fffe0fc0f87803ffffffffffffff9cc4ffffffffc003fff1ffe27fffc0001fffc3f8ff3f3ffffffff000fffc7ff8003ff0fff800707e00000000f87ffc003fff03fe200ffc3fffffe00000000000000000fffffffffffffc00fffffff8ffff800000007ffffffc780e019d80003c001ffe3e07ffffff8000000000000000000000000000007fffffffffe00000000007c0fffffff0000000001fe07ffffffffe00000001f000ff80000000007ff8f81ffffffff078000000780e319d8000000000003e0000f0007fe0000000fffffffffffffffff8000f81f80000000000000007c0001e00000000000003e07e0f0ff80000000001f03f0787fc0000000000f81f83c00000000000007c0fc18180000000000000000000000000000000fffffffffffff00000007f81f800001ff80000000780e318180f800000001fe0000f0007fe0000fff1e038060603e0f0000000f81f83c3fe0000000003fc0fc1e1ffffc0001ffe3e07e000007c1e0000001f000c78003e000007ff8f81f83c3fff0780000007c0ff1e1fff800000001ffffffffff8000000ffffffff000003ffffff8007f8007fc001ff80003ffc780e319d80f83c001fffffffe0f0fffffffff000ff03fff87ffff00007ff8f81fe3fbfff078000003fc0fffe000ffc0001ffe3e07f8cec07c1e000ffffffff078003fffffffff8f81c63fb01f078003fffffffc18180ffffffe001fe071ff0c07fe0000, 0x1e000c60003e000000000f000630001f00000000000000000000000001ffe000000000003fffff000fffff000003e00000000707e07c3c01f0000000007800318000f8000000003c001800007c00000fffe0fc0c00003ffffff8007ffffe30001f000003ffffbf0000000ffffffe001fdf81fcf007c00000ffffefc0c60003ffffff8007fffffffffe0000003fffffffc00000ffffffffffc1f81f0f007ffffffffffffffffffffffffff800000000000000000000003fffffffffff800001fffc3ffffffff83ffffffff00000c070000000007ff80000000001f0780000000000300000f800001ffe0000180e007c1e000000ff000ff8003e000007ff80000603801f078003ffc0000300000f83c000001fe001800007fe000000000000c07003e000007ff80000603801f078000003fc003ffc00ffc0001ffe00000000007c1e000fff000000000000000007ffffffffffffff07800000000000000000000001ffffe001ff0007ffe000000ffffffffffc1f0fff800000000000000000000003fffffffffff80000000000000000007c00000ffffffff3ffffc1fffff8007ffff8000000f87ffc003ffffffe3ffffc3fffffe00000000000000000fffffffffffffc1fffffffff0fff8000000fffffffff83f00e1e0007ffffe001fff8ffffffffe1fff000e0fc0f878001f0fff800708001cc001ff80000003ffffffffffffffffe001c3f8e7313f8000000000e1fc70000001f0fff800707e01c04000f87ffc00384000e600007c0000001c3f8e7313f83e1fff000e1fc73989fc1f0fff80070fe39cc4fe0f87ffc00387f1ce600007c3ffe001c3f8e7010003e1fff000ff000398003ff00007fff07e01c0401ffffffc00387f00e620007c3ffffffc3f8e000007ffffff, 0x7ffe07fc001ff80003ffc7c0ffffffffffffffffffdff18cec07c1e000fffe0000000003fff000000700007c000000000000038000000000ffc000000000001800007c00000000e0000f80003ff0000000000000000000000003ffc0000000000003fffe001ffffe000007fe00000001e038c67603e00000000700007c0001f00000000380003e0000ffc0001ffe3c071800007c1e000000e0000c00003ff00000007fffffc0001ff80000003ffffffffff0000001fffffffe000007fffffffffffffffffffffffffffff8f01c633b01f078003fff8000000000ffc000000000000000000000000000fffffffffffff0000000700000000000000003ffc7fffffffff003ffffffffc0718cec07ffe000000e1fc73989ffffffff80070fe3fffffe0f87ffc003ffffcfe3ff07c3ffffffc1f80000007ffffff000e1fc73989fc1f0fff800000000000000000003fff87f1ce627f07ffffe001c3f8e7313f83e1fff000000000000000000000007f81c000001ff80003ffc03f1c0027f003fffe001c0001f0e007fe00000001e038c676000000000007f81c633b01ff80003ffffbfe319d80ffffffe001fc071fcec07fe0000ffffffff000003ffffff8007f8007fc001ff80003fff83f03e1e00ffffffe001c3f8e73fff83e1fff000e1fc73f8ffc1f0ffffff8f01c0000000000003ffc0000000000f83c0000003c000000007c00000fff1e038000003e0f0000007f8007fc001f000003ffc780e000000f83c000001fc001f00007fe00000001e038000003e000007ff8f01c000001f078000003fc0e3fe000ffc0001ffe3c000000007c1e000000e1fff398ffc1f0fff8000f00063000000000000007800000000f80000000000001800007c00000, 0xfff1e038c67603e0f0000007f7fc7f3f01ff80003fff83f0000000ffffffe001c0001f00007fe00000001e000c60003e000007ffff7fc000001ffffffc003f8003f8000ffc0000001fc001fc0007c00000000ffff8fffe03ff000000000803fffffe000000000000000000000000000001ffffffffffffe0000000fe000000003ff00007ff80fff80fffe007fffc0007c0fffffff00000000003e07e0f0ff8000000000000000000000000007ff8f81f83c3fe007fffc00000000000000000000001fff80000007fe0000fff0003f0007fc00ffff8000f000633801f00000000383f03e1e000000000001fff81f0f007fe0000ffffffff000003ffffff8007f8007fc001ff80003ffc780e319d80f83c0000003e07e0ffff80000000001f03f3f8ffc0000007fff07e00000000000003fff8000000000ffc00000003e07ffffff8000000000e0fc000000000000000070000000001ff80003ffc0000000000f83c001ffe00000000007c1e000000e0fc0000003ff00007ffffffffffffffffffffffc0000000000000000000000000000000000000000ff000ff8003ff00007ff8f01c633b01f078003fff83f0000000f83c001fffc1f80000007ffffffffffffc0ff8003fffffffff800000000000000003fffffffffffffffffffe001fff81ff00000000000000003f007ffc0000007ff8f000630001f078003fff83f0000000fffffffffffff81ff0007ffffffffffeff8c67603fffffffff800000000000000003fffffffffffffffffffe001fdff18cec00000000fffffff8fff603ffffff8007f000630001ff800000000401ce627f0000001fffffffffffff8000000fffff000ff8003ff00000007fffffffffffffffffffc780e319d80f83c001fffc1f80000000000000, 0x1f03ffffffc000000000000000000000000003ffc00003fffff003fffe00000001fffff8000000000ff000ff8003ff00007fff07e07c3c01fffffffffc780e319d80f83c001fffffff0000007ffffffffffffc0000003fffffffff8f000633801f078000000000fffffff0000001ffe01ffe00ffffffffff000fffffffffffff00007ff807fffffffe007fffc003ffffffffffffc0001ffe3fffe0ffff801ffff000fffffffffffe000007fff0fff9cfffe0fffffc003ffffc000000000001fffc1f80000007ffffff0001f03f0787fc0000007ff80000603801f078003ffc780e000000f83c000001c3f8e7313f83e1ffffff00000c07003e0f000000000007ffffe0000003fff83f0000000fffffffffe3c070000007c1e000fff00000000003ffffffffffffffffffffffffffc003ffffc000000000001ffffffffffffffffffff000e0fc0f878000000007ffffffffffffff078000000780e319d80000000000000000000000000000fff00fff007ffc00ffff800000000000000000003ffc03ffc01fff003fffe00000000000000000000fff00fff007ffc1fffffffffffff800001ffffffffff83f03e1e00fffffffffe3c0718cec07c1e000000000000000000000000007ffffffffffff80003ffc03ffc1ffff003fffe00000000000000000000000fffffffffffff00007ff807ff9cfffe007fffc003fc000000000000000001c0000000007fe00000001e000000003e00000000000000000000000003ffc0000000000003fffe001c1f81f0f007fe00000001e038c67603e000000007f800000001ff80000003fc00000000f800000001fe000000007fe0000fff1e000c07003e0f0000007fffffffffe0000003fffffffffffffffffffffffc1f81f0f007ffffff, 0xfff000000000000000000007f8007fc001ff80003fff83f03e1e00ffffffe001fe001ff0000000000fff1e038c67600000000000000007ffffe0000000003fc00000000ffc0001fffc1f80000007fffffffff1e038000003e0f0000007fffffffffffffffffffc00000000000000001fffffffe000007fffffffff1e038c67603e0f0007ff807ff803ffe007fffc003fc00000000ffc0000001c0001f00007fe00000001e000c60003e000007fffffffffffffffffffffffffffc00000ffffffffffc1f81f0f007fffffffff1e038c67603e0f0007ff800000000000000003fffffffc00000ffffffe001fe001ff0007fe0000000ff000ff80000000007ff8f01c633b0000000000007c0fc1e1ff0000001fffc1f80000007ffffff000e0000f80003ff00007ff80000603801f078000003ffffffffffffffffe001fe001ff0000000000000e1fc73989fc1f0ffffff8f01c000001f0780000007800318000f800001ffe0000180e007c1e000000fffffff8003ff00000007ffe07ffc01ff80000003fc0e3ffd80ffc0001ffe3c0718ce007c1e000fffe0fc0f87003ffffffffff07e07c0001fffffffffc780e318000f83c00000000000000000000000fff00000007ffc00ffff800707e07c0001ff80000000780e318000f800000001fe001fc0007fe0000000ff000000003ff00007ff8f01c000001f07800000380003e0000ffc0001ffe0000180e007c1e000000ff000f80003ff00007ff8f01c603801f078000003fc003e0000ffc0001ffe3c07180e007c1e000000ffffffff803ff00000007f800000001ff80003fff83f0000000ffffffe0003c0018c0007c00000000ff000c60003ff00007fff07e0603801ffffffc003fc00318000f800000001fffffffec07fe0000, 0xfffe0fc0ffffffffffff800000007c3c000000003ffc780e3ffffff83c000001ffffffffff800000000000000fffffc000000000000007ffffe000000000000003e1e000000000001c0000000007fe0000fff00000000003e0f0007ff80000000001ffffffc00387f1ce627fffc3ffffffc1f80000007ffffff00000000000003ff00007ff800000000000000000003fc003fe000ffc0001ffe3c0718cec07c1e000ffffffff000003ffffffffff07e07c3c01fffffffffc780e319d80f83c001ffe0000000000001ffff000fffffffffffffffff8007fffffffffe0000000003fc003fe000ffc0001ffe3c0718cec07c1e000000e0fc0000003ffffff8007ffffffffffffffffffff83f0000000ffffffe001fff81ff0007ffffff000ff03fffffffff00007ff8f81ffffffff078000003ffffc00000ffc0000001c1f81f0f007fe00000001e038c67603e000000007fffffc3c01ff80000003fffff19d80ffc0000001fe001ff0007fe0000fffe0fc0f87803fffffffff8f01c633b01f078003ffc780e319d80f800001fffffffe000007ffffff000ff000ff8003ff00007ff8f01c633b01f078000003fc003fe000f800001fffc1f81f00007fffffffff1e038c60003e0f0000007f8007c0001ff80003ffc780e301c00f83c000001fe0018c0007fe0000fffe0fc0c07003ffffff8007f8000000000000003ffc780e0000000000001ffffff80000007fffffffff1e000c67003e0f0007ffff7fc000001ffffffc003f8003f8000ffc0000001c0001f00000000000fff00000c070000000000000f0006300000000003ffc00000000000000001fffc1f81f0f007fffffffff1e038c67603e0f0007ff800000000000000000003fc003fe000ffc0001ffe3c0718cec07c1e000, 0xe0fc00000001f0fff80070fe39cc4fe0f87ffc00387f00e600007c3ffe001c2000730007fe0000000e1fc73989fc1f0fff800707e0000001ff87ffc00387f1ce627fffc3ffffffc1f80000007fffffffffe1fc73989ffffffff80070fe38000000f87ffffff83f000000007ffffe001c1f807010003e1fff000ffffffffffc1f0fff8007ffe07fc001ff87fffffc00000000000000001fffffffffffff801fffffff1e038c6760000f0007fffffff800001fffffffffc780e319d80f83c0000003e001ff0007fe0000000fffffffffffffffff8000f8007fc00000000000007c0fffffff000000000000000000000000000000fffffffffffff00000000f01c633b01f0000000007c0fffffff00000000003e07ffffff80000000001f000ff8003e000000000f81ffffffff000000003ffffffffff0000000001fe001ff0007fe0000fff1e038c67603e0f0000007f81fffffffff80003ffc7c0ffffffff83c0000003e07e0f0ff80000000001f03f0000000000007ff8f81fe3fbfff078000003ffffffffff0000001fffffffe0f0fffffffff0001f03f0787fc0000000000f81f83c3fe00000000007c0fc000000000001ffe3e071ffec07c1e000000ff038fff603ff00000007f803ffc4ffff80003fff83f03e1e00fffffffffe3c0718cec07c1e000fff00fc000000000fffffff807ff803ffe007fffffff83f0000000003ffffffe01ff000ec0001fffffff00038007603e0f0007fff07ff803ffe007ffffffc780e000000003c001ffe0000180e00001e000fffe0fc0000003fffffffff800000000000000003fffffffffffff003ffffffe3c070000007c1e000fff00000c07003e0f0007ff800000000000078003ffc780ff19ffff83c00000000001fffff8000000, 0x7ff8001f803ffe007fffc0007800318000f800000001c1f80000000000000000ff000ff8003ff00007ff8f01c633b01f0780000038000000000ffc0001ffe00000000007ffffff000e000000000000000000000000000001f00000000000000000000000001ffe0000000000001ffff0001e038c67603e0000000070000000001f0000000038000000000ffc0000001ffffffffff8000000fffffffffffffffffffffff8f01c633b01f078000003ffffffffff07c3ffe001c3f8e7313f83e1fff000e0000000003ff00000007f01c633b01ff80003fff83f0000000fffffffffe00000000007c1e000fff00000000003e0f00000070fff9cfffe0f87ffc0000000000000f8000000003c0018c0007c00000000e0fc0000003e000000007f7e0630001f000003fff83f0000000ffffffffffc1f80000007fffffffff00000000003ffffffffff07e0000001ffffffc003ffffffffff0000001ffe00000000007c1e000fff00000000003e0f0007ff8000000000000000000000000000000f800000001fe001ff0007c00000fff00000000003e0f00000000000000001f000003ffc0000000000f83c001ffe00000000000000000000ff000ff8003ff00000007fffffffffe000000000000000000000000000001fffffffffffc00000fffffffffffffc1fffff8007ffffffffffff87ffc003ffffcfe3ff07c3ffffffffffe000007fffffffffe0fc0f87803ffffff80070fe3fffffe0f87ffffff83f0000000ffffffffffc3f8e000007ffffff0000000000000000000000070fe39cc4fe0f87ffc00387f1c0000007c3ffe001c1f807010003e1fff000ffffffffffc0000007fff07e0000001ffffffffff83f00e0200ffffffe001c3f8e7313f83e1fff, 0xfff1e038c6760000f0007fffffff800001ffffffffff83f03e1e00fffffffffe3c0718cec07c1e000fff1e038c676000000007ff8f01c633b000078003ffc780e319d80003c001ffe3c07000ec0001e000fffe0fc0000003ffffffffff07e0000001ffffffc0007c0fffffff0000001fffc1f80000007ffffff0001f03ffffffc00000000070000000001ff80000003ffffffffff0000000001ffffffffff8000000fff00000000003ffffff8007fffffffffe0000003ffc000e301d80003c0000003e07ffffff80000000001f03ffffffc000000000707e0000001ff80000003fc003fe000ffc0001ffe3c0718cec07c1e000fff1e000c60003e0f0000007f000630001ff8000000380000000000000001ffe00000000000000000fff000000000000000007ff8f01c633b01f078003ffc00000000000000000001fe001ff0007fe0000000ff000ff80000000007ff8f01c633b0000000000007c0fffffff0000000001c0000000007fe0000fff00000000003e0f0007ff80000000001f078000003fff03fe000ffc0001ffe3c0018c0007c1e0000001f03ffffffc0000007ff80000000001f078003ffc0000000000f83c001fffc1f80000007ffffff000feff8c67603ff000000070000000001ff800000007800318000f800000001fc0018c0007fe0000000fe000c60003e000000007fffc7ffb01ff800000038000000000ffc0001fffc1f80000007ffffff000fffffffffffffffff8007ffffffffffff80003ffc7fffffffff003ffffffffffffffffffffffff000e0fc0000000000000000000000000000000003ffc03ffc01fff003fffe00000000000000000000000fffffffffffff00007ff80fff9cfffe007fffc00000000000000000001ffe3e07ffffff801ffff, 0x1ffe3c0718cec07c1e000fff1e038c6760000f0007fff07e0000001fffffffffc780e319d80003c000001ffffffffff8000000fff0003800760000f0007ff80000000001fffffffffc0000000000ffffffe001ffffffffff8000000000000000000000000000007fffffffffe0f87ffc00383f000000007c3ffe001c3f8e7313f83e1ffffffe0fc0000003ffffff800707e00000000f87fffffc780e319d80f83c0000003e07ffffff8000000fff1f03fffffffe0f0000007fffffffffe00000000007c0fffffff0000001ffe0000000000001e000fff00000000003e0f0007fff07e0000001fffffffffc780e000000fffffffffe0000180e007fffffffffe0fc0000003ffffffffff07e0000001ffffffffff83f0000000ffffffffffc1f81f0f007fffffffff1e038c67603e0f0007fffffff800001fffffffffc780e319d80f83c001ffe3c0718cec0001e000]
def P2D : List Nat := [0xbaf7e7b9fff7cfeb50d7883000080b29401100013ffa4f9dcff7ff9fefefe1fc00000020004210f00effff9efdbba3fffffff87c010230000192e539c03fb2c51efe48fdffdefe1c8040083720441e0848dffeedcfdbfb3fffffff86b000000d080519cb43affdf87ff7fcaffffdffe15c04000242404d40024f01ffffffefffdef787f800b60c4601000c020203be7fe7bf6ae8fffffdfe002dc39d80406398c0f00e5ef1cfffb23fef747f800250824d481087a012375fbb73f6becfffffbfe002d8311b4601346a08ebaf7e1ffdef2bfef707f800b70c4691900f520290005b873f6ac8f7bdc1ffffffbf71cadb87219f80f0091e30244dc000080007f010238dc91f3fdbdfffffffffb95b7cf73bfe1df123040001004211e00ff9ffffee46df3dcef78700fecd4601400c02420041801844ff5f308c421fffdb7e697fbbc63f9f480e4810002500020004007f2fffde7ffef1c7a632000324402900004010001dfbff3ddff7067bfdef80e0cb1048000230c442078d9a77da037ee785dedfffff7ee3fdf72ecf7f1dbad01800009204211d00fd7fdfb8fe7dcbb3dec7680f66c4603480c024203fffff7bb69e4effffffd9a3d9311805007219c80df7efd8cfff92bbfdee7062640804d080181a20208a04c9dc961bd13084e3ffffff71eeff87f59fa4bae100300440820000007d7fffdc7b3fe1f524292c05f06e3118206010101fffff3fdacf567fddef4aa97e1a8c02003c840505f7ff8de7ff951f7a23b02912840258400c290001ffffdb71bcf717f7bdae9876c188d27003a2404222840f2394c6be0adfd6fffa478c0953708423e01e03fbf71c8db83009080ef9ff9eec02833dcef78072658825fc81187a212375fb362369e42ecf7b1d75efc371ace507d480a4, 0xfd7fcdb8de798bb3dec727f41f239dcfbf3fdfdfffffffee395b70f633f4155020040000004000000fa9fffb8e46dc3c84850500be0d4601000c020202bb7fc6b3fec08f3d11d1ffffdb51b4f217f7bdae55681e573fdffc37bfaffff6df985baee18d67c0029000000100008000001f4bfff71ecfb871490800004810084000100400077effcf76b1c19ef77bc02812840200000c210001befddb11bcf21777bd8ef5bb5eff69effcf5bfffffffefdc7bbee1d967e1261800000010008000001f0ffbf71ecfb874490849016c188c060018040407ffffcf7693c19ff77bd2205b062300800e0101013cfde319ffe0475e88cc0844810092100302400033c49f3b96c7fe2edfdefffa479dcb737f856feb68a103c00421a80211f00f51fdfffededfd95ffeda0040f001006a00004003be7fffbfa6b5ff77fff68a10308c001060295e504f4cbf47bf9d7f1fffad8204080214c010028212375fb7f3feff5fedfffbe8a101800101210233d0affe93e7725cff65cafb8914089181282600000803ca7fffff97bfd731a5e240022460480980000000ef9ffbffe5aef7dcef789140983300001826109c0bb36cddefe5bdd3d94f2040060084b0040180040baf7f3fff7f6f7ee617a914090180201402400083ffed7bed95bf7bc2ff6fe3421c60009b80211700f1bfdffbe46fddf0fbdbf809a75c2036e04004203feffffff01bffff3ffefc32691d4805021a156b0fdffcffbda7fdff3ffdfe8992644203484584d61befdfbfef59ff7febef6f6166817080c501c000a4ffe91e313fdfce339f878830030812a2e00000403c1ff7ee7ffff368d631e20000c20488b800000001e6cb715bfd7ef2f54a7802000001fc800018002375fb3e67ffff3ecf7b1e20c0080034a21046210e, 0x41000e43000d5c10bb89ce3f60c46d3801d1a2233f97f7ee395b70e013101dfbff3ddca5067b9def0f1b7efffdafffdfffbffefbf6ec47fbc85d9ef63afbffc6e3ddca0fa91149ffdb3e614a9b86219f000008100024000000000077cffcf7721419ee77bc3ffcdbbfd6ffffbfeffffbafdbb11fcf21767bd8ebafff1b8f67283ea40527ff6df9a52a6f18e67d0038204000000008001001fc3fff79c8dbc71898c0000c910080000100400078f9a77dbfffee79ddeff7dfbf63369e4aeff7b9d7dffe379ace547dc88e4ffffffb8ff7fcbfbdfd77ff486180224c10847403fffffee3f9ff2fef7b5de03f9b7188d303009080fffffdfede7bbbffffff77cff4d4601401ec67283fffff6f3ffeeafff7bdc1c9942013c200616880800001247218474042128febfefdc7236e1c867603fffff7bb01a4cf73bfe1bed97a097fb2463f9d482297f3ffffb6fdef717ffffff6dc6b3dc1fd67693ffff7ee395b70e433f01a0101800009200001000ff9ffdeec06933dcef786f2f7ec67ffc91c7a6320bf84c9dcfe5bf9fedefff5ffdb71acf707d490a4ffffdfb8e56dc390cfc0668404000004010847003f47f7ee391b70e433901803d9311805003009080cf5ef98cffb8239fce6419709b3b9febfe3798dffffffa6e359ea0feb3949ffdb3e617ebb86279f080c4800000000020004007e2fefdc7f3ee1c1a622000320402000004010001dfbff3ddb47067bfdef80c0c810080000300440079d9bf7fb2f7fe7e5dfdefbff86e379ca0fad1159f5ffbf71c8db87009080fffff9fec468b3dcef785f76d89a5fe85187a2123ffff36e379e62ecf7b1c8a3dff9ff77efbffffffffffdfb8e56dc390cfc0580080180220400000003fe7fe7fb11a2cf73bde17cbfe379ffe1471e88c8, 0xba57e1b8d670838a40407fffefdc7fbee5d9efe3bf5a478c0913708423a000500408e030468984271ed1fd9a8c0280390ce40062648805f080181a2022e1df06e359c20e890109ffffff71eeff87f59fa4fae91e30244dc20008000280002384c01e0adbd6faa7fe6a300a00f212140149962016c2006148000d87ecd88d27903a2484207fb70e7edd91ffffbffffe7ffffb91b7cf73bde1fc9b7e697fbbc61e9848fd7fdfb8fe7dcbb3dec77d7fffdc7b3fe1f524293fffffffbfff7cf7fbff1df9230404a1004211e00ffdffffefffdf3dfef7c700fecd4721400c02420040801844011f3080420f9abd9311b47007279c88aad7e1a8d63003ca40507fffffff7fbefdffffffbffa47080012408423e01fffffffdfcfbf7fffffef01fdda8c069018048400000010892c36200000043932c41268408c3d109175efc351a4e007d480a4fffffffef77ff3feeffa7ff48c180224410847803fffffffbd9ffcffbbde9e03fb37188d1030090800000060129854c011085872658824b0811872210375fb262349e00ecb3909ff3fbf71c8db87219e801076e7dffff7fdef70fff7e6dc925fcc118fe7923ffff76a369e42ecf7f1dfffff371acf507f59ea4ffffdfb8e56dc390cfc070048c1000040000040007f80995cff5ff9fedeffdcbff359ff70471e98c8fd7fdda8da790bb3dec77d7ffcdc6b3d41f524293fffffef3fff7aeff7f9dbed038004a9204211d00ff7fffbcfffdebbfdee7680f6ec4723480c024203fffff7bbffe4effffffd9e3df319805047399cc0208102730006d4402118cd3b70c46b3801d520213fffffef3ffff8fff3fd97dd220604a8104000800feffffbcffffe3ef4c76580fe8dc723040c020203ffffe7fbffeacfffbdf95d3fe3598040479888e0, 0xc5ec188da300ba35447052b70c46b1901f520290387bc73f6ac8ffbdd1ffa03d9b1180d203009080cd1ee9cec02833dcee78062650824d481187a212261db862349c80fa901499a3dd39fb5747ffffcff0c5ee1cfdab23fef747fd80be0dc623040c020202aa5f87bb0080cf3181e0148942093d20461e80489876c188da700ba35047052b70e7ef591ff7b83fc397bc633fec08e3d11901cbde39dff60679ec8f80016c188c02001804040072f78c67fd815d7aa338397bc633fec88fbd11d81c99628f7f207e1ee85bef9ff9efc0aa37dcef78872658a3dfc91ba7b21e6ebdf87ff5bcadfb981ea1c99620b7f245e5ea84fdd7ecd89dafb0fb3dec7dd7bf0dcef7947f5a82bc3932c51efe48fdbdd0ff75efc3ffbde57fdee0ff000020471a923c6f303ff7cfecd4601401c867a003932440294000c011001bafd9b1180d207219d80baf7c1b8c46083804040000000008d4906118803fc07f7ee391b7060121001c9962094a0046188840dd7ecd88c0690390cec05d7bf0dc623041e4202800049032d00887380c16fe01b3e61489b82009000ef8db9248008231ccf206eb646804d2c8189e7422eb9684c259420c2900000000408e010468984071f01fdfb8e46dc180484077cfecd4601401c867a0039324402fc400c0d101175ef8371ace1074480840000004708803c05302df80fefdc7236e0c024203be7fe6a300a00f633d401c9962016e2006148800dd7ecd88d27903b2cec27fffffff72b6f9ee77fc3fe2478c0913708423c0000c0000237241846210f0e0cb104a400230c44206e8f66c4603481c867202ea5f86e311820f210141ffffff79fffbc73f9fc8fe491e30254dc2000c0000d0002180010e3859cdfb87fe6b300a08e313181b8bd9b11b4f207069888, 0x1a64a711bfd7cf2b5087cc3b63ccfffbe7d1a863fc1ff7ee395b7060123003cd96e297fabc61e8948dd7ecf98ff7dcbb3dec75d7bf3dc7bbbe1f5206907932dc52ff578c3d1091bafd9f31fcfb9767bd8ebaf7e7b8f677c3ea40526ebf66c47ffc85d9ef63aebdf86e3ffca0fad01583cd96a097fa2565ea94ebaf7e5b8de738beb50d70f36588a5fe95197a213375fb366379ee2ecf7b1c1c996e0b7f2ade1ea94bdd7ecf89fbfd4fb3dec78726598adfcb7387a2126ebdf8ee7dfdb1fa9014bbafd9f33b4ff9f67bd8fbaf7e7b9d677cfea50d387cb70e7601019ee73bc0391284126e408c3d10901aed8311b4601767ad8e0af6e188d23203ea4052072418021fc81107821203932c4126e408c3d10919afd9311b4701767bd8eaaf7e1a8d23203ea405207f418239fc91f3fdbdff3e7ba73b00a0cf73bde01c9942093720461e88489af6e188d27203ea405267ff74e7eddd1fffffffebe5f87bb0080cf739de01c8942093f20461e88489d76c188da700bb3d6c7072000000080010002000380080100000883010817defc379bfe547de88ec0d000000000002108600062000000d08010182020290080004840082800001e99628f7f207e3fef5bffe93e7725cff65cafb8f7cffcf7e0d51bee77bc43b32c51efe48dd3d94f375efc3ffafe56fdcc2f501a0000000000010838000c0002100000828518c004800000000020c24a0c01400000000400c00024ffe91e313fdfce339f8787365882dfc91797aa53f75fb36276fec3ecf7b1f75efc373bfe51fd6a1af0016e1cec02031cc6078000b60c46d1804d1a823b807f66a300a0060121001c1962093520461e8848cd1ec988da380bb3de47554bf0d4691901f520293f97fffffffffffbdf1fe1c3de39d80406798c8f0, 0xef9ffbefe1ac77dcef78872659a3dfca3b87b2967c78438c0953700422e01e3ffbff7ffffbbe7f7bfd1724c885a7908b39ac75879a05c2b39407100293c6fffffffbfff7ffefffe02f9f7180db83009080e197e9eec02831dceb78689b66c46d3c84d9ed63ac2df86e349ca07a90149e3669d7080db81211780f1b34efa406dd0d0abd878d9a75c2036e4584de1bc6cd3ae101bf03c22f49e3269df480dba1a156b0f1334eb8406dc8b09ac37859a75c2037e07004293c6a478c0913700422e01c33fb3d5805023a1d6b0d13ecd88c06909b0dac3585be0dc623140f020293c6ed7bed91bf73c2ef6fe36699d480d231e177b6f1b348fa406a90f0ab5a6e9f66c4603485d86f61aeadf86e3018a0fa10149e37fbff780dfbbe1f7b7f1b34cb8406b88f09ad376cfe4f5601409e877ac2e3df06e349ca0f890149e37f9ff780dfbbe1f7b7fdbfcffbc06fdff0ffdbf8dbe7fde237eef87dedfc6ff7ee391b706432f01c3021040001000211600f19fdffae46dd1d0eb58689006000024800845403c4ff7ee391b726c36b0d82249110805001211480b0a10030004080000000785fefdc7237e0f024292824d02a10080030001412064811080c001400084ef9ffbffc02ef7dcef78dd7bf1fdeb3b6bf530ad439008010fe40883c10903cfdefbfffefffdee9ff106006103f55c8231087072408001fc801018202041801840f957208c421de0d23c627fbf9846310f106004003fd1082310870f340b0812a2e10002403f9fffef7ffffbebd739e38d90a0134a21646a90e1a64a1109652832a40020f340b089febe7118a43c41801040794e208c421c189902017f20060688089876c198d67283a240420e364388dfebe791aa43c29128402fe400c2d001130ed8b11b4e21746a18e, 0xc4c9104bb902307442427a40f001286a10847c03fd7ffffffff7fe7fffb69e19728d00106639de504d4c8d009a190b13de8527a40f2396c6bf0adfd6d3c32fd1ea635fc77feb79a3dbf9fd35aff2bffdb4d4c9f47bb9d7f17ffadfa8fefdc72b6e0c867e03be7fffbb84b5cf73bfe09e997e097f3ac63f9f48dd7edf88fb7d4bb3dfc777cffff77016b9ee77bc13932fc12fe758c3d3091bafdbf11f4fa9767bd8e4f4cb946bf98331fef2c2284040000040008470013d32f412fe64ac7f7a95e7423c604a9b80211700f3bfffffe5effdfcfbfbf1c9bc772014186e55bc2cacd82e1118a03a00149ffd27cee7fbffcff7f7f32e116302545c0000180797ffffffffffef7bcffcc00458c09117000000007ddb6eef7faffedeeb7f024030043f90200f00245d7bfbfffffbfff7b8ffccb8480c0594a01a800481c8060087f20441e08482edff3ffffb6ffef757f9140993b12827826109c03920c010960088301080450264ec4809e0984270f2893e7725cff44c29389140983312c01826109c08a04c1d8100ac13084e05d9224604a0984000a00fedffffffffff7cf6d7c9746d8b3400019a6329c0ab1684c2584a0d2900401c1962094b0046188840aa97e1b8c42283c840501764993b92c37b26129c4ba36cdde961bdd3194e3552fe3dd80406798c2f00a44b104b790230e4020554bf9fff2d37be630bc4ab16cddede5bdd3984e3e53fbf71cadb83009280ef9ffbfee52cf3dcef781766d99a5fca7187a2922ebdfcee3dddb0fa90549df3ff7fdc859e7b9def02e4db334bf94e30f44245d7bf9dc7b3b61f520290bb36c59afe40cd3d94f175efe3fdace567dcc2f4ef9ff9eee5a833dcef785d7bf8de7bf951f720393be7fe7fb10aacf73bde05d9b62697f25469e8868, 0xa04a100840003084000042240804b08018120003e92478c09137080020000b40008e130478eb6f7fea1ff9a8c028038848406c2f66c4693c81c124203e936fcc2d9770c29200014894201242006148000cd5ec988d2380392ce40752ffcd46b1c01c5242033c7ba62300a00e633901b4bddb11acf207149080cf5ee988d638039ace407d2fefdc7236e1c024203bf7fe7bb10a0cf73bde1befd9b11bcf21767bd8ef5bffffffbfffdffffff850000000000010000003e87ffee391b70e212101ebf6bdfefffff9ef7fff9876c188c060038040404c3b60c4603001c02020039324402dc400c091001302d831180c007008080084c9100b610030240007c3fefdc7b3ee1d124212215b062348c00e0901001c9962092420461c88409856c188d270038240404f3f68c47bb801d122212797bc633ffc08e3d1191ffffbf71cadb87219f80880000000000020000007c0fefdc7236e1c024202005b06230080060101011cbde319ff60471e88c877e93e773fdffc7fbfbf842000000000010000003e17f7ee3d9f70e09210010090201000006008000f7bb7eff6deffcfdbfffb3c49c330004182e579c1bf36fddefe7ffd7ffef7eb523c60429b80211f00f5bfdfffedeffdf5fffff2cdac772014186a57bc354e9322121a422c67b1cbed97eaf7fbffe7fff5f55680c001a5908339e87072418021dc81107821213d7bff3ffefdfffffffe8a103c00421a80211f0045081e46210d7014afa822840f001486a408cfc2839204010b600881410908a103c8c401ae0295e5045081e00280d48119e857a848f3b96e6fe0adfd6d14206118a620c056bcb08a10388c1012702b7f5a0e0cb104a980230d4424668f66c4641485c8ef62914207010a624a0567a959a3db39d80506729ded0, 0xc0080800000800000800672f7cc67fdc11c7a6320ff84d9dcff5ff9fedefff5ffd371acf507d490a48c1ec188c020038044400626408040000180220003132040200000c011000189902012420060488000c0c81008000030044007e248f181226e100060000e80811c0608f1f2ceefd83fb351805007009880b857c1b8d67083824040042640804908018120003f1367cc2f9770c0d301155afc351a460079480a00c4c8100921003024400762fecd46d1c01c1a6223f17f7ee391b70e013101dfbff3dd805067b9def0f3b7fffffffffdfffbffdf7ff0dc6b3941f522293ffb67cc295370c433e0018100000000004000800fc1fdfb8e46dc3804c40000640804000008020003cfcdfbfdfffff3feefff7dffc371ace507d488a445083e473b9f7c7fbfbfa2840f239dcfbe1bdfd7d1420f91ca63df176fef7ffff937188d107219c8045681e473b9f7c37bfafdd208018022041000000116a0791ca63df1d6fefe8f107c8e531ef8bb7f7bbe491030254082000400570ff8d6601011c6223010680390c003d71c2ee6f38bd8311b4e007068888be5fd1b8e560838044405f0ff8de623051c622303f47f26e311a20e43390178bf8371bce107068888ff9ff9fec468b3dcef785f26d89a5fe85187a2123f5ff36e379e62ecf7b1caa503cae539ff86b7f5f45081e572d8ffc15bfadd54be0d4601001c020202aa5f06a300800e0101001c9962014a0006108800a817c1a8c02003804040050658805200018420003ea7ffee391b70f2121401c994201342006168808aa17e1a8c02003884040576ff8d4729001e422282b97fc6b3fec08e3d1191142dc31180400710808065891e77298ffc55bfbd8522408042000180200002912840210000c210000148902012c2006048000, 0xbefff1b8d67283ea44527f2ff6dc6f3cc1c5a6223be7f26a300a00e4339001c9902013c20060688080e4ca1009610030a4400768fe4d4601401c8672003132040278400c0d1010149942012c2006148000fe5ffdbcfff9a38f4c6408300b2b9febfe1398d7c39200000100008001001fcbfff71fcfb871698880e0ca10080000308440078d9af7fb0f7fe7a5dfdc8a04c9dcfe5bf1bcc4fe45c264ee7f2df8de637fdc480c00004902000c0011d0993b92c37e3e59ddf792070009524080030019c3df3198050471898c021a102730006dc70b39bcd2b70c46b3801c520203797b762395a40e013101bc3dfb1980d2471898c0ff9ffdeec06933dcef786f265e825fec9187a6123ebffb6e359ee0fa9214865426cee4b8ff8d86377228136772d87fc4d31bde68f64c4601401c8672033432240200200c4338000000408e352478de607ff01fdfb8e46dc1804840072648805280018022002ebdf06e311820e0101019a3d9311805007219c80cc1ec988c02803804c407fffefdc72b6e1c867e03f42478c091370842380005c0408e372478de637f0c0c9100a400030044005c0be0dc623041c020203207b262300a00e012101fa3fbf71c8db87219c80ffffffbcfffde39fcfe467a40c001284010847003fd7ffef3fff78e7f3991803db311c8500300908030a106730047dc60319bc52b70c46b1801c5202033d7b662394a00e4339019a3db311c85007219c80ffffffb8f77fc3facfd27ff484180224410847003fffffee3d9ff0feb3949e03f937188d103009080fffff9bcfffaa3ffce76072650804b080185220000000591ca615f014c6b7fa3fbf71c8db87219c80cf4cb904bf98231fce24197bfbfffffbfef7b8fffffffa6e359ea0feb3949ffffbf71cadb87219f80, 0x106026573fd7fc6f30bff7048c1000040100060004780194cff5f71cece7e25c04cae7faff8de637fee4db924bf98230f4c247ebfeed46d3c85d9ef63bebffe6e359ea0fa92149df3ff359805047b99ce0cd1ed988c0280390ce404c3b60c46b3801d120210c38419ccff5f718cc67fe366ddfeb5fff9ff77fffe5fffbce56de38c4c6078d9a77dad7fee79ddefff97f7ee3fdf70e0d3111e366ddfe81dff9f977f7fe5fffb8f77dc38a4c4078d9a77fa477fe7addfffb97f66a394a00e0131019e3db311805007219c80208122770086f44c2138cd3b60c46b3801d120212ba7fc6a300800f21114082001c8e111af82b775b9c7ec188d27003a24442081003088d6be6118843f357b262300a00e43390155afc3518840079080a001a020471a923c7fb3bfffefffff72b6f9ee77bc3b87f66a300a00e013101feffbf71fefb9767bd8edc5ecd88c06903804c407f7fffdc7bbfe1f526292e95f06e311820e0101001c102000480004000800f1f34efb5bffdcf3bbdf862408001200010002003cecdbbfd07bff3f2efee14902000480004000000f5b34eff49effcf5bffff7cffcf7721419ee77bc375fb7623f9e42ecf7b1d75ffe371ece507d480a40e4810000000020004007f2fffde7f3ef1c7a6323c6cd3bed97bf73c2ef6e1c902000080004000800fe5fffbcf67de38e4c6078d9a77db4f7ee78ddefc3832440200000c0110001c1922010000060088000e0cb1008000030844007f048f181226e100060000780010c6e4871cece7fb83d9b1180d207009880ba17e1b8c460838840400606488040000180220002832c40200000c210001fc1b7e69489bc61898409a76e188d27003aa40427f0fefdc7236e1c026203c7dfbffffffff7ffefffbefdbb11b4f21767bd8e, 0xffe91e30244dc2108f00072658825b0811872210375fb362349e40ecb39081c192201480006008800ba97c1b8c46083804040003000008dc906118843c3832c41290008c311081ba3d9b1180d207219c80ba97e1b8c46083c84050003b70e7edd91ef7b87fffda478c0953708423a01de3ff359805047399cc0ba77e1b8d67083aa404200d92065a0110e7859edfb836e49200208c313081b8991a0134b206069808ba45a1309650830a400000db70e7ed591efff9fffff7ffffb95b7cf73bde1feffbf71fefb9767bd8efeffffb8f77fc3ea4c527ff48f181226e10847403be7fe6a300a00f6339401c9962017c20061688080c4c9100a400030044005c3be0dc623041c0202000a00811c0608d13084e3da3fb351805007219c800c4c9100be10030344045c3be0dc6b3841d1202100a5b873f6ec8f7bdc5fe149922014800060080000500004709803c15b7adf54ffcd4601401e4242802932c402d8400c290001b0fd9b11a4f207449084fe5fffbcfffde38f4c647f2fffde7ffef1c7a6323f97ffef3fff78e3d319175efc351ace007d480a4dd7ec988da7803b3ce46668f64c4601401c867202aa5f86a310800f210141dc9230404a100400180011a006530047dc70b39be62f64c46d1c01c1a6222a95f86a358c00e2901001c9962093c20461e88480e4cb1048000230c44205d7bf0d4603001e4202803932440268400c0d101175ef8351a4e0074480840e0cb1048000230c44205d4bf0d4603001e4202803132440268400c0d101170ef8351a4e007448084fe5ffdacfff9238f4c6407265882420011862210375fb262301a00e4339001c9962012c20061488000e0cb1048400230c44206e8f64c4603401c8672002932c40258400c290001fcbff379fff1471e98c8, 0xdf7edf99ffffcfb3dec78e3402000d2885118a43afbffdee7ffdf3fad535ffcffbf71cadb870099801c6806113fd7ce2314878d3003089febe7118843c79a05000fd44288c521c1c9942093720461e88488af6e188d23203ea4052468b60c4601001c8632013d20f91cee75f87efeb61a2d8311804007218c800c0000000000020004007ff49f3b9fefff3fdfdfc3bb2c51efe48fdbdd6ff75efc3ffbfe57fdee3ff0196e1cec02031dce378009b60c46d1804d9e963802db862348c807a90148020000000000002104000016c188c02001804040600f64c4601400c024200303284126a408c3d1091102dc311a46407d480a40c1ec188c02003804440060f70e7ed591ff7ba3fe205b062300800e0101001cbde319ff60471e88c80e4cb147bf923f6f743fdd7bf0ffef795ff7b83fff97ffef395b78e313181fcbfbf71fefb87069888fe5fffb8f77dc38a4c407f2ffed66d3c91c7a6323f97fe6f359e28e3931801c9962094a0046188840dd7ecd88c0690390cec05d7bf0dc623041e420282ebdf86e359c20e290101df3fb351805007219e800e4c9100bf10030344045d7be0dc6b3841d1202103932c402dc400c291001bafd9b11b4f207279d88baf7e1b8d67083ca4050072658825f881187a2122ebdf86e359c20fa901481c9962096e20461c8840dd7ecd88d27903b2cec2072648805280018022002ebdf06e311820e010101df3ff359805047399ec0baf7e1b8d67083aa404277cffcd4601401ec67a803932c402fc400c2d10101c9922014a0006008800baf7c1b8c46083804040072648805280018022003ff2478c0953708423c01babd9b11b4f207279c88bad7e1b8d67083ca40507ff48f181226e10847c003932c412f8408c3d109175efc371ace107d480a4, 0x45081e00210d40108f8022840f001006a0084700114206010a62080563890181922095300460a88484d481e47298d7e15bfada6864480400401886700134327d1ea635fc57feb79a3dbf11c25a87219f80cd1edf88e02d4390ce4027a40c231284190a579431469222100a0024239009e9038005a1214233d0af51fdfb8e46dc190ce4027a65c825fcc118fe7123cf8478c0953700422e01e7fffffffffffbfff7ffb2f360b8567280ea005271cbfcf7601418ee75bc2cadf86e359ca07a901481c8060087f20441e08483efff7fffff7ffef75ff872418021fc8110782123cba4f9dcff7ff1bce6fe7dd22c604a8b84000b00feffffffffffffef7dff9d72d0984b2941b520090fba4d9dcff5ff9bcd6ff602faf71c8cb830080800a44b104bf90230f40241d72dbbbdfebffb7b8dffcbff7ee395b7060127007ddb6e697fabc61e8b48baf7f7b8f777c3ea41d21f26db9a5feaf187a2122ebdfdee3d9df0fa90149fd927cee4b9fec985a712e8930660000324c25385f7ff9fffbfb7bf732bd7fb7f7ee395b70e013501dfbff7ffcb5defb9def12e8932772586f64c25389560993b92c37b26109c4bb24c1989400c93094e175efe379ffe547de80ec3eedb134bfd2a36f443607265ba3dfcabf87bad6f45db362369e426cf6b1d61efc371ace503d480a4f1b34eb8406dc0908bc07889a75c2036e04845203047b262300a006432901e366917080d501e114a4b8b7c1b8c06283e0405278dfe7fde037eef87dede825f06a3008007010141206d831180c003408084c116c988c0280190ca40608004000004000845003c47f7ee391b706432901412fc3518040039080a09036c188d27001a24042400920442010004000202ebdf9fef59df7fa9c76ffcd23c627fbf9c46390f, 0xce481800250802000c0018d083398023ee3859cde295b862358c00e2901019cbdb311ca5007009880ce4cb904bf98230f4c247d7ff4dc6b3d41f5242903032040200000c0110000740408e372478ff677f0c0c8100800003004400060640804000018022003f02478c091370800300007c0408e372478ff677fb817c1b8c46083804040040640804000018020003f0367cc291370c013001f83fbf71c8db87009880f3f7fffffffffdfffbffdf7ff0dc6b3941f5222911420f91cee7df1fefefe8fd07c8e773ef8ff7f7f8c1ec188c020038044405e0fe0dc623041c022203f47f26e311a20e433901502f83518040070080808a16c188c020038040403ad48f3b94e7fe3adfdfc2912040210000c01000010090201080006008000c81ec988c02803804840652f74c46b1c01c5242033c7b262300a00e4339019abd9311805007219c8005a020471b923c7fb7bfe7af64c4621401c867203e87f7ee391b70e012101302d831180c0070080808856c188c02003804040440b60c4601001c0202003932440294000c01100010192201480006008000f81fdfb8e46dc3804840440b60c4601001c020202397b462394800e011101ffffbf71cadb87219f808e5ef18cffb0238f44647c2fefdc7236e1c02420020000000000008000001f03fbf71c8db87009080f7fb7eff7ffffcffbfffbff6dfbbdfefffbfffdfdbf24f9dcb63ff976fef7cb3ff3dd805063b9def0d53ecd88da7909b3dec72fb40f2b9fefff1bdfd7f347b662300a00e433d019a3db311805007219c80ff491e30254dc2108f807fa48f3b96e6ff0adfd6d3c2061180020c852bca09a901800101214233d0aff5fdfb8e56dc390cfc0668f66c4601481c867603347b362300a40e4339009e103c8e531afc2b7f5b, 0xb0f7c1b8d67281e2405270cffcf7601418ee75bc344fb362369e426cf6b1d616fc371ace503d480a4b0b7c1b8c46081804040584be0dc623040e020282c0df06e3118206810109616f837180c503c080a4dd5ecd88c0690390ce406e8f64c4603401c8672004b80995cff5ff1bcc6ff9a3d9311805007219c8030e126773fd7fc6f31bf860648804000018022003f97f7ee391b70e013101fcbfbf71c8db8700988001e020471b923c7fb3bfff2fefdc7236e1c026202c2df06e3018a0781014845c264ee7f2df8de637f32a136773fd7fc6f31bfff2fefdc72b6e1c0262003932440294000c01100175ef837188c107008080baf7e1b8d670838a4040072658805b880185220003932440294000c01100175ef837188c107008080ff491e30254dc2108e005d2bf0dc6b3841c520203ffa478c09137084238001c9962016c20061488000c0c9100a400030044005c0be0dc623041c0202000b80811c6e48f1bcc6fe18192201480006008800b817c1b8c46083804040640f64c4601401c024203f97ffef3fff78e3d3191102d831188400700808030a126771ad7fc6f31bfc52b60c4621001c020202307b062300800e0111019a3db311c85007219c80fe5fe9b8d678838a4c400726408042000180220003932840258400c291000181902010800060088000a4ca1009610030a40007f2ffcde7ffc51c7a63233032240200200c013001febfbf71cadb87219c8002f6e1cfdbb23def71ffff2fefdc72b6e1c026203c6cdbbfd6bfff3feeffffebfbf71cadb87219c80cc1ec988c02803804c40060408001200010002003cfcdbbfd6ffff3feeffe1c900000080004000800fe5fffb8f67dc38a4c4078d9af7fb4f7fe7addfff3020200000200800300067c26cee7faff8ff677f, 0x174af837188c107008080b2f7e1b8d67281ea4052608f64c4601400c865202c05f06e3118206010101fcbfbf71c8db87009880b0b7c1b8c06281e0405201f010238dc91e3fd9dfe205b062300800e010101f03fbf71c8db870090807fe91e30254dc2108f803ff49f3b9fefff3fdfdfd342020000020084238009a103c8e531afc2b7f5bc51ec988c0280190ce4027a40c001284010847002cbdf86e359ca07a90149fdd27cee7fbffcde7b7fbefff7fffff7ffef75ffff7fefdc72b6e1c026e00eb84d9dcff5ff9bcc6ff002d83118040030080808016c188c02001804040008b60c4601000c861202aa5f87bb0080cf3181e130ed8311b4e01746a08eef1fd9a8c0280390ce40668f6cc4601401c867203b47f26a300a00e433901babd9b1180d207219c80bad7e1b8c46083c84050778fecd4601401c867202e9df06e359c20e890109656fc37188c503d080a4]
def NW : Nat := 1121
def DR : List Nat := [0x1e000801405f005017805c05d017003805c00a017000801403b00500e803803900e003803800a00e001809c09d027003c09c00b027001c09c00300501cc01407200401cc01007201c01c407000601c000801405700501580100570040158054055015002805400200500cc01403200400cc01003200c00c403000a00c0018010093024024409000b024001c090003005022c01408a022022408800b022001c088003005013c01404e004013c01004e003013c00c04e013013404c00200500ac01402a00400ac01002a00300ac00c02a00a00a402800600401fc00c07f01f01f407c00701f000c01407700501d800c07701d01d407400701d000c01406f00501b801006f00401b806c06d01b001c06c003005008c014022004008c010022003008c00c022002008c0080220080084010063003018c0080630180184060003005016c01405a003016c00805b0160164058003005014c014052004014c010052002014c050051014000c01404b005012801004b004012800c04b0030128048049012000c01003f00300fc00803f00100fc03c03d00500dc01403600300dc00803700100dc03403500500bc01402e00400bc01002e00200bc00402f00b00b40140270050098010027004009800c0270030098004027009009401401f005007801001f004007800c01f003007800801f002007801c01d005006c01401a004006c01001a003006c00c01a002006c00801a001006c00401a005011c014046004011c010046003011c00c046002011c008046000011c00004600501ac01406a00401ac01006a00301ac00c06a00101ac00406a00001ac00006a005021c014086004021c010086002021c008086001021c004086000021c000086005026c01409a003026c00c09a002026c00809a001026c00409a000026c00009a004029c0100a6003029c00c0a6002029c0080a6001029c0040a6000029c0000a600500540140130050048010011005003c01400e004003c01000e003003401400b005002801000b004002800c00b0030028008009005001c014006004001c010006003001c00c006002001c00800600100140140030050008010003004000800c003003000800800300200080040030010008000001000000000000000000000000000000000000000, 0x205d801417e00405fc00c17e05f001807c01b01b006c05001b012006c010193003064c008193001064c00c18b002062c00418b002060c00c17200205cc01422a00408ac00c22a00008a801424b005092801024b004092800824b002092800024b000092800826600209fc09404605b002808c046027011c07004600c0118014156004055c00c156055000815c00a057000807c04701b011c00c14e002053802c047009011c01016b00305ac00816b00005ac00c163002058c000163002056c00015b003054c000153003052c00814b0030a3c00828f0050ae80102bb0010ae80002ba0040bbc0102ee0030bb80042ee0000bb80a006a02501a806406a01001a808c06a01701a803806a00504f813c00e04f001813c00202701ac05406a00c01a813400604d000808806b00801a800c12e04b000805806b01401ac03406b004050c01413200404cc01412a00404ac00c12a005048801012300304880041220030c7c00031f0020d1800835f019021811c00a017021809c087013021801410e004043c10c006043000807c0870080218008106041000804808700203f80040fe009021c01c087004046c00811b001046c00011b002044c004113000044c00410b000042c008103000040c0080fb00103ec00836f0010dbc00838b0000e2c0043a70000e9c00c3ca0020f280043ca0000f280f400a03b00280ec00603b000807c09b00303780080de037000805009b00303580080d600103580140e200303880000e300303680080da00203480083db0050fcc00c3f30020fcc0003f3005102800c40a001102800040a005108c008423001108c000423023029805c0a600403180c400a03100180c400200402fc00c0be02f00180bc00201b029c0100b600302d80080b602d00080500a7012029c0100ae00302b80080ae00102b80240a7002032c0080c300302c80080b300202ac00843f003114c008453000114c00847b00111ec00047b002123c00048f02802840a000e02800280a00060280008094095025004809400a0250018094002020020408001202000380800060200008064065019004806400e01900280640020100104040012010003804000a010001801408f005023808c08d023002808c006023000801407b00501e807807901e0038078006, 0x112112401440610110143ec3ed0d2002c3480070d2000c00c2960030b482d00020c80c8448448500411cc470471004111c44444500410cc43043102201fc00c2ea0ba0ba42e80020030b982e42e50b900182f02f10bc00182f00020bd0bd42f400f0bd00382f40070bd00182f40030bd000801441e10710740143ea0fa0fa40143d20f40f4400c2df0b7001c2dc0030050e180103870e10e1401436a0040dac36836902801b806406e01001b80142c20b00b042c00060b0000805c06e00e01b809c06f0ad00080102c70b10b142c40070b1000c078022003085800821600209e800c1fe00207f80082620020a8c2982990050a480102930030a4829029111b11b4418419005100840040100509a800c26a09a09a426800201f016c06c05b00309cc00827309c000c3a03a10d90d940a0052020014825c25d097004825c00a097000804005201e01480142570050958254255095002825400200e014809c053005093c01424e004093c01024e093093424c00201f014c074053005091c014246004091c010246002091c008246091091401025b002096c258259096000c014253005094800825309409442500030030be80a004a025012804004a023012801423a08e08e423800e08e000803804a027012c23000200c012808804b00408fc00c23f08f08f423c00300508bc01422e00408bc01022e08b08b422c00311f11f4468469110110405003f10510540143fe0ff0ff43e43e5005080800c202080080420000601f00dc06c03701400dc048037003082c00820b001082c39c39d0e00e040a002e01900b81f400a01700b81ec00a02700bc0081e201e00b807c02f00207ac00c31a0c60c640a00260250098064026023009805c02600507481d01d107400381d0006027009c05402607200180880270030708058027014009c0101d7003075c0041d707507540141c6004071c1c41c5028007809401e06e002808c01e06c002809c01f01c00781a800a01e007807c01f00206bc0141a700506980101a700406980081a7069069401419e004067c00c19e067067400c19a002066c0141be00406fc00c1be00106f80081df00107780081fa002084c0a001a025006806401a065002808c01a017006809c01b01c006805401a0610028184006013006800c176, 0x527e89f89f927e000807c25300227fc9fc0030f101289b49b502808b804022e005267899c99d267000803822e02708bc0109a326826849a000329d29d4a58a59080014822c037014082c3bc02e0032ea8a38a390970098254026074014825002700323088c400623223240501d700422ec3c401e0bc00780a01a6220002887800a027069c0781a601f069c01487700221dc01086b0052188010863218218400886f01f066c00c8be00122f807c1df0031f3800c7c20051fd840c01b0031fa87e80060041fec7d40061f200182c401b097006825401a09300680087e208f006c17c05208b006c050193014062c07c183003211807c1730041eec0087bb0052658010997000265800c9ae00026b80089f6002282c7a000a027092c0147920041e4c79000201f092c01078a0021e2802424b0041e7c00879f0001e7c0087970001e5c40c0470031d287480030041d8c15c07f0b1011c1d404701f056c00078f0021e1c008a170012c18000b0609701a825406a04f014824406a19f000825006b0031aa80046aa0031b68014662004198c00c6d60011b5800c65200028fc40c087186001c618006186000c01062b08f021c1d408701f040c00857a15e000800c56e006038c00c5a20031568014a63002298c000a6300332e8004cba00032e800c53609502980104e200213884e000200313f822c0a700313380084bf0022a0c000a8302501e806407a01001e807805601e00c842800a10a001842800210400083f800e0fe00283f80020f800283b40060ed000839800a0e6000837c00a0df001834c00a0d3000833400e0cd00082ac00e0ab002827400a09d000820c00a0050eb83ac0060eb00080143920e400283900020050dd837400a0dd001836000a0d800083c43c50f100283c40060f100084244250050cb832c00e0cb00083c03c10f000383c00060f0000840c40d103003c40c007103000c0142a60a900382a400a0a200282880020ef0ef43bc00e0ef00283bc0020fd0fd422000a0ee0ee43b800e0ee00283b800611d002c44c00b10e002c3240020c100182d80060b600080143420d00d043400060d0000829c00a0a100282840020d5002835400209b002826c0020cf002833c0020e3002c21c00a087001835000a08100282040060ce002837000b, 0x10200023b000086e4052385000801101338a0008fc0fc10034488010f470053ce807c86f1fa01489a001b0033cb807c7bb0003ef840c24b3a5000c010ea3075092c0506aa003383800cdba003124800449232c003800cb560032518b880062e20008b8000e2e000087ac0021bc00086e400e1b900186e400219d000866c002199000869000232d001894c0063243244b580062ec2ec400cc8e0042d3c010b432c22c24010ad71a00008ce0ce12e52e5425c07a29a0028a680022930008a2c00a2800028a000020052918a440020052898a2400a2840028a100022942944a5000a29400083b805229f002ca3000228d28d4a340020b901482dc05301e0918008982002281800895600227c8008a230f0014840c0532992994010a7b29e29e42f40530bd0148014a5e2972974014a1a004286ca18a1900529b8a6ca6d]
def PW : Nat := 81
def drvAt (i : Nat) : Nat := fld (DR.getD (i / 256) 0) 26 (i % 256)
def p1At (i : Nat) : Nat := fld (P1D.getD (i / 64) 0) PW (i % 64)
def p2At (i : Nat) : Nat := fld (P2D.getD (i / 64) 0) PW (i % 64)
def chkW (i : Nat) : Bool :=
  let d := drvAt i
  let a := (d >>> 2) &&& 4095
  let b := (d >>> 14) &&& 4095
  if d &&& 3 == 0 then p1At i == projBit r1sG (wireAt i) && p2At i == projBit r2sG (wireAt i)
  else if d &&& 3 == 1 then decide (a < i) && wireAt i == negD dom_63 (wireAt a) &&
    p1At i == (p1At a ^^^ mpG) && p2At i == (p2At a ^^^ mpG)
  else if d &&& 3 == 2 then decide (a < i) && decide (b < i) && wireAt i == andD dom_63 (wireAt a) (wireAt b) &&
    p1At i == (p1At a &&& p1At b) && p2At i == (p2At a &&& p2At b)
  else decide (a < i) && decide (b < i) && wireAt i == orD dom_63 (wireAt a) (wireAt b) &&
    p1At i == (p1At a ||| p1At b) && p2At i == (p2At a ||| p2At b)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem chk_all : span chkW NW 0 = true := by decide +kernel
theorem hd63 : dom_63 &&& mask256 = dom_63 := by decide +kernel
theorem hrs1 : ∀ r ∈ r1sG, dom_63.testBit r = true := by decide +kernel
theorem hrs2 : ∀ r ∈ r2sG, dom_63.testBit r = true := by decide +kernel
theorem hmp1 : maskP r1sG.length = mpG := by decide +kernel
theorem hmp2 : maskP r2sG.length = mpG := by decide +kernel
theorem pOK (i : Nat) : i < NW → p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hc := span_ok chk_all i (Nat.zero_le i) (by simpa using hi)
    unfold chkW at hc
    dsimp only at hc
    split at hc
    · simpa only [Bool.and_eq_true, beq_iff_eq] using hc
    split at hc
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨ha, hw⟩, h1⟩, h2⟩ := hc
      have ih' := ih _ ha (by omega)
      rw [h1, h2, hw, projBit_negD hd63 hrs1, projBit_negD hd63 hrs2, hmp1, hmp2, ih'.1, ih'.2]
      exact ⟨rfl, rfl⟩
    split at hc
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨ha, hb⟩, hw⟩, h1⟩, h2⟩ := hc
      have iha := ih _ ha (by omega)
      have ihb := ih _ hb (by omega)
      rw [h1, h2, hw, projBit_andD hrs1, projBit_andD hrs2, iha.1, iha.2, ihb.1, ihb.2]
      exact ⟨rfl, rfl⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨ha, hb⟩, hw⟩, h1⟩, h2⟩ := hc
      have iha := ih _ ha (by omega)
      have ihb := ih _ hb (by omega)
      rw [h1, h2, hw, projBit_orD hrs1, projBit_orD hrs2, iha.1, iha.2, ihb.1, ihb.2]
      exact ⟨rfl, rfl⟩
def decW (i : Nat) : Nat × Nat × Nat :=
  if i < NW then (wireAt i, p1At i, p2At i)
  else (wireAt i, projBit r1sG (wireAt i), projBit r2sG (wireAt i))
theorem decW_eq (i : Nat) : decW i = (wireAt i, projBit r1sG (wireAt i), projBit r2sG (wireAt i)) := by
  unfold decW
  split
  · next h =>
    rw [(pOK i h).1, (pOK i h).2]
  · rfl
def NN : Nat → Nat
  | 4 => 293
  | 5 => 2595
  | 6 => 3930
  | 7 => 1289
  | 8 => 53
  | 9 => 1
  | _ => 0
def SW : Nat → Nat
  | 4 => 57
  | 5 => 57
  | 6 => 45
  | 7 => 33
  | 8 => 21
  | 9 => 9
  | _ => 0
def SB : Nat → List Nat
  | 4 => [0x1436dc100000000a21fe080000010c0052140000007440d3820000bd2ec0b9818001ee80a005c0c0000002f511e1400000017a8670a000000014440c100000005ea0a4280000010b8052140004da17202903000000387383c100000022b00a60800005002cb8e060000000286eb820000000922e3850000001d2805e080000002f50ae140000004647c30a0000bd00b0928180005e80a06340c0002f42e4b96060004da4d4029030000003cd014c10000000fd00a6080000001a4dad44000464028017030000002320928500000000a21d6080002f40507ba0600000002836b820000bd0144168180005e80a0f140c000fc0fb80520600000017a70f0a0bd0b90140290200000000a22de080002f4a342e606000584172029030000003870294500005e80a029c0c0000000510e3040000007740d3820002c22bf01481800000000226e240000002f511a1400000017a7c10a00000001445dc100000022700a42800108c2f40501600017a0281cf030003c701400641800000136972c28000000e9409a1400000000e70f820000bd014415818000000fd049608000424b08050160007e00280520b0000bd2e53db818000000031c3e0800099c05047e0600000002885f0a0000bd2ec029058000000490dae08000000e9478b0400002837036b030000003b321b9100000022900a608000000b08bb21400017a3c412503000000014384c100000022a00a60800000005112f0400000017a7bd0a0000003c70144500000000a1fc4280009b40500a41600017a172029030003f00140078180005e80a173c0c0000506a80a5060000000d270f820000bd0140f9818000000001c3e24000f0c05001a060007e002800d030000bd2ec2ea8180005e80a082c0c0002f4bb001e06000000028711820000bd01405c8180019585e80a40c0002f4afc0520600017a02852d030000003c0014c100005e883005c0c0002f4b940a41600000089e74b820000bd2ec0068180005e93500a40c0002f40503820600000089c1250a000014375026818000001e500a6080002f4888052060004da02800f030000bd014441818001e900a003c0c0002f405047e060006ce0d20528300026d014006818000001db00a608000fc00501a6060000007860290a0000003f0014850000000002286240000008c8f821400017a5ca00f030000bd246014818000fd00a01340c0000000510e70400000017a5d90a0000003990148500000000a1c4e080002f4050ba20600017a5ca00d030000b90142e38180005e94681482c000b080500a416000000028789820000bd01421b8180022b80a10da0c0000002e4e970400002836a04d030000bd11b00b8180004b85e834c0c0002f42e424a060004da0280d30300000026d014850000001e900a42800000002ce1f040000000288a3820000bd0ee01481800000000229e240000000506ab0400000037070f0a0000bd3ee014818000001191ef4282f405001c0a4080001fa4da0280b0000003871b5c100005e84a834c0c0002f4a3401e0600000017a5cb0a0002c20140078185e80a0030148100002f4a3401a0600058402800d030000bd442007818001f800a005c0c0002f405110e060000006ce0d3820000003f009285000000176171c28000000f140530400017a5d801703000000000459d080011900a08fc0c000000050e43040000007660d3220bd0140690290200005e80a01482c0002f4a341a6060005840280d3030000000bd28d8500000016100a4280002f43ec01e060004da0280170300000026d092850000001191764280000002f505e1400000035412582000000014383c100000005ea1bc28000000b94b8e1400017a0285d5030000bd2e500b8180005e80a003c0c00000005117f0400017a0288c1030000003870268511005e80a0348100008802f4050160000000288ab820002993f0014058000001c39c26080002f405001a0600017a5a8029030000bd01428e818000001c3a25e080002f405019a0600017a5ca5c9030000000bd3a585000000119172c280000002f4c9214000000028899820000142e3029058000001d2814a28000000a34b8e1417a028016052040000bd0920290580005e946805c0c000b0805002e0600017a0280d3030000000bd0148500022b80a034a0c00000115c051140000005841250a0000002ec1fac100005e80a01fc0c000000ed005304000000776029820000bd01429d8180000005ea1a428000000f18053040004640280520b0000140072e3818000001760dae080002f4ba40520600000081817b0a0000003a5007c1000000119146c280011600501a60600002800c5c7030000004580148500000022e00a4280002f401c24a0600000074a00d820000141aa026818000001be00a4280010202f41a60600068a17a0280b0000bd0060928180000005e99c4280002f405046a0600017a0280ef030000003dd014850000000fd172e080000002f4f861400017a22400f030002320140078180000021880a4280002f4f540520600066a17a0280b, 0x5ca36b820002320140068180000000022f624000000050eb7040000280d25c7030000000142e38500000005c9c3e08000000ee886f0400000074a0d3820000bd2ec3e7818000000001d2e240002f40504420600017a028017030000bd1fa0148180000005e94a4280002f41a424a0600017a888017030000000bd0928500000000a1efc28000000dc81a5440003f4028052830000bd0141b58180000000a21de08000000a347eb04000000000895890000bd0142e48180005e80a03040c0008c80501a60600000002885b820000002320148500000a0da814a0c00000005116a140007e01720290300000028d1b5c100005e946a0b40c0000001a4ed70400000002887982]
  | 5 => [0x3f001408b858000000001c8f240000008b4053140000000d2531a2000000349014c50000000000fd7440000006a8087240000000286d1a200001f2e53dbc180005e80a04942c000b082c40521600002800e1778300001408b0e7c180000005e86cd28000000050d6b440000000286b3a20000002e5007d100000005e946ca800005001806b060000007bc0138a000000246014d100000000f176628000000b08052540003fa02800d830000000003c1d4800000119005d48000000050d5b4400002851c0358300001b01403fc1800000176058e2800000005106f440000004da0291a0000fa014026858000000c3013468000000dc80515402811601604d04014012007026820000000001d4ea4000000050efb440000000005d9a9000121014007c18000000eb80a62800005056009a46000000000875d10002ec01f0294580000005d171d2800005019c0a5160000280cc03583000000000000fc00000000a094e8800006c050a77060000006120298a0000001620149500004584901342c0000500182ef060000001dc649a20000000142e8d100000f00a10de0c000000b9401b4400000017a4d91a00001413a0294580000009680a628000000e4c24b140000283dc04d230000002f9014d100000000a0d56480000007bc05314000028234483830000000001b5e880000011080a628000000a340a55400021220e0288b00026d01408f8580000000a1d1e280002f42e802e860007660283dd230000fd01b0144580000000a111e280009b407c052160001f600e052a3000000352014c500a00900301341000000005086f4400000000076fa90000fb007067c180009080a00360c00007c78824b0600017a1780521b000000000374d480000000a1d7e280000000509af1400020002801783000297014296c180000013a00a62800007846c02f0600012e03c0d3830000140f9009c180014c80a00922c000000c9006b140000000285af8a000000014401c500000000f9ef6280000006d809a940003c812404d0b014069026038820000000800496280000a00503fe1600002820a01383000000014214c500000000a0d0e8800000046c02f4400002804c0710b000000097069d100000a13401342c0000002e424b4400011c028017830000003420145500000a0ac01c60c000000c0c053140000003c81178a00001400905cc180000f07700a60c0000000507134400000002835d8a000000109338550000001aa80a62800005078809a4600017a0280524b0000000bd2e58d00000a14b004e0c0000002f46de3400003600e125830000140ff0268580000700a07fe0c00000023824b140000500282050b0000b901408fc180008e00a014a2c0002e407c0530600003e0285cf8300001429b0294580005e80a003c8c00041802c027060000be0280d3830000bd0b90292980000007700a68800006c050913060280160340528400001413f0294580000002f80a62800022c78824b060000000287cb8a000014075069c180000000a0b9e88000000dfc61b140000240161258300000040f014c500000007c8496880000000501d7140000008380298a0000000bd28da500000016100a52800005009840a160000006400298a00009201a0294580000a070004e0c00005004831b0600000002876b8a00000035c014c500001413f00a42c000000000fa75200000020a125a20000000142cec50000001f700a68800000005053b140000002a80298a0000bd01f2e58580000016105cd4800006c01824b0603c02800e0528400000001b338c500008600a005e0c00007c0503e7060000003a40a7c2000000410014c500000a03480d60c00006c05046b0600022422200f830001ed01405cc180005e80a00348c000a7805009a160004640280eb0b0000000143a2c500000000a00d6280000006dc0a5340000008220298a0000001fd014c500017600f97560c00000017024b440000280980528b0000000bd053a900000017880a6280000004a8053140000360280ef830000430140268580000011905d528000000fec0531400003e02820b83000000296092d100000000a0f5628000000c1c0531400002800e052a300000010c092c500017600f803e0c0000782541a7060004fc02804d0b0000003f1014c500000000a0d562800005001c19f0600002853a7cb830001e41e2092c180000000f172e280002e405022f0600000017a14d1a00001400b22ec1800000000222ea400007c050173060000003ac1258a000014053026918000000ea00a6280000500fc06b0600002823e013830000140690bbc180015f80f80a60c0002f42f0046160000000283a7a2000000095069d100000f80a14b60c0780500180a5080000000281778a0000002a5014d100000a05701342c00000040441b1400000051a00fa20000000002e5d480000f883005e0c0000006dc6db1400000002845f8a0000000e0092d100000f972814a2c00044806c01f060002120280128b00028601400bc1800000000224784000000050f6b4400002853a03583, 0x224014c500000005d0c36280000009801a744000000172029a20000b0014007c180000000a173e88000000c100531417203e02805284000000043092c500000a0030cc60c000000f7402ea40000002360d3a20000ee014029518000001de00a628000424050019460000004fc1258a000014012270c180000a0130acc2c00044405001b060000be0280528b00001400b0aec180004700a034e0c00000084c0531400003602800f830001650140268580000004700a6280000780503e70600000002828caa00000001436a9500000a03a814a2c00000014c24b440000000283d98a000000014275c50000000001e46a40002f40502ee1600017a02800d030000140261558580000000a0ae6280000002482bb1400051a17203f83000014012110c180000a005837e0c00005022c78b060000004da1791a000000014211c500000f00a082e0c0000000504da5400017a1720290b0000000bd2e59500000a009005e0c00000005101f140000000281f3a200024c01400bc180005800a00360c00000005056b140280d20340528400009500d0699180000f80a029e0c000000bb0bab4400000061a0298a00001401a0294580000014a009628000000b280531400003c0280b98300000028d075c50000000378496280000481a424b060000000283398a00001415f0269180019580f00a60c000000050417440000000241258a0000002ec007d10000001f0004e28000078050a5b0600017a2420290b0004080bd0148580000d80a00360c000000ec005314000000028611a20000000111b5e100a003833814a10000000050ccb1400057e1620298300001b01428ec180000f083005e0c000000c910cb140000000280b9a200011c11b00bc180000019580a6880004300501a70600000057e029a2000000000440e880000000a14b688000000aec053140000004da0294a00000028d01ac500000008600a628000000050aab1400000078200da20000950690295180007d80380d60c0000502ec0a5160003c80283c58300000000042eac80005e80500a42c00005039c027060000360280cd83000000000365d480011080a003e0c00000041802f440000004060298a0000e101400bc1800000172814aa80000009b42e6a400003c0281c183000014007223c18000000eb00a628000000051063440000000165c752000069026157918000001760036880000010840515400002801611583000000000375e880000013500a6880500480980a41802801601204d0400000001422ec5000000070849628000a64050098560000000281c1a20001210140294580000000a120e28000000a342ef140000501000290b0000003f00148d00007e80a07ca8c00000005097f4400000038a1258a00001408b053c180000000a0d5708000cac40c053060000001141258a00000001424dd10000000d480a628000000050fb74400000088c03f8a0000bd01c014858000001cf04962800005002c1c70600002801e1ff83000009092026858000f780a00360c000a180501a70602800e04c071040000003b2014c500005e80a04b42c0000000508f31400049402801783000000286014c500000009880a628000000c9006f1400002802444b83000000222014d100000f00a08fe0c000000edc01b4400010002804d0b00000001f3e0c500000003884962800040c060051160280d243004d040000000e7092d100000a00903060c00005086009a1600021203c0288b00000000041dd48001f800f80a42c00000005047f4400000017a18d520000281010148580000000a10be280000000508334400000002829b8a00005f014007c18000000a500a6280000501a4663060000000287ef8a0000003a6092c500000584901348c0000002f4bb23402800c04c0710400001f0140e7c180008480a034a8c0004440501a7060000000283318a00000014000bc900000a03a803e0c0000004240515400020e02820b830000250bd00b8980000008880a6280000006900531400000000086ba90000000bd2e5a500005e829808d0c0000000506231400002818c04d2300000009728ed100000010680a628000000254a6f140000002385cb8a000000234014c500008080a01342c06c05002c0a50800009e028017830000000141bbc500001405e80a42c0002f40501a60603e02801604d0400000026d0218d00005e80a014c2c0000009b49aaa40000005845814a000000229014c500000005e80a4280003600780521600002800e0358300005f014009c180005800a034e0c00007c051057060000360285878300000011b077d100013381100a42c000000e94053140000361240528b00000004f092c500000005800a62800017c05001b060000007560298a00010710600bc180000f84901342c0002f404c0521600000000079bd10000bd0140291580005e97600fc2c0000501d401b0600017a02804d0b0000142650268580000d80a034e0c000000051027140003c40121258300001e014359c18000000001ce72400000006c053140000003a404d4a, 0x1408ac500021180f00a22c000000000f83520000000287058a00001f00b092c180a0048348134100000000509771405003c0280170400000039e014c500000005c8dbe4800040005001f060001a002804d0b000209014006c180000a00481342c0002f405002f0600003c0281cf8300001400b265c180014c80a045a2c0003f40500491600077202800d83000224014007c180007700a00d60c00007c05031b060000007e00292a0000001d200be1000000000224ec40000501c41a70600002823e052a30000004230145500000008d8266280000009240534400000017a2215200002801e0928580000000a038e280000002f402ea400000017a1258a00003d01e01485800000132849628000000928053140000000281cfa20000280f00148580f00a0058134100002f42e801a8600017a0360290b000000014160c500004700a003e0c0000506600a516000280016052930000000bd1faa900008880a014a2c0000500247bb060000006fa30d920000003760269500000a08801348c00040005001b0600017203e5cb830000fa01400bc180000f04901342c000000050e9b1400000030c0179200001400b0269180000000a20d6880000009541a74400017a0280430b0000000003dfac80000020180a628000000d40053140001e002804d0b0000002322318d00000000a155e280002f40500a4160000000283238a000000306014c500000000a20ae880002f409c0521600000052804d2a000000014142d100a00380d014a100001a424809a460000002e00298a0000bd0b90218980000017283ae28000ef005001b060000001f41258a000000196014c50000000490134a80002c00500a5160be02800c0528400008b00b092c180000900384960c0000002f4bb2540000005720298a0000000141fbc500004700a00360c0000010a8053140000005700298a00001e0950948580d80a034814a1000005022c31b0600009e0280d38300009506901ac18000001e400368800006c0500a51603e0280d204d0400000004f014c500000005e946c2800000044831b440000280164598300001408f0268580000016100a4280000007e80a5a400003e02804d0b0000002e53dbd100000007d88062800043005001f060000286d0052a30000002e501ac500000c85e80a42c0002542501a6460000000284358a00000001432fc50000000059096480000007b824b440000000282698a0000000bd1b5a900000808180a22c000050788027060000000284f38a000000014250d100a00300d014a10000000ad00531400002400c125830000000142aec500000019c00962800005004846b06000000000877d10000fb01b007c18000000001bce6400000002c6db8400000017a0ad4a000000014315d10000f200584960c00007c0507bb060000006c20298a000000014378c5000000176014aa80000008c8053140000005ca1778a0000bd0b90148980000005e97254800005002c0e3060000280240ef830000000142b2c500001413380a42c0000509a002f060000002f80298a000000014272c500000000a1a6e8800043005001b06000000000797c90000000bd060a9000000000216f440000000008cab20000000006f79900002f0140268580010180a00360c00007878824b060000001240718a000286014007c18000f11d204948c0000009a024b140000281fe017830000001b81b6a500009680a014a2c0000000507571400003e02882d8301408b0690268200013380a01342c0000006d40a5a40002cc02804d0b00001408b026858000001f800a5280000007d0053140000004da0292a0000140600269180000a10d814a8c00000078824b4400022402400f83000000000387cc8000001ce84968800000041846b440000ca0be029830000000ff092c500000017680a628000000050d4f440000007260298a0bd0b901f0148200000010480a62800005001c85f060000aa0280a783000000014370d10000001dc80a6280000004181df4400002801620583000014053009c18001d900a00360c00000005061f140000000007bda9000014007198c180000f80a0f160c000a1805001b0600017a0280eb0b00000023b014c500008480a003a8c0000005d024b140000281163dd83000111014007c180000000a1f9628000000050ef7440000003780298a0000002c4014c500000000a0d56880000006d86d784000236016052a30000000bd0baa50000000490816280500980e00a41800012e0d2052a300000000043ce880006d00a01342c00000002cac34400053c0280178300001e0b9014c18000000001b6f44000000051003140000006bc0298a00000021b1eed100000000021ff440004000501a70600008602801783000229014007c18000f200a01342c00000007ce1f1400017a02800f030000b90b1014c180000000a1c6628000000400053140004fc028017830000000bd2eca5000000000218564000000050b6f140000280e20ef830000002d0014c50000000fd008f080002f405006a1600000053c1258a, 0xbd0b7014858000001190149680bc0500980a41800000002842da20000001ab014c500000015400a628000000d7c0531400017a02e00f430000000072e3a900000006d04962800000005105b4400000030c0838a00001400708ac180000005e974d480002f402c046860003c80d21258300001b11b00bc180004b80d834e0c05022c0980a41800000000036dc90000001e4092c500a00480381341000005004819b060001fa1f40288b0001f9014006c180000a03481c60c0003f40500985600002823e03583000014268069c180000f00a0f160c0007882480a5460000000280718a0000141e23a49180000000a1346280002f42e4052460000005fc0298a000299297014458001e800a034e0c0000501c401f060000008140298a0000000141aac100000000a1026880000001a44bf440002120280348b00000032c0bda50000001e800a6280003d005009a1600051a03e82d830000000141b5c500000a07f834e0c00038405001b0600003c028845830000000141e2d100000020f80a628000000050e774400000028a0292a0000000143e6d100000000a07fe28000000af401f440001dc036029830000003ea014c5000000003171d4800005001822b060000006460298a000233009069c180005e85d01492c000000cf0053140000281160c1830140090060268200000000397fe880000007f005314000000028845a200004f014102858000000001e4ea400000005092f440000006480258a0000001b6387c500005e80a203c2c000000000e1f5200020e02804d0b000000174014c500000a08291fe0c0000501a440b060002000280528b000000180092d10000000d501354800000005040b140000280e200d83000299014009458000000001be56400001c24809a4600000055a0298a0000b90140295180017605c80fe0c000000050d2f4400024202823f830000002c20baa500000f00a199e0c000f600501a70600000063a0298a00000026d26c8d00014f00a034e0c000000ea824b140000007b00298a0000003450bd2d00000014f00a62806c05001c0a5080000003ec0292a00004f014007c180000004b90de88000000bb01d71400000017a5cb0a00008e0140294580002180a034e0c000050da80a45603e02800e04d040000000bd11aa900000002180a62800007805014f060004fc0280d3830000bd0180148580000000a0b3e88000000050ccf4400002800e4358300000027e014c500000014685ce880002f42f00521600000017a0ef520000141360291580000000a1b362805004802c0a50800012a0360d3830000280740148580000a07c814a8c000a6405002d4600000c12404d230000003380269500002f80a03160c00000005014f440000007f4029a20000bd0bc0b9898000000001eed64000000bb006b140000280d215d830000141fb006c180000a08d01348c00091405002f060000000286c5a2000000232011a500000000a1a8e880000000502bb1400008602807f830000002942995500000005e8644680000504140a5460000241240528b00000b009092c180000000fa19e280000501dc09a4600000002839da201b0140060294200000a07011c60c00000101005314000000532124aa00004f014006c180000000a0bfe2807c05001809a080000281f247d830000740140268580000a034837e0c000a78050a770600002818c0138300008001400bc180000a02e014a8c0000000501bf140000280240d3830000000143bfd100000020a00fe28000000c48053140000000280258a000000226014d1000000119003d4800000002c51d6400002852c052a3000000014126d100008600a014a2c000000930053140000005d81778a0000000bd2e68d00014c80f80a22c00005002c8630600002843603583000000300014c50000001b2814aa800041802c0a5460000001001258a0000bd0b9014a180a045803813410000000c6c05314000000000863590000000142f6d100000a0130ab42c000000050e2f4400000066a17a5a000112007026918000000e380a6280001a486024b060000006340298a0000002b5014c500000005e88dd2800000086024b1400002802407f83000297014026858000000fc80a6280000000505af44000000028457a20000002ec2ccc500011900a007c2c0000503800a5460000002880298a0000000bd0efa500008080a005e0c000000050b8f1400002834203583000000232006a900008d80580d60c0000a03400521600000000088da900009706901ac180005e85d17550c0000004181a74400000012a437a200000001f42bc500007080a034e0c000050048a77060280160e2052840000000e1014c50000000001c3f240000000509e31400017a17400f430000000003ade880000000a0dbe2805022c01809a0800000018c125a20000140693d6c18000fa00a00360c000a180500a5160002620280528b0000001c5014c50000000808496280000501a422b060000000005c7590000550140268580000a0349c160c000000050f5b140000280a004d0b, 0x414d480005e84a80a42c0000000505eb440005320280d2a30000140120294580006800a005e0c00005002c02706000000532028aa0000003de075c500004580304960c00005002c657060000000282998a000000055092c500000004902862800005022c46b060003c412403583000000245014c500000014a004e28000f5407c0530600000000e36dc20000140660269180000483484960c00079001c24b060003f402800d830000003ff014c500000006804962800000002424b1400000067066fa200001408b077c180000800a02460c00005001c0e3060000006487d1a20000001ff014c500000a134003e0c0000006740531400000000e5f9a2000080014069c18001ec80a034e0c0000a0268052160000001000298a0000003d9014c500007d809003e0c000a65018051160002880280528b0000000bd2318d0000000f580a62800006c05047f0600002835403583000014069218c180000f00584960c0000503fc01f06000000000857a9000000014218c500000805e80a42c0000000509bf140001e0028017830000001fa014c900000f80a02822c0003840500a51600000036a0439200001e0140c6c18000000030db70800026805009a16000000528017a20001e4006092c180000008804968800042406c051160000003b00298a0000002ac014c500000017181496800000005098f44000000028249a20000003240269500000007814a628000000fc005214000000016125a200001408a0294580000012900a6280000500180e30600000002840fa20000a40140268580000a13400360c0002e405006b060000003980292a0000000f0092c500a004813014830000000728053140000000287e98a0002ec01f3e7c180000005e96b468000000c700534400002800e20583000101014069c180000000a06368800000025ca5b440000280a639f83000000101014c500000f80a08860c000000af80531400002811e0178300001f01400bc180000a0b181348c0000503fc01b0600000000087d990000140710294580000000a2016280002f402c0a4a600003c1440290b000000014367c500000011e80a62800005039c0a546000000028417a200029e014007c18000fd00f80a60c000000a5007f140000002600298a00001f069092c1800000176088e280a00780501a60800000011e1258a00005f01405cc180005c80a05de0c0007f005001b0600008602800f8300000001f092c50000001e48036880000004481571400017a03a0290b0000bd014069c180001400f00a42c000000b20053140000280d24cb830000140f901ac180013f00a003e0c0000008d8053140000001725cba200000000036ee480000f00a01942c0000002f4053140000000284cb8a00001e0141238580000a00483060c05002c0980a44800002800c2058300001f0141b88580000000a0dae4800000000074b9200000000072fc90000000bd2ec85000000161005d4800005041406b0600002804c6e70b0000000bd069a900000000a0bf6880000505080a54603c0280d204d040002c201b0148580000000005ed6400005001c2bb060000003e20298a00001e014026858000490130148ac0000000504fb140000280d279f830000000142f0c500014f00a00360c0007d805001a460000280b8035830000000143cfc500000005e8835280000bc05002f0600016202804d0b0002e20bd0148580000000a1d662800010c05001b060001f40280d38300001429601ac180000a03481348c00005022c443060000005d80378a00001400706fc18000001d08494a80009f805001b060004ce028017830000000fa014c500002780a014a2c0000000506cb1400000000030d990000000140269500000a045805e0c00005004801f0603e02804c0520c0000000bd03fa900000000a1f5e2800041802c06b060000006c80298a000000346014c50000000001da7440000000bc24b140000000282b1a20000003b30149500000f80a0dae0c00000005069f140000003ba0298a0000140480268580000014a045e280000780507bb060000003a20298a0000141340294580004583484960c000000ff0053140000004ce1258a0000000003bbe8800000192191e2800000022c24b1400002800c15d830000281030148581400f08180a03000000025c6631400012a02c0d323000000060092d10000000c301fe480000500fc09a460000281c0035830000001fa014c500014680f81342c0000000507bb4400003e0285c98300001b01421bc1800000008971d2800005012809a160000000284858a0000bd00e0148580000000a11662800000052c051540000280de00d830000002dc014c500000005e820d2800036805002f0600002802400d830000230bd0148580000016280a62800007c0501830600020602804d0b00000001433bd100001780f80a22c000050a7409a4600002802451d830000000142eec50000000001e37440000009b4052140003c80280178300000013c0149500007080a003e0c000000b600531400017a51a0290b, 0x103092c500a0348130148900000006f8053140001f40280528b00001f01403fc180000014e8496880008c807c0521600000030c0529a0000140260291580000a005923e0c000bb007c09a1602811601605284000000014139d100a009003814a1000000073401f8400000084a0298a0003640140294580000a03381342c0003f405002d4600000002835f8a0002990140075180008d805838e0c0000000506d74400005e1240528b0000bd0ba01485800000000161564000050e2c06b06000000000737c900000001440dc500000019685ec680000000506a3140000007420292a0000000bd1b6a500000010c80a62800022c2480a51600003e02853b83000009007092c180001780a034e0c0000009b402ea400012a0240d3830000000fd0925500000f00a03060c0003d005002f0600000005e0298a0000003e0075c500005e80a13442c000000a3409a5400000002844ba2000000385014c50001e700a034e0c00099c0501a7060001f61f400f830000000142e4d100000000fa1a628000000b9404b140000000287c98a0000141ee0295180007d80381348c00005022c1a70600010002800f830000003ce014c500000013380a62800006c78824b060000002cc0298a0000000bc1fac900000000a045e2800000005107b440000002240d3a200000012c014c500000007a049628000000254a7e540000000280c1a20140120060294200007e80f80a22c00000089c05314000000028385a20002990140065180000a00390c60c0000509bc01f0600020e02801783000000014337d100009e00a0148ac0000005b8053140005d203e02983000000014322d100000480304960c000000ce00271400017a1720290300001408b03fc18000ff80a00360c00040c0900511600002823401383000000014228d10000000db014b2800000041c24b140003c81240528b00002801429b858000000d600a628000000050ff71400010002800d830000da014069c180000000a0cd6280000500e00a516000000000707d1000014009077c180008080a003e0c000000368053140000002240958a000014268029458000000fd00a70800005039c06b0600012a0440d32300011b27900bc18000f200a034e0c00005022ca770600002843000d8300006902912f518000000f200a6280002e406c0530600000051a82da200000001430cd100000019800a62800047005009a160000283c4052a3000000014169c500008480a082a8c000000f840271400028a0280522b00001429b0268580000a07f814a2c00025c2f4052160000002500298a000000000387c480000005e0dae480000002f40469400003e00e1258301400b01a0268200000019c005e880a007805001e080000004ec0298a0001e23a3092c180000000a1a3e880002f405001f060000001e06718a000000014159c500007e80a045a2c00005001c9970600022401200f83000000014197c500000021480a62800000074801f8400000017a5d552000000165014c500008080a00360c0000005c80531400012403404d0b00001406f048c18000001ad805e880000000504df1400000030c0238a0000000141a3c500000012d80a62800000007911f140000e8028017830000141020294580000005e803d48000000050c2b44000000234125a200010910600b5180000d80a07ce0c000000bb02e7440000000282ab8a01e0140070268200000000a0a7e280000001dc24b440000004644614a0000001b70268d00000a02601342c00006c0504170600003e00c12583000000014180d100000000f99c6280000001d024b1400000000088fa90000000141b5e101400f00a003410000a780500a5160001f402800f8300001f01411ac18000000c3003e480002f405001b060000005780298a0000140070269180000009e80a628000050018997060000000282bfa20000bd014012858000000f40f262800010c0500a5160000003a400dc200001b01405cc180000012b00a62800007c0501df060004fc0280528b00023700b009c180005e80a007c2c000000050823440000007540298a0002bf01b014c180014b80a005e0c00006c050a5b0600000036e709920000143660294580000005e80354800022c01c24b0600000017a5a952000000189014c50000f880a00360c07805001809a080000280a6052a300001b10600bc180000014694f62800000007cf871400000059e0298a0000140ae0294580000014b84962800007cb9409a160000004ca3318a0000003a0092c5000000000219ea4000000c5802f440001f402800d8300001e29901445800000081a23e2800000061801b2400002800c04d230000bd0142e3858000000fd010e4800000005083b140000aa02801783000000069157d100000005e833548000000b949e7140000280160a18300011201f007c180000a14701348c000000b840531400017a1260290b0002e00bd007a18001d980a00348c00006c050383060007e002812d0b00001406f0294580a009034814a10000050440027060000000284ef8a, 0x319014c500000000a10568800005023c01f0600003e02800f8300001e006092c180000000f19c6280000504dc0a5160000000284b18a0000141e23a3c180000a0038ca60c0002f401c0a4a600003c028235830000f0014006c180000007e9369680002f402c086260000005840234a00001b014053c180000014a003688000000050b07140000000282eba2000000232014a500a03480d01341000017c0507bb060003da02800d8300001e014077c18000001a280a2a800000002cac74400000017a5cb8a00001401a0268591000f80a034a1000000001824b44000000000671a90000bd0bc0ba8580011000f80a22c0002f4b8405216000000028235a20000001b71b5c900000014704968805001c0980a44800027a0280528b01400706702682000000192004e28000000050d034400000002870f8a000000014077d1000000161003d480001d00501a7060000003be0298a0000000142f4c500000a04780360c0002f405c052160000000285c71a00001f014006c180000007d8886880000001d0053140005a803e029830002de0bd0148580005e80301494c00086405001f060000000cc125a200001f01428ec180004a83481348c000000c40053140000283dc035830000140bb0268580000000a09962800007844801f060000000007c3a900002f014007c18000001728134a80000000010db520000000284c3a20000000003a5cc80013380a003e0c00005022c01f060000000282ad8a000000014183d100000000a164e2800007c05019b0602800c04c0522400009a01400bc180000000a0b6e880002f405002e2600000022400fa200000012e014c500011380a003e0c000a5c0501a706000000028631a200033501e01445800000192005e88000000b0801aa400017a174173430000a401400bc18000000001cb72400048405009a1600000052e0298a0000000f0324c50000001d000a62800007c050b8e16028016012052840003ee014268c180000000a102e8800000026824b140000286ee04d230000000bd0928d00000000a0a8688000000e9c24b1400003e5ca5c983000000014262d10000001ea80a68800025ca781a70600000066a028aa00002f014006c18000001cf84968800000029024b1400000040c029a20000090920294580000016900a628000000e9407f140004ce02800d83000055014069c180000a04580360c0000501a4143060001b402800f830000001d0092d100000002a80a6280000000501431400002811651d830000141e201ac180000015d003e882f407c05002e080001000280528b00000032401fc500000005ea21d480009b4060052160001a00280d383000014009069c18000f200a003e0c0000002e86df14000028024437830000ee31d014c180000006800a628000000050027140280d243005284000000014195c5000000119010c680000508600a51600017a00e02343000000014369c500000a00682460c0002f407c24a160000360281cf83000000014381d100000a04583360c0000000509c3440000001163318a0000000571d2c500000f00a08860c00000044819b4400000000078bd100001e01400bc1800005849014a8c0000002f474a940000000286278a00001403f009c180011900a004c2c00036805001b0600000017a0af1a000000413014c50000000c700a628000000bb0f9f4400023602401783000097012069c180005880a005e0c06c05002c09a0800000003c5298a0000bd01400d858000000001bb6a40000503180a54600003c0d21258300000029a069d10000f200a00360c000000050443440002020280528b00000001e092c500000019c99c628000000c3c05314000000028017a20000f0014069c18000001d20494a807c05002c0a50800000023620ba20000001530077100000005d9c3e28000000e6874b840000001e00298a00001429d009c180000014a034e88000000050ffb140000001621258a00001b0920268580005e803008d0c000050d9c0a5160000003f4029a200001400b048c180000000014a6a40000007b4053140000000d2125a20000bd0ba0218580005c88600a60c0000002f461a340002600280528b00000023211fa90000000000496a40000002f444a34000000000721d10000002f7007d100007700a00960c0000006e40531400003e1240528b02801e0140290600000011900a4680780500a40c81800017a0280528b000000092048c500000a132814a2c000000e28053140000280a6035830000000141b89500007e80a004a2c000a3407c02f0600002811e0d3830000000141a5d10000000e9014b2800007c0501a706000028016095830000bd01400b8580000000a047e280000004fc01f84000000648645a200000001f014c500000000a0ca6280000000fc24b4400000017a0525a00010301400bc180000019f80a2a80780500980a41800002827c0528b0000000143e3c50000000490256280000002f4a371405e028016052840000bd0bc2e58580000016100a628000001064053140000000282efa2, 0x1b6021c500000a0cc01342c000000b2c0531400021202804c2b000111014026858000000001db74407805002c0a50817a03e0280d3040000003981d2c500001405800a42c0000009c40531400017a02811f0b000000014311c5000000146804e28000000000f0eb20000000007e1590000bd01f0148580000000a12ce280003ec02401f0600017a0180290b000000363014c50000000fd00a60800041c05001b060000000283698a0000001fc00bc900000a088014a8c00005047c90b060000000283758a000000179014c50000001ab80a6280000782480a516000028016052a30002ec01f00bc180000a10c10de0c0008400501df060000280160cf8301400701a0268200000f04400a42c00007813c052160001e00280528b000000338007d100000000a1b9e28000000d040531400016002804d0b05f0140060268200005c80a00960c000000a500a55400003c0280d3830000000bc2e38d000034849014a8c0000005f4052540005c017a0290b0000000142c3d100000000f00a6280002f409005216000000124052aa0001092dc0144580000000a1d24a8000000050783140000001fa648aa0000b1014069c180000000a0d862806c0501a409a080000005be0298a000000067092c500000005e9235480000002f4bb3140000001620298a00001b0140268580000018f00a6880001d005001f0600000051a017a20003d3014069c18000000fd0135480000008e4053140000000280d3a2000000000439e880004b83490c60c000000f4c053140000200be0298301f0140690294200000000a0f4e280000000506db14000000000029a9000000014192d10000001be010c6800005023c0a51600027e00e052c300001f0140294580000000a1f668800000109805314000000028851a2000014069048c180005e85e005c4c0000780500ff060000006900298a01400601a026820000000e000a6280000000501231400000067000da20000140120f9c180000011d00a62800000005083f4400017a0281170b000000000399ac8000000001c4f44000000050b8e9400000002836b820000000bd2e8a900000d80a0f760c000a640500691600000002807fa20000002320149500014680f834e0c000050048417060000005d804d2a000297014007c180000f00a14ee0c000000bec053140000280d2095830000bd0140698580000014680fe2800099c050036160000e802800d83000000406014c500000005c971d480000504e40a5460000000162ff9200000001404ac500007d80f803e0c000000b080a4b4000000000789d1000000394092d10000000001d2f2400040c0501a70600000059a0298a00001401205cc180000000a0cf62800000040c0531400000002853ba20000000142c7c500005e80a005d0c0000008540531400002802452d8302f0140690294200000f07e80a22c00047005002f0600005e0280528b000095299069518000000da8135480000000010d352000000028816aa000055014007c180000a14d805e0c00041804802f060000003d00d3a2000014007050c180a045834814a10000000bbc053140004ce0280528b00000028c069d100000a10d81348c0000002f424a9400000002848f8a00000001438dc500007e80a034a8c00005022c0a5160000005a60298a000297014006c180006800a003e0c00005002401f060000003320298a00000026d014c500000007e80a2a80002f415c046160000002381258a000014060029518000001ae80a628000000050b77140004d40280258300000040c01ec500000014d84962800000046c39f440000280241c18300000b09201ac180000d80a0f160c000000ba4053440001e80280d3830000000141b3c5000000000136d640000002f48c2940000001e80298a0000000003cccc80010800a005e0c0000005000531400009e028355830000140c601ac18000000002066a4000000050bcb1400004a17a0290b0000000003d2ac80000000fa0be280002541a48630600023601604d230000970690269180002a80a00360c0000500181430600000001636f9200001400b04cc180005e85e17244c0505600980e208000028220481830000000bd0eea900006d00a014a2c000000a98053140001a002800d83000014009006c180000f00384960c00041c0501a706000000028455a2000000412014c500000a147004e0c00000041c053140001e002800f830001e40140294580000011905e468000000248133140000004a80298a000000294007d10000000000d57442e407c05009a0800012a0d243b2300001401211fc18000000038496880003b805009a460000000425c71a0000001b81b78d00005e80881492c000000504053140001c20281c18300005f0140268580000000a168e2800005002419b0600017a0281290b0000000bd2d5a5000000206081e280000501d409a1600003e0285d583000000339014c500000000a1226880000000509cf1400003e5ca0178300010600b071c180008480a00922c0000006d8e0f8400068a03c0288b, 0xbd01f0140078200000000021bea40000002f4b9ea40000001f60cda20003ce01421bc180007700f80a60c00005002c06b0600000064800da20000000bd444a500000a05d82822c0000000504ff140000001e217b1a00001408b21bc180007e87d803a8c00029005001b0600000002839f8a000000301014c50000000c300a628000000c5005314000000000785a90140090060294200008000a01342c0000500fc607060000005280358a00002808e0148580003484900d60c00041c0500a5160000007441258a00000009201ac500000005c8c36480002e405009a460000006c00298a0000001aa0296900000f9f700a60c0000008400531400003c02800f83000007092029518000a080a014a2c0000002f06db1400000e0ce1258300001400b0bbc180000a0d280d60c0000000507371400012e1160d38300001406904cc180000005e8745280000002f43e6a40000280241cf830000b1014007c180d80a0038134100000000006df320000000285d5a20000003c3006a905e80f80a00341000023805009a160000000280998a0000002e500bd100000005e87dc68000000e640469400000020686f8a000000014240c500000000a003e88000000f880531400000002865d8a01f0140070294200000005e882d4800000005097b140000001241778a00001415c0268580005e80b00a42c0000002e86d7840000005b40298a000000000388e880000000a1096280003e80503e70602802401604d0400007401400d8580015980a005e0c00005001c123060000281f204d230003d4014069518000000001b7e6400048405002f0600002804c2b50b0000140bb1b8858000001ea00a2a80000002f4172a400000000087bc90000ee01408bc18000000c800a628000000cac2f6a402803404c0520c00001e014006c1800003049014a8c000000ce00a55400012a03e0d3830000bd0080148580000005e95fd480000001a4a834400002820a04d23000000358007d100000a08d014a8c00004824809a160000be0280c18300001e01428ec1800000172847e280002c405001b0603602800c04d040000000003c0e880014680f803e0c000000ea024b140000002421258a00000001f2e5c50000000fe03be4800005001c12b0600017a02800f0b0000140770295180017105e805c4c00000074808714000000000771a9000000014006d100000a02e01348c0000002e46db840000005a8029a20000000971e4c500f80a003014a100001d00500a51600000000075d99000103014007c180000000a13d628000fb805022f06000028012091830000002c6014c500000000a147688000a6406c0511600002852c04d23000000392014c500000f00a03360c000000cf80531400000017a0431a0000000bd26aa900008600a01342c00085405001f0600002800c091830000b9014268c180000a099014a2c000000c9c0531405e02800e052840000140693d1c180008300581348c0000002f4382a40000002a20298a00001e014343c180000a05d8dae0c000000050f47140000280c00358300000026d011a50000000001caf2400099c0502521602811600e05284000000014066d100000000a121e880002f40500261600051a03e00d830000fd014007518000001ba81354800044801c0a54600025c0280528b00001400604ac180000000a0dee280002f405001a1600017a07e04313000000014343d1000089003833e0c000000000f2ba20001fa5b40288b0000000fb069d100000a07001348c000a5c0500a51605003c02823f040000001f7014c500000000a171ca80000002f488aa4000000296016b2000103014006c180004a845834e0c000000050523440000004da00f520000230bd00b898000001729726880003d005001f060000003fc0298a0000000143efc500a005838813410000000078c931400000017a8835202f014006029420000001e9003d48000000050eeb140000003a40298a0000001aa011e100000000a202e2800092005002f0600050c02804d0b0000000003a5d480000005e88fd480002680501a7060000005520298a00001b00b092c180000018580a6280002f40501a6260000000287e78a01408b0060294200000004d00a6280000002f40523400000074e0298a000000014386c500002a80a014a2c0002f4104086160001480280d3830000fd0140065180005e80a005c8c0000501400a516000000000649a900026d014012858000001a700a628000000050e7f4400003602818d830000000a4014c500008380a003e0c00085405019b060280120d20528400011c01411ac18000090f104960c0003400500a5160000280120528b0000001e6069d10000000cd80a628000000dc4053140000000006fd9900001411f0269180000000a0c162800000005074344000000028403a20000000142d9c5000000136803548000000ca0053140007640283dd830000000bd0929500000000a1276880003d005001b060000286d20528b00000001430ed10000001f800a62800000005058f440000000862378a, 0x142e38500005e81100a42c0000642f401e8600000017a0811a00001406602951800000146803688000444050443060000280ce0cd8300000009529dd100000a0058cc60c0000009b80531400017a1720234300000018a014c500008480a005a8c00044405002f0600000023e125a20000140121eec180000a04582e60c00088807c053060001f658c00f830000002c20218d00000a14b1f260c00099c0580521600017a17800d1300001408b296c18000000001d2e240002f405001e860000001243318a00011c014007c18000000848492a8000000050e3b140000002221258a0000bd01400b8180000a14d803e0c00038405009a1600003e02823f83000000188092c500000019880a6280000002f4b02940001600280178300001408a0268580004d00a014a2c0002f40500a43600000017a1cf520000003c70066900000005e849428000000c900a55400000002236f8a0000001fb066e100008480f80a22c0002f4244052160001480280528b00001408b0e0c180000d80a08860c00001c24806b060000005d80138a0000000ee338d10000001d284962800006c05002f0600045a028017830000000b0092c500002f80304960c0002f405001a8600003c17a0290b0000140710268580008e00a00360c000000a5006f1400017a5be0290b0000140e70269180000a14d80360c0000000508ff140000360d212583000000248014c500000005e946c680002f42c40521600000000e36f920000141600268580000016100a46800005004878b0600002800e0998300000001b092c50000000d680a6280002f40501a646000000028393a20000000bd014950000001e10036880000000508e3140000002125845a0bd01f0140290600001005e80a42c0000002f4bae940000280124378300000609201ac180000019c00d628000000680053140000005d8017a20000003f5014c500000a04588fe0c0002f405405216000000528837a200001411a01ac18000001f083ae28000000ce0fe71400000002866caa0000bd0110218580000a03b80d60c0780501a40a50800000000c36f9200010901408b4580000f972803e0c0002f4a3407e1600002800c0998300001e0140294580012300f80a60c000b0807c0521600020602812c8b0000003d7014d100000005ea21468000000c0802f4400023601601383000097009069c180005880a014a2c06c0500980a41800009e02804d0b0000000143b1c500005e88180a42c000000000e033200000000085f590000140690295180005e803810c4c0000501a419f06000000028052aa0000000141475500000017600fe28000fc00509a2160000000280cf8a0000003383dcd100000f14200a42c00000001c519c400000003c51b8a0000002320148500000a024014a2c00044801c06b060000007461258a0002c2024014858000b100f80a42c0000783ec01f0600000036e70f8a00001f0142e8c180000000a0c2628000000000deb32000000436125a2000014012053c180000000a1b5aa80000006e06d6a400003e5ca00d830000ee014009c180000000a09d6280002f4050b761600000000e423c200000001423ec500000012d00a628000000a341a7440000be02801b8300001403f029518000001dc003688000050de009a1600000002863fa200000000028dd480a00581301c410000a3407c0a5160000360280c1830000000fb007d100005e80a008c2c0000002f074b140000008400298a00001404a0294580005e85d17642c0000001a47bb4400017a00c0431300001f01421bc180001408180a22c000000050fdb1400046a01200f830000000bd0bc8d00008180a014a2c000000000e13a200003c0280710b000000014427d100000000a12e688000050a740a54600012404c0710b000095297069c180000000a212688000a64050a594600000002838da200010627700bc180004d00a003e0c0002f405001e26000000028729a2000000324007d10000000e204968800029005001f060000be028017830001e20920269180007807700a60c00000054c0515400003e236017830001f7014006c180a004803814a1000025c07c1a7060000005e60298a0001122cc007c18000000001e3b64000000a503bb440000280160eb830000b901f092c18000ff00a00360c0000003b824b4400000003c86f8a0000bd0b9014c180005e80a034d0c00000017c24b1400000060a017a20000000bd014a500000000a0c0e28000050ee801b0600000024a0298a0000281000148580008e00a034e0c000001038053140000002e6125a20000000003f8ac80000005c8e97080000009b40a4b40000005288398a000095009069c180007a00a014a2c0000004700531400000055e0298a00001429b069c180000005d0fd7080000001d424b140002800280528b00000001438fc500000000020bea400000095c05314000000000859a900000001429bc500004d00a00360c00005044006b0600017a02800d130001ef014060c18000000f1034e880000002f42e6a40000005ca0138a, 0xa003014a8c000bb007c01b060000280de04d0b0140120690268200013500a047e0c0000000010e3a20000000286d98a0000bd0bc0078980000000a127e8800007c9a8053060000280ce00d8300000b071092c180009080a034e0c00005004809a16000000028642aa0000002b7014c500000015980a6280000007ec01f8400002851c052a300001408b0f9c180005e81081486c000000ea0053140000002420298a0000002cc014c5000000143049628000000ca80515400003e0281c1830000002c22bfa900000008907ce880000000506c7140000000286efa20000fd01401a4580000a045882e0c000000050c9b440000000285fb8a]
  | 6 => [0x2cdec80000902e74800000067bb2000000401b9000053021d900000f020f2800031405354000000207d90000d0011e50000640036c80000240479404603c0298b0000c4014d500000a038f28000000a77e20100280258b0000002c7ec80000010af640002b80873400023600fe204303f021c980f80a13462c00005039fc400003c1fada0140690269580a015814aac0380501a7460000ac052ea00011c00be9000017814b6800005040b340281160178b000055007e900000700a6a80005fc0873402802400f8b00011b00bd10000038287480500980e21600012e0d3a2023014069d180e00a00d62c0003bc01fc403c02e00fc3000000041f4800000177f6400008c0535400003c6699a01409601ac5800000123f6400022c0a5b400010e017b20000140d1d500f005808f0c2f007c09a360000005a7d900006f021cd000068003f4800002401fa4000000333d9000176021d5000000136f640000003f5f202801604d630000600297900f08000a62c000000d77b20000240439a0000002ddec8001350097480003740535400053c0299a00028d014d500005e85d5a80002dc0535400002e00fe2000083014d5000088008f88000048383a412e028017a3000043014cd00000019a6e4000000ba7e217203e0298300000b011f1021820810e2c0000006cfb20000283ddaa00027e014cd00002081ff8800024809ad40000001e9d901400906fc580008d80378800040005354000420017d20000ee014d10000f90036c80003c00479400065803dca000000140ec8000278d574800031806ba40280240138b0000002f2ec82b8088134ac0000004af7200004a17b5a00005f014c500002a80374805004801b1602407e04393000006050e900a00302f68c254a5c0531600012e125aa0000e80e7f100a007804e2c0003bc01bc402801e01ba30c301e014c580000a029ec800002c133a40000280eb8a0000a7014d50ac01301c54c000440903a4036028052cb00004f014e500000a024ea80003cc053540001b4052da0000002a6ec80006800374800002401ba400002815d9a01f014026a581280580d64c000000cb3d2000000547e900000022af8811809005e4c14c04406b8603200e043a3000000107ec800078003f4805022c9a31603602800fa30250140269580004700a6a8000000953b2000186029aa09701f014c5800070810e682e407c09aa600011e023ca02801401ac580000f808f280501a406b0600002423fd2000107106e5000000099fa40002e80a5d40000280df9a01401a029c580a009034e4c0003b809ae40000280358a000000141ec80007087074800017c09ab40000280259a0000002d1ec800045010e6800016c0535402800e043a30000a8014d5020809010e2c0a005025256028024017a3000009066e904980a004e2c0002140535401204204d1b000075026ad00000f975748000000ce7b202800e052a3000000244f884a80a004e2c0000009cfb20000003b7e90001090126d00a007805e8c09c05001f4602800e0cf8301301401ac58001a280f368000000c67b2000000415f101401a02955800047803f4800005c19bc401c1e80298b00001f007e900001282666805006809b160000283c5aa00009b00bd900009b814b6805c3f401dc60000004b1d9011026029358000090496a800001c653a400034c035ca00001e11ae900000a0216a8000cb040f9403c0300298b0000f0006e900d80a00368c0001c40873400012a0d3a200001b053e900a04a0134ac00003c24b540001ce043b20000002c1ec8000000bafc40000502ef140003da00dd20000140bfd500000f03bf48000000d15f20281240358b00001a026ad000000172ea40600501a74612e048028ab0000d901ae500a009047e2c0002f4b86b4000000235f10000001f5dc80000c00a6a807c05004b1600013c029aa01408b026a580a003010e8c06405001f46000218029aa00702602939800017808f2800006c29b3400027a052da, 0x5700bd90000001587a40004240515404602800da300029e014e500008880a62800057409a74000000135d9000017112d500a009008e2c0000501c7540000aa052da0000fd0067900a005804e2c0002f402ee404601604d330000500296d00a006805e8c07805009a360000281f9aa000043014e5009003010e4c0009b404ab4000000463b900000034eec800077814ba800006c31ba4000000149d9000107007e900010a83374800047046ba40200280d3a300027e014e500005d00d7280002f004b340001a0052da0000090296d02580a00d62c00004005354000000337d90000bd0148500008f8135c807c01c04786000000305d9000164026b50000000e87c40501a409a66000000403f10000002d9ec8000001947640500187bb460001f6497b20000fa014cd0000001277c400003424b540001e800dd201400701ac180000a0134e805022c02f2600000061df1000014053f101280d805e4c05004801f26000224221b20bd01f014c58208108134ac09c050259560001600298a05f014006c18000000b1fc4000364053540001240adaa01b053011e180a04590c62c00044802f6400002815dca0001d201fe5000000165f64000424098f400022204d5a00005701fcd00880d01352c07802c0a5a60000005adb902801b014c580001081c66800000062f720000501615a01b014069c183e80a005e8c0000009c7b200017a11f5a000000311ec80005300a6a800022c24b340001220d3aa01b014029c580008d008f880002e82ef9400017a03f5a01f01400dc580000012cf640501a4863160000360298a0000bd00cad0000000fd74400041c01ba4000000369d900001406fe500a009034f0c07807405316000220052f200011f242e900003b808f880000006ebb20000002f3d9000000357ec94880f00a62c00005004b9406e02804d2b0000141eed9000005814bc8000224053540004200efd201f006011e180003a008f2804c06c0531643c0280d3a300000b067e900007f810e6801c06809aa600003c1115a00001e04fad000078014b6806c0500a556000110029aa00004f014d500a00300d60c2e807c08716000016125aa01b014026c580010f00a6a8000000d07b200016004d5a01d014069d182f80301354c05004801b2600030c03f9a01f0140269580005c80974806005001f4600003c0d3d200011201fcd00000e80a6a80000005f6f201802804d2b0002e00bdad00007880966800032004754000000587f100000001eec80005e812568000a44053540002125b8da0000140c6d50000000f07640000006c3b20000005bfd900000b03ad900a010814aac0005d0087340360281258b0000000b1ec80000d813568000000c7be20000005d9a9000074007e900000a02a6a800007841b9403e0280178b01401208dc580008e08df280000008e7b205004e028ab000000152dc80000d86cf280000001a7e20000422059a0270140295580000802ff480000007a7b200000036dd9000000000fc00a045932e2c00000064be200012e12daa00008f0296d0000f2049668000050a175400003e052da02401402695800064003ec800010c06f34000028081aa000014038cd00000f01ff48000000d23b200c03404d530000001c0ec80000a134668000000123b200000020de90000002fcdc8000740097280000483e7a40001c2029ca00000023aec800000107fc42f007cb97160003ea00db2018014006d180a045806e2c0001e005354000066029aa0000fb012cd0000000daf44000000767d2000028115ca000043021cd039005804e4c00005078b640140280358b00000003ff88000001195e4000048417a40000281ff9a0190140295580a03490fe8c00005086f440000005f7d9014009026a580b00a00962c0001d001ba417403e0298b000139029790000bc010ea800005087f54000000095d9000055011e5000023821e680000441439402811604d2b01e00e014c580000381678800007c6db9412e0280138b, 0x1401200bc180004b80a6a80002e409ae40000281f3a2000000360ec800000008fa400010c0535400e04c06d6301d014007d18000788134e80500680871603e022052cb00008b092e50000001087640004cc0a5d400003c00fd200027e014d500a00d014a2c00070004794000282052da0140120294d80000882472800002c2efa403e0281298b0002d501fe500a005804e4c00069406ba400000039bd902701401ac58000e202b78800005041744000532028ba0000120e7e9000058803f4806c01c09aa60000241258a0000002eaf88000110836a824405004b1617a03e00d5300008e026ad00a00490c62c0000507bbc4000000099d90b201b014c580d80a00360c00031808764000000481d901701400bd1800000003fc410c044087160002020439a00000032eec80001f808f880000502bb5403e00e052d3014012006e181400b00a4ac000050173440000004bdd900015c026ad000004849668000000527d200017a02d5a01e014012c580f805810e4c000000b6bb204a0281178b00005d014d50000001097640003e83e7a402401604d5300010a00bd900000a0156a80001d0036b400000e091d200001104ae500000a14b68800041801fc40001d004d6a0000f9026b900008600a62800048402fa403c02801f8b0000fb0facd0000130ad5680002ec6e2b40001f604d3a000017092d500004000a66807405001b4617817403f8b01901401ac5829808810e8c000000643b212e02853ba3000103011e5000083005e880680980a4b60000280dfaa014012069d180000f0037480003480535400017a0115a043007021c980000a0096a800041409ae40280d24319302801e0218d80008d014bc800017c183a40280160efa30180140295580005a00a6a805003c1a74602c02804d2b0001e4092e500005880374806c01809aa60400280258b000014218cd00008580a6a80002f40873405e022052cb00001400fd500000382574815401c0478600017a00f5a000014038e500003b814bc805c07c053160000284d1ca0000d6014d500a80a00962c0000504575400000000df100005c026b900000016a7c40003540535403e00c052d30000140e0d100003a014b6800015806b940002fc043b2000103007e900000013d76402401c04786000180029aa000009048e900400a0134ac00002c24b6400000058dd900000028ef880500d80a62c0003f4045d400003c0cdd200000033eec809008810e2c00043009ab400042a00fd2000006048e900f04980a62c00041801bc40281281178b000057055cd00f01081346c07825405316000264052da0000141e2f1000000193f640000006ff7205e00e052d301400b071c1800064014ae80000503ff9402800e04d2b0000140c6d90000000a8f6400002c0c36400003c687d200e014007d180005d8daf4800040405334000028229aa00006001ae900002b804e6800010401fc400050c0298a043006021c984980a034e8c08c05001f460001e8023ca01f01400bc98000000337c42540501a7460001f40439a000093014d5000000121fc40002f4026b402801a0138b0000210269d00007e803bc80002540535402400e043930ba0b901fe1800097014b6800001812ba40aa00c023c30000001bdec80005e803568000384053540001b2043aa000000343f880007e96d36805014c047460001c004d7202801e11fa98000000fbf64000000b8ef205002823fa301c01b014c58001000036c800040c01ba4000028205ca00001f092cd004803008f0c1ec05002f46000028115aa02801e0148d8000000a47c406c05025b1600002823fa20150e1014c580007a003f480000007fbb20001740ebca0000bd014cd000083808f280000509973402801204d2b00b071026a9817803014b4c0004480273402800c04d2b03f021026998000000e976403805001b46000490017d201701408bc580000a0cc62800046c0a5d400008200de201001e014c5800000154f64000000c2fb2000244029aa, 0xe5014d500000019b3e400005022f340000284fbaa0000ba021d500007d00a6a800000061b7203c0280178b01408b00bd180a009003e8c00005018364000000225b900007701ae902b82a808e2c09007c0531604002804d2b01d0140295580000a0716a8000018133a400013a029aa01400f007d18000048497280000780a5b400048c03fd20002c201fad00014900a6a80001f40535402a02804d2b000014110d502b804808e2c05002c1a7460320360298b0000b10296d0000458496a806c0980a4b60002e40439a00004f026ad00000a005ea8000198047c400017a2075a000080014e500006400d66804408409a560000d2052f205d014006d183b00a004e2c0001a419fa4000000052f90000001477c85e00f805e4c0008c0027940280d2431c3000069092d5000000033f640005d010334000028431ca000284014d500006d00a6680000008cab204a0280138b0000480296d00f80a045e2c0004180a5d40001785cbaa0002c2024ad0000b100fd68000050a6354000300043b20000ef0eef100a00900368c00006c15b94000076029aa0000190c6f100000015d6e403005022f1603615e0298b00001f2e8e90000000c2764000cb407b34066028052ab093014007d1800009029f4801c08409a660003c80299a0000002f5dc800077004f4825405001f46000000275d901400f006d180a04581342c0002f4b76b40003a4023ca00000b092f100000011f76400000096bb20860420529b00005f00de900f80a034e2c0002f42f33401c02801b2b00003f0297900000e08dea815c02c0474600000063ff10000ba014d50000f10496880000005c7d201604c0715300009a011e500000d8307480002f4046b4000094052da0550110296580000a06378800029804b3400000065bb9000101014e500007200a6a80006240873400000036de90000a4011e500008d80d72801c0a40b1c60003c8125aa02401408bc5800014081b680002e8447940000860819a01f01400be180003f803f8800040c0a5b4012022052cb00001e038ad00000a01c6a8000000973e203c0281ff8b000014268d500001c80a6a8000740047c404a028017a30000ef01ae500a04a004e2c00000071be202802204d2b00009a007e900606d00a62c00002c47b640280343318b093014006d180700a014aac01808409a6600017a1754a095014006d180003080a6a800007c24b94000082052ea02801e014a584980a14768c00029001fa400017804d3a0230140295580002f805f4815c07c047160001e01ddd20000140ffd500005e80a72800000054df20003ee00dd2000025092d5004803814b4c0000509979402002800fa300017a021d9000000179f6499c05022f160240420529b00b009021c980000583af480004000531417a03e0234b01e014102c58000ff0037480001046139402800e04d3300032d103cd00005e85cf4805c01c0a5c60001da029aa00001f230e500005c80a688000000bdf721b202800fa3017007067e18000000c0f64000000497b20000502015a00b0110297180005d00df2807805009a960281160d38b022014012c580c809003f0c0003d00a5b40000240819a02501f014c580000008e764000000abfb2000280052da000000257ec80a04a005e8c000000a6fb2000028205aa00009a006e907701380a68c00044006ba4000000391b90001ef060e905e00f97264c2f407c01ea60000280c1aa01b014007c184b80f00a62c0003b807fa4000016035d20000bb0506d00000009ff64000238053140280d204d63017014009c5800040010e6800029001ba400003c023ca0000001cfec80007d00a728000000c07b20360280358b000000186ec80000018a76400005009ad4028116017c300008c014d5004803014b4c05004801f8602002800da3000100026ad00001f8c0f4800025024b54000162023ca01b011026a580001404756825c0501a74600053c029aa0001070296d03800a004e2c0001a4047c402800c04d33, 0x55014cd00000f82e7480000501433400022400db20000bc0bad500007780a6a807805c053160001900379a000053026b9000023805ec8000000753b200007e035d200011f009e900f80400a62c000afc07fa40280120d3930000001d3f880f003014b4c00034005334000000177d90000002a5f8800057013568000050027340260280258b041009021c580a009014aac05002c0274602802404d8b01c0140e7d180007899bec807c05001f160280240cf8b0001c6011f100b80a034e8c0000008bfb202801600da30000a60269d00a007814aac000424025b404e030028ab000017014d500005c00a6a8000a1c053540001b4029ca09501400d95800074112f880000180a5e40000de04d5a00008f021cd000135047f4800007c0873400000049ff100001f26ae90000048496a800019c01ba40280241258b000012026ad00f00a005e4c000000c85f200000056fd90000002b3ec80003800a6a80007900539400000c125aa00e01401ac5800000090f64000000b33b20001b2025ca000014064d50000000c7ee40500980d256000000654f900001f0e0e900002080d72800005046b540460280358b0000001b1ec80004000a6a8000a2405354016052060b30000e1014c500000a0886c80003f4069b4000036237ca000000326f880000017ef640a00880525600003c1259a000014077d500000a005ec807c0500271602c0281178b0000002e3ac80005e8115680501a486346000238023ca000177021d9020805810e8c0001980a5e40000281158a0930140295580600a004e2c07c05001b1603e07e043930000f0014cd00000a10c6a80002e82e7c402e00e035c3000111110e90108130148ec00019c19ba412a028052ab0001c8011d500000013776409402c1c7260001de037ca00000018aec800084805bc8000000a537202801204d0b00011100be900580880d70c00008c4073400044403fd2000069092d90000e7808f2807840405316000000125b900801408bc581180f805e4c08805009a5603200e04d63000113014d50000200134e805009855e5600023800fd2000051014d500000a038e2805022c01f160480280138b000056021d500005e805d4800038409ab400005e0439a00026c012cd00a02480d62c00007c47fa40000281cfa201f014069c9800000198f6400044801f54000202029aa061014006d180000a047e68000000be37200003e0299a01e007011e180f820810e2c0002c002fa402e1fa028ab00008a026ad00f80a005e8c0002d805354000134052da00008b021cd00a00381358c000000ca77200039a023ca00c01400bd185800d80a62c0001800876400021203eda02501411ad18000000a1fa400004413394000148052da00008100bd900000d88874805002c09a4612e02800fa300001e057cd00003d80a6a80400500a556000036017d200022d00be9000003808f8800007c24b5405003c0292b00001406bd50000060496a80000782f6b403c02801b8b01408b009c58000388135680002f40535400023800dd20140260291d80000a132ea8000000c97d200017a5bf5a01408b006c581e80a0134ac00039c09ae400012404d2a00000023fec80000012476409005002f4600002805daa0910140269580005e858d6800058009ab40000003a5e9014006060d180000382674800000015f720322220298b0000001adec80f80a047e2c0500241a71602801a0d3a301e006011e18000001aa7a406c05008716000000393f10000000bdbc80a00301358c000050037540001b40439a000000238ec80007b80a6a803007c0531617a03e0525b01e0140269580d80a014a2c00013c0531400004017b5a000024092d500000a02b6a800007844b3400005e0299a02701b014c580f80a01342c000000683b212e02800da30140120296580005e80ad6805002c0278600000c023e2000288014d500a045834e4c000480053540001bc029aa00011a01ae900014c80a3a806005006b160004ce0299a, 0x9501401ac580a00480364c00000049fd200033e029aa00000017bf481000a045e2c000000ba3e200002e201ca00011a021d9000078804e6800041c0533401c0360298b00013a0296d000000096f6400006c1079412a0281292b0000001b6e480f00a005f0c0000501a75402a0281178b017014006d18000f2049628000000be7e20004620eb9a02301b014c58000000f7f64000468907a40000ee043b2000000221ec80f80a008e2c00042441db40000280718a00026d08fad05d17600fe2c00001c24b640001fa036da01f006021c9800000111f640009b407eb40000e80439a000014268c50000001a976404801809aa600017811f9a00001427bd500000010dfc4000050443c400014a029aa0000bc01fcd0000908037480500181934600003c125ca01701b007e180003180a6a800005002fc40000004d7d900010000be900f02b808e2c06c02c047860000004e9d90000f0014e500000a0f16880003680535402804c0718b0000e8009e500007c804f4802805004b160000281ff8a01f014007c980000016bf64000000a53d200002807faa00000034cdc83a00a004e2c0003ec027340000d2125e2097014096558000c1810ec80003c402f640003c8029aa000000092f48000000c2ee40003b0053540200280358b0000280ffad00007887866800015c0475400020a013d2000000214ec8000000d0fc40000980e2b402c0280138b02501e014c580a00d01346c00001824b64000000671b90001c9011f100005e808da800023802fa4000000684f9000158038e900000a14eea805001c1af460000ec029aa00001411ad900f80a034f0c000000c0fb20001de649aa00001408fe500000a081628000024173a400003c1ddd2000014052d500000f80a7280000008c3d2000000389f10000001aeec8000001aaf640940501a7460000280fdaa0141e2092d180400a004e2c0500241cf160000280efb201c014012c580001280a6a80003fc09ab40000ae00fb200000e0ffe90000140815680002e423fa4000238052da0000140dbd500008d810ea80003a002fc403e02800d93014096012c580a045808e2c2e807c09a960000e80299a00015b026b500005c80ff4800007cb9fa40001243cbaa0000bc2e4d900a004803e2c0002f401ee402801a00fa30000fb00bd900014980a6a80003c407f34000224023aa0000000eef880002a810e68000a78053140000a00439a00b01a0296980009f814b6800000017fb20001de043aa01e011029658000000b9fc400010c0531409e0280358b0140260293580b00a005e8c000340087340000120439a000000075ec80013f00a6280780502531603a0280358b000026102ad00a045803e4c000000c83b20001c0013d20000120c6e904b80a014aac000000d73b2082306043a3000112007d9000008814ba80000502d75400000059dd9000014053d100400a005e8c0502501a74600000029dd9000016092d5000033808f28000000553b203c00e052d3000057006d900014b80a66800043002fa400003e1d1ca00001f0f9e900a01301d4ac000050253540000005abe900002f014e500003480d74807802c0872600002815d8a00001b11ae90000f682e74806c060053160001f603f9a014009006c580005e8035c809404802f2607e0120439301400d006d180011903ad6800000006bb200004a1d1aa01400b007d18000000fef6400063808734000098052da01408b069e1809029808f0c0000500b3540004c0029aa000267014e5000000178f640000004abb20000360efd2000043026ad0000040496a800005022f9400003e20bd2000110021d90000000f5764000000c1fb200000e052f201f016014c580008300d728000050183c40500280258b0000001aaec811805804e4c00046c053540000280df8a014012069c1800003833f4800002c0876400004a20bb2014012029c58000038496a800005004b1402811600d93000299014d500a0148152ac0003c00873400001645dd2, 0x1030186d03180a00368c04006c05316000046017b200001e014cd00000a074ea80002480a5740002020298a0000001daf480f020810e2c07005009a5603c028017a3000103021cd004808810e2c0001d4047940000240c1d2025014007d18000488496a80003c4ce73402812c04d2b01f01400bc180005880a66806c05009a3604620c017a300010901e6d00007580a6a800005019b5400000023ff10002c001fe5000014080d6804c05031b4600000042fd9000000164f4817810814a6c000000833e20000280d3b20000d926fe500a00d01352c000000537b200000c125e2000000338f480000000a6e400017c01fa400003c125aa00000014aec800020810ea807c0500a5360ae00c023a300001411af100301301c54c00007c39fa400003e1258a000000198ec81000a005e8c07c244053160001e0029aa02801e0148584b80a00d62c02401c087260000ea00fd2000014048cd000000084be40004180535400020e20bd2000000111ec80007e810ae8000078d1394000022035ca0e8014012c58000000d27640002f405314000032191aa000014077f1000012873ec800050c0a5d40000284cb8a000000188ec8000630135c805405002f460000006b7e900000020dec80000011a76407c05001b8600020204d5a000074014e50000000e972405c01c0874600021220cea01b00b02969800027805f4801c0440a5c6000000377d901e01f014c580000a0416a808805022f1600038a0adca0000280bdad0000100496a807c02c09aa60000006b1b900001403fd9003833808f0c02c0440874604a02800da301e00c014c580005e814d681040fc08746000000453d90000f4021cd00a04a003e8c0000002f6b2000000689e900028d01fcd00001b80a6a807c2c4053160001b003d5a0000c8014d50128058134cc07805009a160001b0029aa00001404acd02a80a008e2c00005424b5403a0360298b0000ad014d500a0148172ac00001c06ba40000be013d201f014069d182980881358c00006cb0fa40003a8023ca0000570295d00004b849ea800005023f54000000161d900005f006e90000e9808f8800007c0535402801e0eb8b00c014069d180004b84aea805022c01f860002060299a0000110bbe500005e809d6805002404716000018029aa02001f014c581400a0134ac0002f40a4f400002853bb201400d0295580a03481348c024018087260000ea00dd200001f2ebe500005e81356800044801fc402804c0532b0000fa014c50000000c36640780900531600002804d2a00001b069e900011b804f2805022c02f0602802400f8301402603c9580005e004e680bc0500a53602a03e0298b00001e359e9000083810e680001140535400052e029ca00000001bec800000116f64000000d27b200010c029aa0240b1014c580a00900d62c0180440a5c6000082029aa01f011021c581000f80a2ac000000773d202812c4d18b0002c20b1ad00a045814a6c0900501a74602602804d2b000019055e500900881352c00006c41b9400000e177d2014009007c980a00780d62c05025001b460001161258a0000fd0145d00001200a6a8000484047941220281178b0001120295d0000001ad7c4000000d67e2046212028ab00000601ae90000001237c400095405354000000585790001fd006e900000018b7a4000000d5be202e02800fa301408b006e180000d81ff480000507bb440001243c7aa01400b011d180002a80a72807805022f160001f404d5a000014050e500a005814aac05024809a5603e00e043930000f4014cd00900381354c0500241a78600005e029aa014012006c180006c8135a800048401fa40000003afd9000158026b900005e005ec808c41c02f260001a0029ca000014009e500f00a034e2c05022c1a7460002ea043b20000670296d00003300d74800099c05354000124023aa000000129f884980a00d62c00005022f54000000613d9000000162bc80d01081346c0003c43bf5400000c177d2, 0x111006e900000a097ea801804406b860860280438b0140070269180002f814b6800008c1df6400001615dd200001403ff1000052010e6800015c753340002c204d3a000000213ec80000d803f4800059409ab40000ae3a7b200000008eec80000a046ea80000783a39400051a03fca00001e0f9e90000000a33e405006809a5603602815d8b0090210294d80003a814b6800044806b34000028095ca0000141e5d5000053005ec80000783ef340003040439a00001427fd500000a0336c80000007b3b20000004ebd90000bd0bbad11980a004e2c0002f401aa400004c2ab5a00000015cec81200a003e8c000048443a40003ae023ca00000b06fe900008180a728000000847b200003c20bd2000025043cd00000009b5e40002f42e6b400002853be200001200be900f00b00a62c340088053160440280138b019009007e18000048206680000003a3d20000001f3f101400b01ac5800126005f480002c001ba403e02800da300000015aec80a04a014aac0001d0053540360280258b0000000fbdc81780a014b2c00007c14fa401802800da300000030dec80000d014b68000000b2bb200003c0b9d201b01400fc585e80f810c6c0003d405354000000339d900015f026b900b00a034e8c000cac07ba4028052058ab000235009cd00a00301348c000000417e203c0100298b01408b0296580003f80a6a80000580535400017a2435a00001b006e900a004803f0c0003f4051d4000000611f1000179021cd00a009010e2c000198173c400e0ce052d3000000332ec805810814acc00007c29b3400057e163d2000106105f10000000e5ee40002840535403c02800f8b01408b007d180a009014a2c000268053340280160138300000005cf8800000128fa40200501a746000028211aa00029901455000000195fc409c05004b1617803e0238b024014006d18000001926e40000200535400000057ff1000014073d500000014b7c400029005334000000577d9014035026958000000867640005f408674000000555d90000f4014e500001188dea808805002f4600052e029aa00001e021cd00000a04fea800002c10364000176052da014007069d180a004814a6c000448b333400017a0155a0000e7009e900000d83374800005001f5400044200fd2000009092c504880a004e2c24c06c05316000000407d90000e100be9000058810e6806c08409a3600003c1c1d202511c014c5800003911f4825406c053160000003add901701402955800034810ec82f007c01f2600002851faa000022092d500004000a6280003f801fc402801200dc300000b08ae900002982b788000000087720000004d5f100004d014d500881301c52c0780500271603e0420529b000014058d500c80a00962c0480980a4b601601204d5300000022eec80008380a72807805001b1603c07e0439301408b006d180a03490c60c02805009a560000001c1f10001210296d000000120f640002b0053540000900439a000028080ad000083010ea8000154053540001fa1f2f200000025ff885e80f80a46c000050143540000284318a0001c4011f100007e87dae8000cac40fa40280120d3a300000024df88000000d4f640000005ab7200000e125e202201f014c580c80f803f0c08c0504174600003e0819a0000bb1b6e500006800a6a80002f4072b4000028013aa02301e00bc980a03480368c00002c1c7a400001e1ffd2057007011d180a005814acc0007bc01ba402e1f600fa3007026038a981000a004e2c00005001b5400007e043b200000023cec800125005f482e407c04786000016125a201b014071c580000902b728000000a1bb2122028017a3000000131ec80000a1476a83ac078053160001dc023e2000000222f8800025010e68154044087160000002bbb900001e11fe90000400135680540500271600023a029aa01e014069c985e00f80364c00017c0479402804c06d2b0000d900bd500008d93cf2807c05001f8600002818da2, 0xc014029558000470037480006180873402804204d2b0000002b8ec80d80a005e2c0540501a746000028091aa01400b07cd180003400a6a80000004ef7207e302043930000e3014d500a0130148ac0000540535400012a129aa0001d6011e504b80c00a2ac0000504675404e02804d2b00001b0296d000000027f6400002c8b3a400011e04d5a0000002c2ac80000d8266680001940535403e0281258b008014007d180000f8135680000440875400021800fd201e103014c580000c85ed680003a001bc400003e1b3ca00000021aec800000197f6407801c0872600051a03faa01701401ac593480a045e2c0003ec01b64048028052ab0000e0011f100000009a7641e405002f46000028095aa0000101036d00000013cf64000000943e205e0280538b00601a0296980001780a6280003ecb1b340001de647ca0000002b4ec8000000ef7a4000130087340000280dbaa0000002aeec80008180a6a80a005022f16000134029ca016014006d185e85e00fc6c02c1c40478600017a0295a01408b069c1800003810ec80000004d7720004ce0298a01408b029c580c80a0134ac00004846ba407e022043a3018014012c58000001927a400005022f140002380299a000000315f880007e80a6a8000290053940000006c3d902f0140295580000a030688000050a6f34000000465d9014009029658af00a0134ac00002c0e3a40000240efd20000002b2ec80a00580d64c02005001b460000002f9d9000000272ec80004c00a6a808c02c0474600000069bf101e014011c580000a0f1ea804c05022f1600021800dd201408b0295580f003010e4c05002401f4602811604d8b000112013d500002c803f880009b023f3402800e00da300026c01fcd00002b0135a80000782f33400005e04d5a000203006e900008f808f8800032004b340280d2023a300009201acd00007f805f480004b40a5b40000d8029aa0000001d5ec80a034814aac0000500475417403e017c3000166026ad00005d1766a80000500fb540281161258b00008b026ad000003010ec80000007d3b20000004db790bd01f014a580f00a003e4c14405006b160001f602daa0000f4014d500006d00a6280000008dfd20000c004d720000000bcdc800084808ba80004440479412a02c0292b00009500bd905e00f814a6c254050a5b460000ca0bfd20000002edec80000a026668000000d4fe2028016052e30bd0b901fa9800000104f640007900531402800e0cda3000007217e900002a829f4800000080bd2000194029aa090014012c580000a003ec800002c40ba400017a175ca014009006d180001680a6a810401c087460000320d3e209a016014c580f00a034f0c00014c027a400017a0234a000000187ec800033010ec800041c0535400003c029ca0000fb007d500005e83ad680000008efb2000124052ea00010900779000088803f4801c04406b86020014029a30000c9014d50000000de764000000b13b2000000355f10570110295580008d8097280002c0047940be00c023c30260380292d80005880a72806c05009a96000000327b90000da026ad00f00a00364c0000782e7a400000062fe9000138014d5000053004e680000501a7c40001b41b3ca00005b055e50000001af7640003c407b34000086017d20000ef012e500000000a7a400015c06b343c80281258b000229007e904b80d80a62c0002f401ea40101480298b0000b90b1e900f80a014b2c00007cb9734000000201d900001f1b7cd00000d808f2800001c173c40000005b7d9000071077e90000001687640002f406ab402801a0358b000014048e501280a014aac000000893b20202180298b000014006d900005d0135a80000002e7e200016000fd201f014007d1800000173fc410401808746000032095ca000000304ec80001188d6c82e407c0a5a600000e06de20000000f1dc80000a1476c803005001f460001340439a0000ee029790000848033c80000489c3a400004c2b35a, 0x1429be500008300972809402c02726000000601d90140070295580000018df6400010c10794000126117aa0000002f6f88000130ab56814c0240478602800e0cf8b01400b01ae180a04580360c0004489376400010e029aa0000bc007d900002a80a62800007024b540000280a18a0000001c7ec80000018d76400005016b5403c0440298b01901e007e180000f020668000000ad7b20500280138b000096092d5000010814ae80500241a70600002407fd200001b092cd00a004814e2c0000007e7b20004600ebca00000016bf880006800a62800019c087340281164cd8b000014009c500004a834ea80000008afe2000134029aa00009201ae5000119007d680008cc0535400017a0293a0000e002979000067803f88000000513b20440280d3a30000001f0f4800080805f48000a2c053540ae0220358b0000002e3ec8000d080d7480000a0342b403803e0298b000100011e50000c2010e6800029005354000044029aa000019007f10000000206e400005055f5403c02800fc3013014009c580000a14e6a807c05025b16028012052ab00b0710296980008d8135a80500180474602801204d8b0000000e1ec80005c808f880000009e3b20280120cf8b0140060295581f810814acc07805002f0600000036fd90001f4006e900000a0267280004c40a5b40001e2023aa0000001c5ec8000b8810ea800015409ab4000062029aa000000235dc80002801356803805004b1600017800db20000ef026b500000004576400005001fc4000082025ca02501401ac580000012ef640000502fb5405003c01753023014012c582b8ea008e2c00040001fa4050028017a302300b0295980a00484962c0780500a5360001a004d5a000209006e9000160058f2806c01c0478600001204d5a000014110d102b8e9808e8c0002f402fa400011c023ca00003f040d900a005814e8c00080801bc400003c1cfd200a01408bc580000f049628000330053540001fa024da000112111cd00000a005e88078244053160001b2013ca000224007e900007700d74800007c31ba417a03e0292b0000002c0f480007800a6280003c401f640000e20d3d200011f0297900b809003f0c000000927e20280d2052b3000000294d480f00a00370c0000a024b540000000e3d900005701bcd0000348496880000500a5740005d803f9a01301400bd1809005808f0c2440501a746000520029aa00003d01ead000049014ea80003e4047c4082042052ab00003d014d500000012576400000039fe20000501e15a000000092d480000a033e6807802c09aa6000122029aa02501f00bc980a00581368c0002f406eb40000002c1d901b01400dc580000a150ea80003ec0475400011c00fd200001f2e5e500f829808f0c0004440a5b4022034052cb000014099d5000011834ec800002c18364000184029aa01e01d0149580f00a034e8c00005001bc400020a023e200009b014d50000098496a800044009ae40823080438b02801f014c580a04a00d62c00040001ba400003c029aa01c01408bc580f80a034e0c0003e802fa403600c023c301400b092d180000a14778807c0500a71600002811f8a00000b026b90000490136a800006419bc404003c0298b00001f014c500005e810d6805025822f160003020439a0000e8007f10000001a8764000000a3772000396023aa0000d900bf10000780135680002c40535403602804d2b0000002abec80005e81496800047008734000000563e90000fb007d90000000c8f640a009c052560000b8023e200011201bcd04700a00962c000000c1bb20001cc029aa0000f1006d900005e813d6807805405316000000285f100009700bd900380d014b4c0000005c3b202603e0298b020014069d18000000cb76400043004794016034043930000140d7d5000058014b6817c0180a5a603e028052ab01e011021c580001000a6a800005019bc402c02800fa301f014026c580000015cf640000007efb20000005d7e9, 0x2a8ec80002b80a6a8000000d7fb20460160359300e0140269580005d005f880001c4047940ae0360238b00000708ae90000208135a80500440a5560003d0125aa01901408bc580005e80a5a808c05009a560001ce023e20060210295980480381354c00004819ba40001fa1f4da000000168f48000fc803748000470053541260280258b0000fd0263d00008f80d74805002401b060280d2035930120210268d80005e014ae825405004b16000000071d900001429bd5000090810e6800005006b340000004d1d90000bd0b9b900b87d003f0c00041c053140820340438b0001f0006f100a00580d68c05c01c09ac604402800da3000006040d900000017f76409406c053160000e200fd20000001aae88000001027c402c04409ac602800e052b301401208ac580008480d3680003d009ab405a028052ab000112014d500000384968800005013b5402800e0cf930000001b5ec80007080374807c0501d71612202800fa30000001e2f88000000a2de400005018b540000001ffd90000ee01be900a03490de8c0780500a5960000a600fe20000c8012d500004900d6a80002e807f9400021c029aa00000015bf480000a10dea80006280873400000c115d2000000323ec800053052668000000cf3b200012a0d3b201e014007d180480301354c0002d802f640000281779a138014029558000000fe76400013c40ab40280d2052e301f014007c1800000125fc400029801f54000028052ea0000002e5dc800083813568000bb007f940000002e9d900010523fe90000000dbee40001a805354000028099aa01f01401ac5800080014b6800005019f94036022052cb00004f011e500000a087ea800000040bb20200280258b00c01401ac580f80881352c0001c401ba40140280138b00a01400dd191000a034e8c0500180a56600000055bd90000b90297900d80a04a62c000000d2fe200019018db201401a0268580011000a6a800048447fa404002800fa3000006092d100008d805ea8000000ce35200012e0d3aa0140120268d84880a00368c0003c40a57412a0440292b00001e333e900000a08d688000484053340d002800fa300000031dec80000a01d6a80500a44bd5602a02800fa300000029eec800000146fa406c01c0a5a60000003ed7900004f007e900000a03be880002380a5b403c02800da30000fb007f101200a00d62c06c02c0872603e00e04d53007011021d180800a007aac00024879f5403e0281778b000000043ec80002a80972800007814fa400017a0315a01f014006c18000000b3fc40001d005314000000667f100000721ae900000013f7642e407c0531600003e5cbaa0000bd0bcad0000000bc7a40700500271600026c0527a0000ee014d500005e08e66804802c0a5a60000500e95a000014295d504480a00962c0003a00a5d40001f2052f2014096009c580500a005e8c05001c1b74600003c14d9a00005f062e9000000029fc40003ec0a57404002800da300000034adc8000fd80374800046809ae403002804d2b000077060d900005e810ce800091402fa40e40280138b01408b007c18000001a8fc40000002bbb200008607fd201d014012c580b80d80a62c0004140a5e402a02800da3000112007d100b00a014aac000754047940281160358b000077026b90000000e77c406c0180a5a60001c0471d200000a092d50000278037480000005ffb233e0280358b0000000a6dc83280a00368c07c01809aa60001f247dd2000074026ad003008810e8c000a5c0531404a236017a30000c6009e9000040005f480001700a5e40000000dfd90000bc011d5000009034f480000005dbd20280d20358b00029f014d500000018976400000004bb2010028052ab000000226f88000000937c400032009a74038028017a300010c0296d00000012676415414c04786000238029ca00a01f014c580000a01a6a80780840a5360d802800fa301409600bd180000590c74806c05002f2602800e023a3, 0x92021d500000a05df280780501a70617403e00dc301f01b014c580000f0515680780500a71600052804faa0000a2014d5000012805ec80000008f7b200003c0298a0000e70297908200f00a62c0009a405354000124052aa00000020bf88000fd00ff4800002415b94122028052ab0000002e5f480600d80a62c0840980e2360000a6023e2000027092d500000009876400017c173a4000172177d20001fc006e900005880a6280a00501a74603602804d0b000043007e90000088577280002f4076b400005003d5a014069029d1800000164764064050443460001d0035ca0000f901ae900001400a6a80500180a5c600000046dd901e013014c580000a034e880000780cab400000017bd901f014021c580000a014ea80000500cb5403c028052ab000000265ec80000a08fea8000738047c400003c2475a01901400bd180007d80d66805004809a96000000029a900010a014d500000a091ea80004100535403c02804d8b000009060e904600a00962c02c0980a4e60001a6029aa000006102e900000a01e6a80002980475400003e3715a01f0140294580009080a728000a0c053540000281e5aa02701f014c581200d80a62c00041406ba417203e04393013014069d18000779917880001bc047940000002fdf1000014048c50000001527a425c05004b1602c0280358b0001420297900000a10dec8000b0806eb4000026029aa000012011e500e80a0134ac0501a409b460001dc043b20000070aee900000c8496a80003f8053540005d803faa01e014092c580014d00a6a80000007c7b20001243c3aa00001e026ad00000009f76400017c0873400002804daa000014067d50000001787640800500a55601604c07533000173021d90000fb0035c8000078367940000b8035d20000001a6f480000582b7880000bc02fa400014c00fb200001403fd10000450257280002c409ab400000069fe9000075021cd00017105ed680004ec0a5740100280358b000294014d5000021803748000a3407f1402a028052ab0000aa014d500a03484968c0001a409ae400000e0dfd200001404ac500000007d76400013c0a5b400038e023ca0000001b2ec80000a0496a800000009af2000116017d201901f014c5800009003f4805c0503e7464380280d3a301f0260292d80002d803f880440840a55602800e0358b000000346ec80000006cfa406c05022f16000236017b200021c014d50000000ac7c40500980e23600012e0d3b2000103014c5000042803f8899005022f1600003e36bd205f014006c58000000d3f64000000777b200009004d5a00001429dd10000830135a80000500c3540280120eb8b0000001d1ec80009a014b6800000068b720000340439a02f0140294581381200a2ac13405006b1600000c15dd2000028103ad01400f08196c0002e8027940360280d38b000011040d500005e85e4e810c08409a360281160438b00003f026b900000f82b72800038006ba40000280f9aa0070210295980009a814ae8000384047940000003e7e90000001faec8000530036c8050068143160281160528b0000001eef8803833810e4c05002401f06000500029aa0b901f014c980000f9727480007140479400022e029aa02701408bc580002501356800000090bb20001fa028aa055011026a580a009007e2c0002f403ab4000000459d900000014b7c80003780374805002c1eb46000114023ca0000ee014d900a00480d62c06c05002f860000005b9d90000da00be900005580a6a80003e00535400002400dd200005f014cd00001185ed6805001806b1600000058bd903f01a021c980000f83074808805001f4600020604d5a000007040d900480881352c000000cefe200005e03eda0000002eeec80005d810e680001e4053540000280eb9a00000026dac8000001366e40000004f2f20001c200fd20000f4014c500000016c7640002f42deb405e04c0525b01e01429bc580000010b7c40000006afb2000036125ca, 0x14007092d180005e803748000000af3b200000e04d7201f018014c580000009ef640002cc0535402800c053a300000015ff880000a05dea80002f404ab4000164029aa01401200dc580000a00368805002c1c7260280340958b00001421bf100002c80a6a800010c0a5b40001b200fe20000ef009e505e00f80a62c00006c173a40000004add90000b9014d500000f83bf48000050a3b4400017a01f5a000286014cd00014080a6a800037c0535400017a0431a000000208f8800022805ec806c0200531600057e037d2000025077d900000a1336a801c0680872602602800da3012006011e18000000c4f642f02e407f260003e200dd201e006026a980000a0f3ea80002c0087340be00c04393014006026d1800029814bc806c05001f1602802404d2b000014035d500008900966800032007f3400000059fd9000121014d500000a0336880002b80a5b40003f0029aa02310900b5980a0078134ac0002b81333400002823fb200011b00bf100000017d7a40500980e29600012e0d3e20000bc075cd00007d00374807802805316000138029aa00001b021cd00a00304968c00001809ae400014c052ba0000bd2e3ad00000010776400015402fa40280240178b00000b050e900006c8037880000503e7540000005c3d90000ef00bf100000d8707482b006c053160000283319a00006f0296d000088004f480000009dfb2000022071ca00000017af880008480a2e8000444053340140280d3a30000f00efe500a00880d62c0000480a5b400003e5cd9a0000d000be9000005804f48000000a65f2000014029aa00601a021c98000058caf4806c0500271600020c4efca00000014cec80000a082ea800005c443c417203e029c300001411ed500000015b6e40002f006b340300281178b000000245ec80d80a00362c06c0fc087260000cc04d720000ee014f10000f98037880007e801ba412602804d2b00009a014c500008900c6a800017c0539403222400fa30000bd0148d00007f808f2825405009a5603c0380298b00001f11be500000802474800001c0e3a40000280b9aa000000324d48000000fff6405001c06b2600000033bd90000a4014c500f00a04b62c050024087160000280ebca02301b00bc980001404d5680002c0053340be02800d93000014296d500a004814a2c0003c43bb64000000101d90000ef01fe500000a01b6a809c050027160380280d3a30000cd014d5000000182fa40005100a5b417403e5d5c300000033df48000bd810ea80000007afb200020c017aa00001b11fe900000e00a6a80006a806ba402812c0d3a3000069218e900d80a034e4c0002f02ef340001fe00fd20220140295580c803814b8c0001000a57400002812daa000000218ec80000d80a6680000402f6b4000022205ca0ba01f007e1800000137f6406401c19f860360820438b0000f000be900a03480d70c06c05002f46000028505aa00001f0506d000070814b680501a487746000028035ca00001e0c6e900004d0135680001c80535400007e017b200010901b6d0000000ec764000000ab3b200002843baa0000ea014d501880a014aac00000098fe2000000249f100006e014d505e80f80a42c0002280a5b40000004a5d9000006038e900000a0706a800000081fe200014804d5a0140070297184b94f00a62c05001806b26000172035d206a014007d180c80a004e2c000000732f2000036125aa014007067e180a005810e8c0240980a4b6000000395d90100140269580007880d668000000c73e202001c029a302501e00bc980000388174800000031be20003cc125aa01400b0295180000902572800010c0479403c0a6023c30000531cfe9000000080f6405002c1c71604e028017a300001f110e900000015f76432006c0531600011e017d2000055056e505680d80a62c00007c02fa41e004e0298b014006062d180004a834f8800058c09ae40001fe00dd200000033adc8000001766e40a0078053160000e2052da, 0xa014007d180006c814ba80002f42f23400000036bf101200b021c980005e85d5680003a0087540001f2043b200015e014d5000040008f2800003824b54000142017b20140290305580000a08ff880000006a3b2000016211b201d01408bc581d80a0134ac00008c24b540340420529b000000219ec8fc00a00368c00032c053540002000299a000014046d500000a015ea806c0500471600020a043b200001e060e900007a005f4800000015bd200000005fd90000af014d500000a0cc72806c01808726000212028ea000000225f880008880a7280002e4053640000005c9f100e01f014c5800045834f4800020001fa40003b0023ca0000f1338d5000000133f6409447002f260440280358b01900701ae180000d02066800007c107940000002cdd90000a62b3cd00b80a00962c00000022fb204603e0298b00005c021d900000009676400005028f54014028013a301c014007d18000000307c40480180a5a60003980236a0000fd01f6d000000113f640002d001fc4000000385f100a014006d18000e5008f2804005003f460001e2212ba014096007d1800086010e6800001c863a402804c0712b00011b11af100000a0226a806c05001f2600017a0294a00008e014cd14680f80a62c2f42e807e9603e16e0298b0000c6011f1000083805f480e405009a5600000066ff100013c0293d0298e7808f0c0000005bbb2000202023ca01701f007e180008680a6a80004700531402800e035c30000001c3dc80017480ff48000000c8be20000285378a0000d5007f100f805808f0c0002c0053940be02800dc306e014007d180005e85cd4805001817346028016035830001ff006e9000081812368000468027a4000000451f101401200bc9812805808e8c060050027160001d0029aa0000140f9d900004080a6a80000006b3b20360280d3c30000140f6d500014500a6a82e407c0534600010000dd200000018cdc80000a03d6a800000066bb2000070052da00001b014e500000483bf4800040401fa400000e229e2000106228f100000006d764000380087640280340529b0952990145580000f05d7280a00780469603802800da30000e701ae900004900d6280007a0053540000be029aa000014105d900005e808f2824405006b160000241259a014096006d180d80a00364c0002e82c7940000003c9d900028c014d500005c80df4800025401fc4000000619f1000014075d500000019876402c1c40872600023804d5a01e014007c180007880de680000005a7b200021220af201400601ae18000a28149e80003200273401c0281178b0000ff0296d00000005d7a400005017364000000251d901e01401ac585d00f814b2c0000006df3201603404d5300004b014d50000f10496a808c05022f160000280998a02801e007a980000013b76407804409a96000152029aa028014007d180000a14b6c80004300533400000068ff10000bd007e900a003814e8c000000567b2030028017a3000014007d100008c00a6a800015c14f640280d2035a3000000161dc8000000cbf64000000bb3d200020c017b200002411bd50000000b2f6400040401ba4000028035aa000000172ec84b80a0134ac0001bc123a40001f4023ca02001401ac580000009bf6400047c08764000000347d900000025bec8000088135a80001d002fa4000204052da013014007d1809003808f0c000000c2be20000361d1ca00001b0f9e900000c0496a8050068123160000002abd901e007026a980000387e78805001c09b460001f60379a01501401ac580f00a00360c05001c19f460003ba023ca00000014fec8000e8808f2800009cce354000190017b20000140e0d90000000e0ee4000000c0bd2000212042ba000111021cd00002601356800006c417a40220340438b00011b009e50000000c07c400007cb97140000ae0259a0000dc014d501400f00354c06c058053160003100439a028014006d180007d003f4806005023f1600003e235d2, 0x1f2e3ad005804814b4c04005002f460440360298b01901b007e180000d8206680002c008ab4014028052ab000000205f880005c80a788000000543e2000182029aa000116014d500a009045e2c000000bff720000004c5f10000f1014d500000302b78805002c09a6600003c1dfca0000003357c8000178037480000005b3d203a0280138b000000206f880a045807e2c00000046fd2000212029aa0000002d2ec8000080496a80000007cb7203602800fc3014012069c58000458037480000643e7c40001b400fd200000018ddc80004700a72800009cc93540000000abd9000000050ec80a00d02762c0000643ef540000280bdaa0000920269d05300a005e8c0005f0087340000001dfe90bd01f00ba9800040014b6806c05002f060004da0315a00023101fcd000004834f480002e8babc40ae0a6023a3000014198d500007718ef48000000343b2000580037ca000000009ec80008880a6a80700500a55602003e0298b000000195ec80a009005f0c0000503e7c400017400fe20140960295580000b834f8806c0500a53600000054fb900004f014cd00000682474800010460fc400020c013ca0000fb014d500000d873f48000338053540000361258a01f0140268d80d84880a62c000350053541260281178b000000270f880a00d014b2c000078443a412a0281178b01401a04cc580e80a005e8c0002f40525400002820be2000012092e50000e0808ea800007802fa403602800dc3000000313ec80a00380d68c0000fc027a40004640135a0000da006e900016b00fe6815c0480471600000031dd901e01b014c580000a063ea80002c0053540be02800da30000b100be900d80581354c0a00500365600e02204d6300000016ff480005e806d680003180a5e40000280b9e2000000110f880000a1516a806c2c40531600003a125aa0001010296d000000129ee4000000c3fb2000000017f1000014296f100d80a034e8c0004300539400030e0439a01f00b0296980005d0037880000003c3b203c0280438b00001b014d500013200a6a80002ec6df340000ae04d3a27e014094c581280a00962c0000007ebe2000016091d202500b0295981000d80a62c00041802fc403c0280528b0001e6014d50000000f6f6414c0440a5c603c04e0298b0000b910ce9000098014b6805003409a5603e03a0298b07801400bd180700a004e2c038050037460001f61f3b20000ee012e90000000dcf6405406c053160280d2043a300027c014d5000020804f280a00780a4b60001de1faea000092040d501180a004e2c0a00500a55608601604393000014021d500a00300d68c0501a40a5460200281178b01e0290322d80005e814b680500a40c9560002000439a00005301ae90000000dc5e406c0440871604e0280d3a30000fd0096d00000a014aa8000bb007f1400011c02d5a006011026b18000000d2fc4000050383c400004e029aa000014067c500000f834f4800002c12ba40aa016023c30000bd00bad0000641226c805022c09a3600008e029aa00000008fec80005c810ec800005039f5400000003fd9017009007e18000890134e80000941a7640003c4125b2000000194ec80980a014aac0480440a596000206017d200b009011e180c80f00a62c00029806b3400000067ef901400b071e180f01301496c0004f80a5b402804c052ab00001f106e500a01f810e8c05025004b16000236455e2070009007e180d803810e4c000a180539400012e00fe202f00b02969800047010e6800006c3a354000000585d90000cf014d50000128836a805002c09a5600000051ba900e01400bd180c80a034e8c0003ec01f44000140029aa000000177f8800020805f880000006fbb2000032029aa0000fa0296d00000f81ff4808c05002f4600046403f5a0000141e1d500a049014aac0000980a4f400001648fd2000000139f8809003814b4c32c078053160002e6081b2000067026ad00007e805bc800007815b9400000035fd9, 0x500241c7160180280258b09301400bd180a003014a8c0002f00535404620e0298b007067026a98058108134cc07c05003f160004620139a0001e2092f10000001a07c40003840533412a028017a3000000077f88000d100d6680a04840531600003c1919a027014006d180000a0426a805004809a160000003bfd909701408bc580c888803f0c000000bd3b200011e00dd20000bd017ad00000f80374800022c047940000000e9d9000121014c500016a00ff48040050027160005bc17b5a091286014c580000a0456680002f02e7640000c0023e2000219007e900000018876408c02c1c726000126125aa0001c2011f100005d81356805002409a36000000265d9000095092d500000382b7880000bc01fa4000000191b9024014012c58000e1808ea8000000987e202e1f40298b08001400dc580b80a0134ac00022c01fa403202800da3000000156ec8000000c1fc4000000b27b20360420529b00004f021cd00000a038e6800007c19ba400c04c0527300009a00be90000000b6fc424c07c053160280160e3a301f0210268d80000009776400089c01fa402a0281c1a30000140e7d904a80f80a62c000000c63e200066a03cda0000142a0d5000052005f48000000af77200024204d5a000286014d500000014bf64000400053940000280a7aa0000002e6dc80004800a6a800007846f940001b4023ca]
  | 7 => [0x6021dd00f00d76804c047d4000097f900004cec80400a6e80002a7f205000ff2011026f5003814fc806002fe400000ff1000118fc80a003ee800006bf2040035da013007f900a045fa8068123b400e04df201501aed00f00374801c19fe4028025aa014069f500006e7e405003f5403602dda028006f900c047f6807c063b4000167f9006029f900005dfe405002774000165f901200ded0000037c406812bb40000b3f90bc01fed00a0036e80002e7f20001bff901b008ed0098037c801809be403e043ba01b007ed0090135e80000d7f2018043ba000121fc8000337c424c0535401e04d7a057011f50108134e82540535408a043ba01e00aed00004e7e410408774024017da0000f9fc85600df6809008774022035da025014f50000057e406c027b400020bf900011efc80d80376800026bb203c039da00005cfc800052764024087b41de04fea01f014dd004814b680400535400006df900c014dd013804f68000337f2000039f90140269d011014be800025bf2028129ea01b00bf90000397e40003abf2062052fa00006efc81200a6e82f407eb40360298a0000e0fc835003fc8064027b4016043f2010026bd0080077c805004b94016052f200b071ed013805fc806405fd407e043ba0ad01bed078013f6801818be405003dda014009ed00e80a6a807c06fb403c053da0000a2fc80000f76441007bb4018037da02300bdd00a045ee805c053d4000163d901b026ad00c8887c80000a3f203c027da000069f880f810f680000a7f2000065f901e0297d00008ffe406402fe40280d3ba000000fc0000857e400048ff2000209f901e026ed04600976800034ff2000079f901f0296d012810ee80003cbf204e03fda02401bed00002476400041bd202c035da000013fc80e8135e80003fbf2028017f2000026fc800033fe40800a5f40860439a00003ff880400d7680540a5f4000155f900004aec82a808f2800024bf20220b5ea01901fed00b87cfc801c06bb40ae023ba01b08bed00b87dee800040fb2012023ca05f006ed0000187e40241d7b405e052da0270247d02680d768088047d403e029da00e014d5000020fa40001f3f204a029ba023014d500d02876802401fa400022ff90000fd7c809007f680480873402e02d7a00b07af900480d7680002aff20001f1f900601aed00b803f8808801fe4016023e2000079fc80007a76400015ff201c04d7a017021dd008814be808c09af402801bea00011cfc80a04a6e802401ba400020fd900b01af900f008fa808801be4028117da02501bed00904576807c0479405a052fa000112fc8000277e407c1d7b40280358a000062fc80a00966800043bf2028017ea020011f500f003fc807c01fa402a023ea00006afc8000267e407c06bb400021ff9017014dd00800976803006bb4014013da00a00df900d01356808001fe4000235f1068007f900c00a6a80000ebf202a00ff2, 0xc4fc8040097680500a5f4000125e902b0297d04880a7a815c0475400001df9012007ed01301c56807006bb4000047f90000d1fc80f00a7a8078403b403e029ca0000ddfc8118837a80002dff204a029aa000083fc85c80ff480241bfb4000201f90000eef881000a7a806c047d4024013da00005fec80900376801817be402a029ea00f009ed007806fc830c07bb40120439a000075ec800053fe4000127f20001e7f9011021f5011010ee80440a5d403600ff2025026bd0000477e409c047d4000187f9014094d501400d7680680a7b4000035d900005bfc803810fc80002a3f2024017f201408be5000042fe401c0a5e401e017f2027007f9003833f4804c06bb4016043b201a0297d00707a76805004b1403404dda019011f50000217e4078063b403600df20000bbec80a004e680002fff2028023ea01208fed00000c7e407c04bb400013df9017014d5003010fc80880537403200ff200010cfc804838f6807808774018025da0060297900005e7e408c41fb403e01fda01f021cd014090f6809c01be4000109f9012026ad000090f64040027b402800ff2020021dd01200976805002f6402e1f5da08000ded00b8135e80540877403200df200b071f900a8707c800024b72122029ba000053fc8000487e404002fe4044037da00a0297d00a0037c8000307f200022df901e014dd009045f680003c7f203e0299a01d009ed000084fe406813bb40000bdf9020014dd00d805f4801c047c4000223f901101af500e014be804007fb402a029ba0000fbfc8000677e400015f72022043ba0000d4fc81081f6e8068133b403a017f20000bdbc80a006ea8058053d400e035f201e01bed000063fe40002c3f20be00df202800dbd00c803fa8018047c40b2023ea01b0b1ed00a045e68020053d4000225b901e021ed00000dfe409404bb4040037da014007f500f014b6807809fb401a04d7a01f01ded03c005fc8038027b401c01bf201501bed00a005ea808c027b4050052fa000021fc80300d7c80a40c9f4000052f9014011dd000013fe400019fb200008ff90000e7fc809814be806407bb4028013ea00a011f5013014be805001bd407e043f20000cffc8058135e803802fe4000141f9000019fc811805fc8078053b419603dda00a007f90148183e80501a7e407604d7a01c011f505e00fee8000053f2082043ea0000cbfc8000237e40000aff2036023da016021dd000057fe403807fb4044035da017012ed01180ff6800028ff2014013f201c007f9004010ee809408f7401400df201000ff901301c5e8000113f203e16fda039026bd000086fe4000473b200e043ba06e007f900f80a7a8018173e4016035d200c014f500c004f68078047940001d1f9000081fc80a0135a80003dbf217203ff200007afc814008fa807001be40000bff9097014d5008814fa805805374000023e9009021dd01200a7a80001d7f203c00fd2, 0x1801aed00500a7a8000397f20001f5f901e00bed009003fc809007fb404004d7a01d0297d0000717e4000277f201e00ff2007021d90128126e805022f140000fbf9015026bd0000887e402c1a7e4032037da01a021dd000005fe409446fd40ba00df2076009ed00e00a7a805025bd4036029da025009ed0090037c80000eff203615fda0330297d00a008ea803c01be400c043b200e00dbd00005e6e40002ebf20001c9f9014007d9008008fa80000e3f203c1ffda01401add00001cfe409402fe40381d1ea01e014e50088135e803036bb401c052fa000061fc81400a7a808c0a5f4032027ea014069f100007ffe40500a7d402000ff2000014f485d00ffa8000403b2036023ca01e102ed005010ee80003b7f202800db20000b9f880980a7a80003c772044025da02501fed00a0137a807006f74000205f90ee027f90000307e406c01fa403a023ea00008eec80b804f6806c06bb4028125ea00008cfc8080037c8070087740220a9ea070009ed009005f4800025ff20001d1e90000f9f8800021fe407401fe4034043da0000fbdc80d014b6809c06bb400020bf100a014dd00b00a6a8094091f4164037da01b006e900b805fc80002bbf205002d7a00005cf880f009768000177f2010029aa00002afc80008676407803fb403c0439a01d006f900c80d76805001f540000dff90000d2fc80e00a6e800004bf20160eff20180297d00005a7e40a00877402c04d7a014096dd01000976800042ff2042053ba00000ffc800010ee4038047d402e03fda01401aed00006b7e405404bb400022bf9023011f500006afe4000383e2046045ba0000c0fc8040135e802806fb4026043ba021026dd00a004ea802c1c7a400e04d7a00e007f900a0036a80fc08764018017ba000114fc811803fc800024ff201a013da000095fc811805ec8078053340001c3f9053011f901408ffc807006fb40f6017f200008afc80008ffc40a0053740280d3b20150e1ed00a014ee802409af4000029b9041021d50030135e803801be402003dda000122fc800084be408c01be4000223d901101ae500980a6e8048047b40000e3f905b011f5005804f6803402fe40001f9f9014026dd02580d768000043f200017b59014092dd00380d7482f407fb4000161d905f006e900f80a6a8000367f2018029aa02801bed00a0134a81f402fe400014df901b029ed00f806f68060047d4000037d901e01ded01b8135e8000227f2048029aa01301bed00d814be8000223f200009ff900601ae900d81376807c09af403000ff200001dfc8060135e800031bf20181b3ea0210297d00002a7e40500279403e017da01208ded014013be809c0a5f404a017ba01408bd500c8896e809009af4044029ea053011f50000207e40501a75403000df2000078fc800019fe402806bb4032052fa016012ed05e00fe682e807fb4028017e20080a6dd00f007768000317f204603dda, 0x11dfc81301b5e80740537400018df1063006f900800df680003a7f2000203d901c026bd00f005fc8064063d404a00ff201f00be9000075fe400019bf202618df202500bd900f00a628038087740a6023e2018014f5011810ee808002fe40001e1f902801ead01400a6a800041bf20280d3a20000bdec80a014ea80000535202a017f201e01fed0000417e409401be403c019da013014d5009008f280000dff203e163da0000c8fc80f013568000363f20aa023da01d01bed00a0136a80002b7f205205cfa00008ffc80000ffe403c1d7b4012023da00000cfc81000ff680a009af401a052fa026029bd00007d76405024b5403c049da000026bc809003f480980f2f402a03fda000045fc80b808fa8000367d201c029ba000086fc812058f6804806bb4000083f9023014dd01000fbe804c09af401e035da01a021cd0000127e408c425f402e00ff200b011f9005814be80000bff202400dd2021042dd000045fe40600877401c037da000069fc80b8037c808c06fb403e023da000038ec80a00d668000297f200c0c9f2000063fc80d80a7a800036bf204c071da00a012ed00007ff640000fff20e8013da0ba01fe50000767e404006bb4028043ea016009ed01280f7680500a5d401a023ea027014f5003835fc80001dbf2030029ba000102ec80882b7a805c05bd40000a5f900007efc804004f680241cfb4038025da000025fc80006dfe43c409f7401200fda00d007f900c80a7a800010fb209e035da017007f500b005fc802c047d403a035da0000b5fc800029fc402002fe404c0757a000094fc80005776406c063b401200dda00d006f9005803fc80000b3f200014db901f016ed01400976800046ff20000dfd9012029ed0000097640a40a9f4036043ba0000effc80f00bf6807c023b4026025da0120297d005804fc804809bb40381cff201f007ed009033f6802c01be401e052fa0210295d01380c3e800005ff2000171f9027021dd00a004e2811c087740000e1f900e01aed01100a6a806401fc40000c9f9000040dc81301a5e800046bf2046035da000080fc800070f640a008af40000eff901f009ed00c80c3e806408774000115d900c009ed00f80376806c0537402800fe2009026ad00a00d7a805002f4403c203da022026bd000089fe4050087740000a3f9000071ec8108236e80500a574048013da04901aed000073fc409c05374000125a9091014d5000080fe418401be402e1fafa01f00bf900005b7e405001bc4018017f20b001bed01288d7c80780535401604d72021044dd00f80a6280001eff2020052fa02801ebd000035fe40640537403c01bda0000bdfc81e8135e809002fe400005df9020014d50030307c8064447b403e11fda01b021ed00a80a6a8000037f2024023ea0000f7fc80600ff6807809af4036052da00004fec80002b7e403c047d404e037da01f026ad008810ea8000483f20001bdf9, 0xeefc84480976800032372014017f200706df90100037c806009af401a043ba072009ed00e80976805c06fb4026191ba015006f900b014be819401be4010052fa01c00bf900500ff680000d3f20d800ff2007011f900008dfa401c0a5f400e0cfda00b021dd000043fe4000157b20000a1d900005afc800077fa407808bb4050013da009029ed000068764000027b2000135f901400ddd04b80a7a807007fb4000149f9000022fc809804f680240a5f404a039ba006011f900481376802419fb400c052fa01e00be9000018fe403804bb404a035da0000befc8118097680a002fe4000221f100b029f90000667e400002fe2028017ba0bd01fbd00007876406c05354026017f2014012f500001efe4000247f201604df201b00ded00a007fa805008754000133f90000c2fc80f00ede80500a554000137f902801fed00b008fa809c0535400003df901f029ed000047f6408007bb400003fd90000b1fc80d8135e80a009ef411c025da0000e6fc80f00af68020047d40460457a01301fed00006bfe407c0a5f4000041f9016007f900f81376824c053d4018052fa021026bd00d805f6801c047d412a029ea000048fc80583e7c80001a3f2032029aa0000e3fc8130149e8000057f2000233f9027026bd000032fe402001fe4086043ba01e103ed00882c7a805c06bb4048052fa07900bf90000257e4154047d405e053da000056f4800017f640001b7f2000207f9009011f500b0037c806409af400c023ea018012ed000045f640003f7f205e052fa000060f880800a7a802001be4000131f901e011ed00a0135e802401fe4024043ba007006f904b80a6e803c087740000d9f9000011fc80001f7e414406bb4036029ca0000f4fc80006d76401c19be4000195f9090012ed0048037c80000b7f2000175e909a016ed00e80a7a800041ff2020015f20000c9fc80a003e8807c047d4018023ea01401ad500a0096e804409ad4010149da01400fdd00680d7680940a5f4020219da008007f500f803fc803001fe4048023ea043021ed0038135c805001b4400011bf901a026bd00d85776804008774126029ba024007f904a80a6e807805bb41a0045da022009ed00580d76807c01be40000e9f901b012ed0060037c8038053d403601fda0000f5fc80d810e680a40b1f400c04d72023014f500f0047680001fff200002df9012021ed000050fe407801fb4024052da00b009e90000847e40280535404e025da024006f90000047e40001cff206a04d7a01d021dd011005fc800027ff200e0d3f2010014dd000003fe4094473b402e052fa000080ec800026fe4078027b40000b1f9019012ed0108206e80700535403c00dda00a026bd0000567e4000157f202812daa000050fc80d80a66804414bd404403fda023105f900a00d728000343f2000013f9013012f500a009768094047d4040013da000006fc80d838f683ac07bb402a013da, 0xeff101e006f901200d76804003df403e177da01f006e900003a7642e407fb4038013da]
  | 8 => [0x13d9022fc805fc407bf203fd9020fc80afe4047f202df9008fc803fe4027f200df9014d480ffe4033f204d79024fc812fe404bb202ff900dfc805fe4053d2025f900ffc810ee405372021f901bec80efe403bf2047f901aec80c7e406ff2043f90297c813fe4067f2029f9011f4803fc406bf200df100afc80e7e407bb2051f9029fc8007e004ff204df9]
  | 9 => [0x1f8]
  | _ => []
def KB : Nat → List Nat
  | 4 => [0xe50be46be38ae389e226e1e6e042db9cda24d9c0d8f6d852d7ced7c8d7c3d71fd5a7d565d428d384d219d0b1ccddcc9aca9dc8aac862c6a5c489c450c433c124c0c9bcd6bb2aba31b892b5a9b531b500b418b386adb6ad5dac55ac05ab03a8b1a8aaa820a674a556a555a4c3a427a290a1a9a193a0e6a0cb9e2f9dc99da29b909a4b9a0d990b98b197f497b896b895bf959794df94119355925f908890778f4c8f438f288c458b578ad38ad28a818a7c89da891188c38883874d86f986a1867085c785458503844e83fb8394828b810980e580277f8a7eef7e2c7e007d317b417a287865780a778b7785771a7626737b734b7270722d71056f896f6d6f316eb36ddf6d566d256d0d6c7b6b936b816aeb68d468c2683567b76731664265d765b86506649a62ff625f61d060ca5f2f5eaa5d2a5cd55bce5bbd5b9d5a68570756d65636528a525c51fb506e4f984f464c0a4b4c4aa54a734a2a47f7477244964464441043df43a64236401a3e7a3c4e3be83bc93bac3a50370136c235e9359934ae349933a6332132b8323b319d31223102306130172ddf2b2b29bf29322873266a260423a622a32276205a1f151ee41eb11e2c1dc81d431cc81b831b051ae01960187c1730156a14e6147c13fe13fc12e5121e118510090fb50f840eeb0ed20d570cc60c2c0bba0a730a0b09fc0968083406e1063b060f03e1035e01cf01540144, 0xfeb5fe97fdaafd58fd44fcbefbf3fb28fae6faaefa60f9c2f930f809f7d5f79af74cf714f637f4d0f1f0f083eeb3ee8feddaed9aec43ec25ebb6eba0ea6aea43e8a6e709e6aee590e55e]
  | 5 => [0x1aea1ae31adb1ad61ad51a791a471a1019e919d519cc199e195d192018d518d118cf18c318b118aa189f189b1892189218831875183c17f017c71793177a175217491713170b16fd16d616c1167f1659165516481640161f16051601158b156e154f154b153f150914fe14e114d614a114851411140813a41390137c1353134e132b13201318130712f412dd12ab12a2128512831273126c1267124f124a1240122c120e11d011c211bf118e117810fa10f910e710d210b9109f1085106a10581029100710010fe20f3a0f0e0f050ed90ea20e9d0e9a0e670e5e0e580e290e1d0e160dc90d890d740d570d4f0cf20cce0ca20c9c0c720c690c580c440bf10be10bde0bc50bb60b950b940b6b0b580b500b410b3e0b060ae10ab50a9c0a9a0a6b0a620a5a0a150a0509ec09e609c5099509790970094f093f0911091008f408900880084e084b083607e907e007d707cb07b5075d0750074f072f072406f706da06d506cf06cd06c506be069f068d06810669063f062a0629061605d505cc05c705c405ba059d059c059b0594058a05670555051a051004f704eb04e304d404cb04ad048e048b04840483047c046c0458043d042f040303e603bd03530353034e03470314030702cc02a10299029402860265025b0254023c022a022901fe01e001df01d301c50123011100fe00f900e300c800bc00a40088007d0019000d000b, 0x34db34c034ba34a0349c347c345d344c340d33d233b633a933a0338e337e337a337833733369332c331132f432d932ac3291326f32693266324c323a31c331843170316d313e31223115310030f530eb30e830df30dc30ba30b230a730a0307c30703056302930272fde2fd52fbd2f852f6d2f3f2f2f2f022f002efb2ef62ee32ed92ec32ebf2e9b2e952e8f2e662e3a2e172e062e062df62df62de42dbd2d952d942d492d472d2f2d232cdb2cc72ca12ca12c4d2c202bf62bf32bc42bae2ba12b9f2b9b2b7b2b7a2b702b342b262ad42ac62aad2aac2aa12a9d2a9b2a992a602a5a2a572a222a212a0d29e329d82993298529502927291628ef28e8285e284d2842283e27fc27df27dd27cb27c427b927a627a027992796278c276f26fe26fa26e626db26c526bd266e266a264e263d2630260f25fd25db25d825d625c325b42578256f253524f124de24c724b924b3246b24322422239623932369231022c922ab229e22852281227e226b2257221821a4218021602152214c2134212621132110210c20f820db20c320b220872081207d2073204b202d202c1ff51fe71fcc1fc61fa31f941f891f871f781f391f281f0e1edc1eb11eb11e791e6b1e6a1e481e391e2c1de61d781d6b1d641d621d3f1d2c1d291d211d1d1d0c1cdf1cdc1cc81cb41c951c731c6d1c251c1d1beb1bd71bab1b731b2e1b141b131af71aee1aed, 0x4e114e0a4e054ded4dd34dcd4dba4d934d814d774d724d574d544d484d154cec4cea4ce84cca4cac4c994c944c6b4c384c2c4bfc4bce4bcb4bc84bc54b9f4b924b774b494b004af94ae34ace4aaf4aaa4aa94a8d4a654a4d4a474a2d4a214a0949d849b949884973491748dd48ab48974888487148644852484b482c482a4813480747f647dd47a347a2477a47724749472346fd46f746f046ed46be46b446ae469446854685466c4645462f46254622462045f845b845a5458f45654561455844c544b944b844a844644463443444314423441043fd43f543e743df43bf43ac4384437143584356434b434943084307430542924270426342534237422b421a421341f741b04131412e4122408e40834068404740434036403340173fec3fdf3fb23f9f3f853f713f6d3f6a3f5b3f5a3f593f4e3f073ef13ed43eb63e913e6e3e133d853d703d693d683d573d553d3f3d363d093ceb3cd23ccb3cc23cb23c823c7e3c483c3a3c283bf93bf53be53be53b5e3b163b133b073af33af13ad03aca3ab63a8a3a6d3a6a3a643a5e3a293a1a3a1739b6399d398938db38ce38c138a938993890386e385338523845383b38393831382637f937c437be37b23795376f376e376d3763375c372d37243721370a36e236db369f36593646363b363a362935f735f035eb35e935da35bc35b435963574355a35583551351b3519351934ee, 0x66bd66b666ae6689668366706665664e664c6646661d65d465cf65cc65a0659865976584653f653e65126505650564fb64e364db64bf64bf6488646c645964566421640263ff6322631163106307630162ff62f562ee62c162a6628b6288626762546253624c6242622a62266208620161ee61cd61cb61c861a36185610860db60cd60b460a06049603e6031600960005ff65fd65fcb5f985f955f885f855f625f525f455f095efa5eaa5e955e845e3f5e375dfc5ded5de75de65ddf5dc95d9c5d225d0a5cca5cc75caa5c8a5c755c455c425c055bf25bf05be15be15bcd5bbd5bb55ba95b925b6a5b385b245b1c5b165b155b005ac95ac55a915a855a535a0459e659c7599c59985994596d593b5926591758dc58da58d558d458b15893589258865883584e58335810580d580c57fd57e057ae57ac5780576f5755574f573d572a572a571f571f571a570556a2569c568e565f5656560755f155e755da55d655c0557a555a55515537552e5528550a550154e154d954b954ad549b544f540a53f853e353df53d553bb53b653b4539e538c537d5370531452fc52c252b852b65265523f5233522b522251ec51de51865169513f5125510550d350b650a3509250665063505d50585050504450194ff44fe24fdb4fa24f944f554f414f3a4f2c4f284ef74eef4eef4eeb4edb4ebe4eb54eae4e9a4e964e8e4e874e734e654e5e, 0x7f157f117ee77ebb7e977e957e867e367e1d7e117dfe7dc67da97d807d6e7d4d7d497d2b7d0d7cfc7cfa7cef7cd07cd07c837c797c6a7c487c3b7c177c147c027bda7bc07ba27b767b717b537b377aec7ace7acb7a717a4b7a2e7a0279f379ed79cf79af798b797d794a792a78ff78e178cb78b7789b786c784778357831782f7809780077f577e977e877d477bf77b3778d77867785776e77577753774d773f773376f976db76cc76c5768e7682766c76687658764d76427636760675d575b575b1757c754d752574ea74c874c474a4748f748d74467436743673f673f073de73c373c2738f735a7353734c7313730973077300730072e272ce72cc72b872997295728e726c726a7262724f7242723272227219721071e571da71987191717b717271457127711e710570b470a07093708070797033700d70006ffb6fca6f8d6f886f756f656f5e6f206efc6ee76edc6ed96eaf6ea66e806e636e4f6e1a6e086dfe6dcc6dc96dc76d986d8c6d876d866d836d696d606d4d6d466d376d0f6cf26cd56cd46cd36cca6cc56cb06c8a6c796c656c3c6c226c156c0f6bdc6bc96bbe6ba96ba06b806b6a6b2f6b226b1b6b036afd6af96aec6aa26a806a266a206a1969d9699169876954693e692e692a692968f868f068df68d168926882686268486832680e67fd67f867e267c167976787677767396731672e6726671366d466d1, 0x971a971296ed96c996bf96ba96b99693968c96889685967d96559655963696309610960b95fe95f595f495f295d795d095c095af95ab954c95269514950094a4949d94739461943694289427940693fb93e193d993c693a293799361932b931f93169314930792fd92ee92e992e292d192cd92c092b792aa928f92829281926292329232920e91fd91dd91aa919b9197918e915e9153912f912c910890bd90a09078906c90548fb68fa38f608f528f4c8f0b8ed18ec18ebd8eb68e848e848e588e3b8e288de58de38de28da78d9c8d988d8a8d6f8d5d8d5b8d488d198ce58cd28cc38caf8c838c408c348c2a8c0e8c028bdd8bc68bbf8b708b6e8b6d8b648b478b368b138afd8af18ad28aac8a9b8a8c8a868a558a4c8a4a8a1689d789ce89ad89ad89ab89a28937890e890b88e588d188ca88a88878886a8826880e880a87ed87eb87ea87d887cd87ca87b987a687a587a08796877a874e874686b186718666861e85e785d485c585c185b685b1859685938585854b85408522850b85078505850484ec84db84ce84b08484846a841d840f840683ee83d783d683ca8393838c8364836083328321830d82f282d982d182c68284827f8220820781ea81c9817c81528144813d813280f380f080a88079807880478043803d80027ff17fd57fc57fbe7faf7fab7f9c7f9b7f7c7f747f737f5e7f5b7f4d7f307f207f1c7f187f16, 0xb1fbb1e9b1deb1a3b1a1b192b150b12fb12db11ab0ffb0feb0d3b07ab078b04eb048b020b01fb014b010b006afedafebafcaafc7afb8afa1af81af60af5faf50af27aedaaed3aebcaeaeae9eae4aae32adc9adc8adaead93ad89ad6dad4dad40ad1fad17ace1acdfacdcacd3acc8acbbac6eac38ac31ac1cac1babf0abe5abc1aba6ab84ab77ab63ab5faad8aa9caa97aa81aa3fa9f0a9b6a9b1a9aca999a983a970a966a951a936a91aa911a8e0a8dea8daa8cca8a5a88fa872a85fa85ea85ba823a80ba7d7a7cca7a7a758a754a752a735a726a71ba6e5a6c3a6a8a69ba698a698a67aa656a61fa5b0a599a579a578a545a528a51da51ba50ca4c0a497a467a465a463a449a432a42ca42ca41ba416a406a3e7a3caa3a1a3a1a390a381a315a2f9a2e8a290a259a244a240a22da218a20aa1e6a1a6a180a171a158a12ba115a0c7a0b4a085a072a05aa054a054a046a03ca023a0029ffa9fe79fbf9fb99f6c9f539f509f4c9f309f279f209f179ef79eab9e8b9e8a9e859e629e5f9e309e0a9dff9de59de09ddc9dd29daf9da59da29d9d9d919d7c9d5d9d4d9d2a9cf59cee9ce69cbb9cac9ca09c759c699c449c439c349c2b9c229c149bd49bc19b5f9b569b319b2b9b1f9b149b0c9afa9acf9aa69a989a6d9a6a9a689a609a209a1399ea99e5995d99429941993698f798ce98ab988a984c97f597ec97e597c49733971c, 0xcab6caa2ca54ca4eca39ca35ca0dc9c9c9b3c9abc988c97fc973c966c95ac955c944c936c8fbc8b7c8b5c8aac891c88ec86fc85dc82ec80fc806c804c7f1c7cbc7c3c79ac78fc74ac73fc738c733c722c70ec6cdc6bfc6a5c6a3c672c670c647c647c634c615c5f2c5d1c5c2c5b5c5afc599c576c551c540c53fc53ac53ac539c52ec51bc4e9c4bac4b4c4a1c486c46ac44dc440c43bc405c3fdc3e0c3c8c3b5c3b0c3a3c38fc380c379c373c366c359c32bc2f9c2f7c2dfc2cdc2b9c29bc295c277c260c248c247c1f9c1eac1dac191c158c13dc12ec124c101c0f5c070c059c053c04fc037c020c019c013bfedbfe8bfe0bfcabfc5bfbebfbbbfafbf9bbf6abf63bf5fbef5beddbed2bed0beb6be78be73be71be31bdd1bda3bda0bd9bbd95bd6dbd3abcfdbce8bce0bcbabc84bc80bc7ebc74bc6abc5fbc55bbfdbbdabbc8bbacbb96bb84bb83bb7fbb7ebb78bb62bb52bb4ebb3fbb22bb16baf9bae5bae1baddbad4bac8bababa7cba58ba4eb9b0b9a8b998b951b946b91cb901b8f1b8c1b8b1b88bb85eb855b840b83ab835b818b812b807b7f4b7efb7ddb7b6b78eb75cb726b722b716b714b6d5b6a3b697b687b678b668b620b5fcb5e1b5b7b59bb59ab570b529b509b4feb4e8b4cfb4ccb46cb456b427b420b406b3e4b3e1b3b8b3b5b3acb393b335b2efb2eeb2ebb2bbb2bab2bab2a7b287b27bb262b258b23ab209, 0xe102e101e0f7e0f0e0dfe0bfe0bfe0bde0b7e0b1e0a6e08fe082e073e063e05be021dfeddfe8dfdddfbedf7bdf6bdf64df3bdf28dee1deaddea3de6dde67de2cde15dd89dd86dd7fdd6ddcfedcf7dcecdce5dcd2dccadcc8dca6dca4dca3dc7cdc77dc72dc57dc55dc51dc3adc35dc21dc16dc09dbf8dbb2db7ddb3edb3edb0cdae9dae1dad2dac9dac7da88da67da59da52da2dda2ada1dda0bda06da06d9eed9e6d9c2d99cd983d96cd961d91dd916d90cd8d6d8c9d8c7d8b8d8a5d896d88fd876d871d859d82cd818d802d801d7fdd7f7d7b2d7b0d7abd797d788d786d780d776d772d721d719d6cfd6c8d69fd688d676d668d65fd656d63ad622d60ed600d5efd5e0d5d6d5cdd5b7d5b5d5a4d58bd57ed575d575d573d564d561d559d53fd523d4cad4b1d4a5d46bd45fd45ad455d448d437d3e6d3d1d3a1d39dd360d336d333d2eed2e0d2c0d2b6d2b5d27cd260d25ad256d251d24cd206d1fbd1f6d1d2d1c1d1a5d1a1d193d193d172d15ad144d127d0dcd0d3d0bfd097d080d07fd07cd026d014d009cffccfdecfd0cf98cf78cf6fcf60cf4ccf3ecf13cf00cef0cee3cedccedcced1ceb7ce6ece6bce4cce32ce28ce06cdfacdf2cdefcde4cdddcdc7cdb6cdafcd91cd74cd6dcd59cd4fcd4ccd34cce4ccd6ccc7ccb0cca6cc9bcc66cc4bcc3ccc23cc06cc00cbf8cbe0cbdfcbc7cbc5cbb8cb8acb80cb6acb01cac8, 0xfcbefcb8fcb6fcaefc79fc5bfc0afbf8fbf6fbe0fbd7fbbbfb95fb8cfb78fb6efb59fb53fb44fb31fb27fb16fafafaaafa76fa60fa59f9c4f9b6f970f96cf95cf930f92df91cf8eaf8d0f8b2f895f7e4f7d8f7b1f792f726f725f714f70df6f7f6f1f6ecf6eaf6b3f691f685f661f65af62af60af5f3f5e0f5c8f5c5f591f520f50ff4eef498f497f471f466f460f45cf447f431f418f415f40ef400f3fcf3def3d7f3b8f364f301f2dff2d3f2cbf2b6f28af251f200f1d1f199f18bf18af15ef159f137f12cf124f0f7f0d7f098f087f013efc3ef8def4def39ef34ef29ef17ef08ef05eef7eee3eea5ee99ee72ee2aee17ee00edfaedeaedc1ed90ed80ed5fed4bed31eccaecc6ecc3ecbfecbbec45ec39ebfcebd3eba6eba0eb8eeb70eb6ceb68eb63eb3ceafceaebeadbeacdeab9eaabea9eea80ea6dea5bea4aea27ea1ee9f5e9f3e9eae9dee99fe97fe979e966e965e922e910e905e8fae8ece8dfe8c5e8a9e899e87be86ae835e7e9e7e7e7e5e7b4e777e767e766e74ae730e717e706e705e6f8e67ae65ae62fe628e60ae5e9e585e55be52ae4ebe4dae4b6e492e48ee489e485e47be44ce445e42ee404e3f9e3efe373e343e342e331e320e2cfe2c7e29be291e28fe28fe281e27de263e259e257e247e247e23ae22be207e1f8e1f5e1f4e1ede1dde1a4e1a4e1a2e1a0e170e16fe161e151e143e130e11ee11ce112, 0xffbcffb5ffa1ff9dff89ff85ff7eff72ff4eff4eff3bff36ff1cff18ff10ff05ff01fefcfefbfedafeb9fe9efe97fe8ffe61fe45fe44fe24fe1ffde1fd8cfd33fd18fd15fd10]
  | 6 => [0x104810421040102c102110181017100110000ff90ff00fc80fc20fb80fa00f9c0f730f6b0f540f510f450f1b0f1a0f0a0efb0ef80ed20ed00ecc0eb70ea50e660e4d0e4c0e4c0e3e0e290e250e1d0e160e0b0dfd0de50de40dd60daa0d860d650d650d520d480d450d430d360d340d310d210d1e0d0e0cf20cea0ce60cc80cbb0cad0ca90ca40c990c980c890c650c260c250c210c110ba20b880b860b800b560b450b230b200b060af40af20aec0ab70ab20ab00a9f0a910a8e0a8a0a670a5b0a5a0a500a4c0a3c0a2d0a250a100a050a050a0009f709e709e6098609770972095e09490940093a09230920091d0917090308fb08f508f408f208e508e408a30892088e08840873086608570847082d081b080b07fa07f507cc07bd07840782076b076a0768075f0732072206cd06c106b6069d069c0690066b0654063f0626061e060d060905fb05f905f705f005ba05880584057c057205620559054505250521051f050f0509050404c804c2048f048a048a048a048404760466045604520428042304090403040103d803ca03b903b303ae0398038e0373036d0365035a0326031f031b02fe02fc02ed02ea02d902ce02ae02ab02ab02a302970290022a02180209020701f201ee01e401e001bb01b3019a019601630150011100ef00e200af00a500a3008c0085006a006a00690068005d005b004e001a001100100001, 0x209f208c2087207d207420732069203a202d20121ffc1fd61fbf1fb51fb31fb21fad1fac1fa91fa41f931f8f1f851f821f7f1f6d1f431f3c1f281f1e1f041f041f001efd1ed91ea61e971e8f1e7e1e751e2c1e1b1e121e0c1df91df21dec1dd61dcf1db01dad1da81da31d951d901d871d781d671d581d501d491d3f1d301d2f1d281d151cfc1cdf1cdc1cd11cc51cc41cb71caf1c9d1c7c1c3f1c231c1d1c091bff1bf01bdc1bac1b9f1b9e1b941b7b1b731b5c1b581b4f1b431b421b3c1b321b2d1b2c1b231b141b0d1b051afe1aee1a871a791a611a5d1a491a461a2f1a2c19fe19f819de19d619d419c619c019b019a8199a196f195e194b19371935191b19191915190e1908190318f218e718db18d618b118a0189d18991896188e18751872187218681865185f18411827181617fe17ed17e417d217c117b417a217a0179117851784176917351721170a170816fa16ad1699169716891684167016591655164716451619160d160b160b160315e715e215d515cc159115841573155f154f154a1549153b15361533151e14fb14d014c014a514a21477146b14651447143014231418140313d913ca13c813c513ba13a9139e137b1360135a134a1341132e12f412841280126b125c124b123b12291223120711ee11e311d911d011bc11b711ae118e1179116b115811541133112f110a110710ac108e108210561052, 0x30563051303730272ffc2fef2fd72fbf2fab2fa92fa12f9a2f8a2f562f532f4f2f442f002ecf2ece2eb82eb72eb42ea82ea82ea72ea22e992e852e7c2e662e562e4b2e472e422e3a2e252e202e102e0a2e052dfe2df62df02ded2de42d4d2d4d2d3a2d0d2d0b2cf92cdc2cc92cbf2cb92cb72ca92ca12ca12c972c8b2c5c2c582c462c312c292c1e2c062bfd2bfa2bec2be52bdf2bdb2bd62bd32bc42bc12bbf2bbe2b9b2b6c2b602b602b532b3c2b232b1e2b0d2ae42ae12ad72ac12aa52aa22aa02a992a962a8d2a892a882a802a462a292a0429fc29f029d529d229cd29bd29b029a929a429a329822980297b2977296b296229572957291f28f128ed28e828c5289e289b2872285a2852284928462838282527fa27f127df27dd27c427c127be27b027ae27a1279d2791278e27862785276f276827452745273827312729270e270926fa26f526da26d026a7269a269a2681267a2675264e2649263d26342626262526232617260a260725d225ce25a1259b259425782562254c25442530250b250324ea24ca24c724bd24af24a9248e248624652457244924302429242624252421240923ec23d523a2239b237523632363234123362330232322f722f322ef22e722d022c422af22a2229922852256224f224c22372231220a220521fb21e421ae219a216c216721472143211c20e820db20d920cd20c020b320ab20a8, 0x429a425642534241423b4236420041f641ea41c241b841984192417a416e416c413340f440e740e640dc40d940d740d440c74082405740474046403b4039400b3fcf3fce3fca3fbf3fb93fb43fa33f5f3f5b3f3d3f2e3f1b3efc3ee33e9a3e953e923e723e473e3e3e1d3e153dd43db93d9e3d7e3d703d6d3d5e3d4a3d493d393d383d333d113d093d013cfb3cf83cd43cd23cc63cbe3cbc3cba3caa3caa3c873c853c7b3c4c3c4a3c2c3c2b3c233c1a3c153bf93bf73be73bdd3bc43bc23bb13bae3b9a3b983b903b6f3b663b3f3b363b143b133b013af13ada3ad53abc3a793a753a753a733a683a213a1b3a0d39f139dc39cd39c839c539bb39b839b639a6395939503947393639363909390038c238b5389838923871386138443829380737f837e937d937c837be37923784376e375c374b373d371c36fd36fd36fa36cf36cc36ba369f36863680367f36623659365536543654363c362f361c35e735df35cd35c935b435b335793542353135253519350034e834e034ab34a03497348334673461345e3450343a343133f733e733de33db33d733d433d133c833c5337333703348333f3337333133253321330b32ff32dc32d132c732ac3293328f328f32813276326f323b3237323432333231322b31f231f031db31bc31b831b631a63191318d317e3175314b313a312c31293124310b30d630b830b1309f3074305e, 0x54e154d654b8548f547b5478547754715470546b5469546354565430542a5427540c53ce53b153af53ae53a353a25399534f534a533952fc52ed52db52d252c952c952bb52b352ab526952655258523b5235521951dc51cc51a85198518c517051685159512d511d511d511d510b50fa50e750e750df50d450d1509e5099508f50875067505f50465033503150235015501450104fec4fc14fb04f9f4f714f694f554f374f024f014ee54edf4ed94ecb4eb84ea54e994e8f4e8e4e884e824e674e644e534e494e114e0d4e0d4e0b4e064dfd4dfd4de34ddc4dd94dd44dc84dab4dab4da74d9a4d954d654d5c4d4b4d484d474d2e4d184d134d0f4cca4ca64c894c7d4c514bd34bd04bd04bc94bc04b854b634b494b1f4b0a4b024b004aec4ae94aca4ac94aba4aaa4a8b4a824a654a644a424a414a364a0649ef49b349b349ae49a7499d499d498049794974496849394911490048df48bc48a848a448904882486f4854484b480f47dc47cb47c447c247af47ad47814741472a46f546f046e946e646df46c346be46ad4698467546674658464d4641462f462f4617460e4606460545e845dd45da45bd45ae459a4590458845394536452d4528451e44d544d144ae44ac44a744a5449b44784471445a443b44344423442143f243db43da43c243b943ac435a4348430642fc42f542e642e342d842d442cf42c642a542a442a2, 0x669f669866846678665a665866556619660465e465bc65ba6560654b65446544653e653665346532652c651264fa64f664f464e864d764d064ac64a66472645664556453644764366423641f6419640f640263fb63de63a963a1639f63866372636d635d632a631a631062fb62f462a26289627c62626254624c622a6210620161fa61f861d261cd61c461b2619961896188617c615e615d610360f960e860dd60d860c960c460b96069603f603a6036602e60275fec5fde5fae5fa15f805f715f715f4e5f435f265f1f5f005ee85ee25edd5eda5ec25ebf5e905e845e725e6b5e645e545e455e415e395e145df15dd55dd45dcc5db55da95d945d6c5d645d585d3a5d205d115d0e5d0d5d0b5cfd5cfc5cfc5cf25cef5ce95cdd5cd55cb15c965c775c6e5c6c5c655c625c495c485c385c295c075c055bdf5bd55bbc5bb55b9f5b775b405b245b105afc5ae15ad85ac85ac45a915a855a285a1a5a115a0659b059a759975985598059565935590358fe58da58d058c858c758c558b458aa58955891587c586f585e585c585c584358425811580f580e580c57fa57e657d857c257a757a557a257a2579e5797578a57755772576b576a57365726571b571556f556f156e956df56c656ba56b456a1569b565e565d565a56535642563d5606560255fe55ed55e455da55d655d255cc55b25590555655515549552f552555245517, 0x75f175f175ec75ec75e275d375cf75b1759f75907589757a7578756875637538752a7527751d74f174ea74da74d5749f7498749774637454744e744d744d743a7433742f7427742673f473f073e873cf73c073a17373735e7350734e734c7330732c72e372df72ce72ab72aa72a4728f728e728b7286728172697257725472507243724072387229721b721a721071ff71f871f771ea71e571b7719c7185717871737157714b714771377127711a710a710870f870f370dd70da70c570be70b870ac708e7080707a707a7072706c7062704d703a70277009700970016ffb6ff76feb6fe96fd26fb56fa26f986f886f886f846f806f696f5b6f516f4c6f486f3a6f1d6f106f0e6f096ee06ed86ed36eae6eac6eab6e986e936e916e766e5f6e526e4f6e436e426e0c6e0b6df76df46df26ded6dcc6dbf6dba6dba6da66da56d856d836d4d6d4b6d466d436d406d376d0f6d0a6d096d086ce66ce36ce26ce16cca6cbd6caa6ca56c5b6c436c3e6c2c6c276bcc6bc56bba6bad6b9b6b996b8e6b8e6b8c6b876b716b6d6b606b596b396b1b6b196b096b076af06ade6aa56aa16a8d6a806a6f6a656a626a616a136a0c69f369986997698769636945692f69276919690768fa68f068ea68e268a5687568556848683b68256818680f680d6807680067f06776676a675c675b673d67356729671b670166e566d966ce66c866ba66a6, 0x853985298520850b850484fb84ef84e184c984b484b384ab84a9847b84608456843e843b843a8439843984368434842d840e840a83d383d283ad83a7839f83848380835483548340830e830882f282e582d082c782b882b882ae82a08281827782708270824b82408226821e821d820d820b820381f881f781ee81ad81a5818f818c8189817b8172815d8157810f810280d180d080c580b3808d808b8087806b80658062805f805b8048803d8035800c7fe77fe47fdd7fc67fb47fae7f687f647f4d7f387f337f187f167f127f077eff7ee97eda7ec27eaf7ea37e977e8b7e867e717e597e507e427e367e1d7e1c7e0d7e007de87dcb7dc57db47d947d8d7d7d7d6f7d6a7d5c7d4a7d307d2a7d117d0e7d097d097d077cf57cf27ce87ca87c7c7c7b7c717c6d7c6a7c6a7c407c357c307c2a7c017bfc7bf07be47bdd7bd37bb37b7b7b4c7b2b7b197af57aec7ae77ae77ae67ae47ac77ab87a9d7a8c7a767a737a717a6f7a2d7a1c7a127a0a79e879e379dc79cf79c779ae79ad799a799979907988797b7973797079687965794a794a78e178d678ce78b978b678ab78a178967872786f786c786878517843783e7834782d782b781d780c77f877eb77de77af77aa77a777a677a1779277837775776e776a775b77477743773e76e576d976c976ae76ab76a776a3769676827682767776687664765576527639762d76127606, 0x975297359734972e97289722970696fb96e696e296c496b296a6968c968096689652964296389611960395f395c495b795af95a29594958e9588957b956795289526951994ef94da94d694d494c7947d947094629453944f944e943294209416940693ea93e393e193c693a293939382938093789368932d92fd92e492e392da92d392cc92bd92bc92b792859284928292719264925d9241923b923692329219920391f291dc91af919b9197919091549136912e912b912a912990e090c190c190a4909e908b90869082907a90799061902b90008ff28fdd8fbf8faa8f998f648f5e8f508f4a8f388f278ef48ed48ec68ec48ea28e918e878e818e7a8e408e2d8df88ded8dea8ddb8dc88dbe8db48db48db38da08d9d8d998d748d5d8d3f8d2d8d088cf68ce28cdd8cca8cb38ca98c9a8c5a8c418c3c8c3a8c348c2d8c2a8c218bf88bea8bcc8bb38bb18b5e8b598b538b2b8b118b0c8ad18ac78ab68aab8a9b8a908a7b8a4e8a318a298a228a228a1e8a148a0089e789d089a28994898d898289808964894e894c89328929892488ff88f388d988b288b188a788a38874885288348829882587f887f887ef87d487d387c787bf87b987b787aa879a87978784876f875d873d8727872186eb86e886e286b786b286ab8699869786898670866c8656864c8645862f862d8623861b85f885e385d685ca85b2856f854d85478543, 0xa5dea5d5a5d2a5c8a5b3a584a57aa56ca55ca54da54ba532a52ea528a4ffa4e0a4c6a4c0a4aba497a491a486a473a44ea44ca444a435a432a413a40da406a3faa3f8a3c0a3bca3baa3aea390a38ca381a381a359a355a31ea312a30fa307a2ffa2f4a2f3a2d4a291a28fa286a27ca274a273a262a22ca228a224a222a220a20ca20aa202a1f9a1efa1c8a1aea190a17aa163a15aa137a12ca125a110a10aa0f9a0eca0e7a0c7a0c6a0aba090a084a083a07da079a056a050a047a02ea01e9fff9fed9fe19fad9fa89fa69f899f7f9f639f589f539f429f369f329f2a9f289f279f249f239f1b9f179f179ef69ee59ede9edc9ec49ec39ebc9eb39eab9e9c9e9a9e8b9e859e809e769e699e649e3b9df79de99ddc9da19d9d9d9a9d739d6e9d6c9d2a9d279d1a9d189d089cee9ce79cdf9ccc9cc59cc39cb49cb39ca89c979c949c869c7e9c7a9c789c699c669c5d9c3e9c369c309c1c9c179c159c0c9bfd9bfc9be69baf9b899b6f9b6e9b6c9b2c9b1c9afe9afa9ae69ad59ac09ab09aad9aa99a969a7d9a7b9a759a749a6a9a579a549a2e9a259a249a209a1b9a149a0099e799e599e299dd99d999b699ad9985997a99799973996d9967994a9941993f9923991b991999179911990698f398f398dd98d998c698c298bd98b6988e987e982d982b9815980a980697f497f497f297de97a997a597a3979a97909774975f9755, 0xb83fb83ab834b826b813b7c8b7b8b7a8b79fb79db786b784b74fb74eb74db71ab704b6d5b6d4b6cbb6c0b6b3b6abb699b68fb68fb678b660b65fb64eb636b626b622b5dfb5dbb5d2b5cfb5a5b59bb588b586b572b569b503b4f9b4f1b4dab4d6b4cfb4c5b4bbb4a4b496b491b457b457b438b427b425b424b423b41cb40cb3fcb3fab3d1b3a5b39db398b384b377b376b366b356b328b325b316b2ffb2ddb2d7b2abb28fb270b24bb233b20eb202b200b1edb1d9b1c5b1bab1a3b19bb16eb135b132b131b12eb121b115b10ab0e7b0d4b0d2b0cab0b4b0a3b092b08cb054b050b046b01bb00fb002aff9aff3afddafb7afb6afb1af99af88af81af6eaf6caf63af5faf58af50af45af39af35af29af0daedaaebcaeb8aea0ae96ae95ae6fae3eadd5add4adc1adc0adb0ad89ad84ad6bad69ad43ad3aad39ad25ad24ad1bacf8acf4acf3acebace5acdcaccfacc8ac98ac94ac61ac35ac29ac23abe1abc3abb6ab89ab80ab6cab64ab42ab40ab3eab3dab2cab06aaebaae4aaabaaaaaaa3aa9caa5aaa55aa52aa30aa30aa26aa1ea9f7a9f0a9dda9dca9cda9bfa9a3a97ba977a936a923a921a91fa91fa90da8faa8faa8eaa8e9a8d4a8b2a8a2a88aa872a86ca85ea85ea85ba815a7d6a7c1a7b7a7aaa7a8a7a6a772a76fa75ba729a721a711a707a6d1a6c9a6c7a6b0a6a8a689a667a666a65da64fa645a62fa61ea614a5fe, 0xc650c64fc647c61fc606c606c601c5f5c5d9c5d1c5c6c5c2c5c0c5b5c5b0c5afc5aec592c58bc584c580c57ac564c549c534c52ac4d7c4d0c4d0c4bac4b6c4b4c4b1c47cc469c45ec444c43bc434c433c431c431c42cc411c409c405c3e9c3e0c3ccc3bfc3bcc3bbc3b4c3b4c3acc3aac3a2c397c387c380c380c37dc373c36dc368c362c361c357c34ac344c342c341c32bc307c300c2cfc2b0c277c270c24dc24cc24bc249c249c248c243c223c217c203c1f0c1d0c1c7c1c1c1b4c1b0c1a1c19ac186c17bc172c16bc162c15dc158c158c135c12dc12bc0f8c0efc0ebc0c1c0b8c0b6c0b6c0abc09ec08fc076c060c059c056c050c04bc03bc032c00ac005bfeabfeabfcabfc6bfb9bfaebf9bbf67bf63bf52bf39bf31bf30bf29bf16bf06bf02bedfbeddbecfbec1beb2beadbea7be94be74be53be49be49be49be3dbe37be31be2ebe1dbe0cbe0cbdf1bde4bddebdd1bdcabdbebda8bd8dbd78bd0fbd02bce8bcdbbcd7bcd3bccdbcc9bcc4bca2bca2bc67bc32bc19bbf0bbefbbe9bbe1bbcbbbcabbc5bbb9bba9bb99bb85bb78bb57bb4abb3fbb36bb26bb23bb1dbb01bafdbaf9baf9baf9baf6baf0bac8bac0baaebaa0ba89ba81ba7bba6eba62ba62ba32ba31ba18ba17ba06ba02b9e0b9deb9dbb9ccb9cab9c7b9c0b9b7b9b1b991b947b927b91bb915b901b8f9b8f6b8e3b8c1b8a4b88db87eb864b859b852b846, 0xd6e7d6d6d6d4d6d4d6cfd6bbd6b8d6b5d69ed693d680d67fd679d676d66ed650d63fd63ed63ad632d628d60dd5dfd5d6d5d0d5bdd5b5d59ad599d577d574d573d563d546d539d533d4d5d4cfd4bfd4bed4b7d496d48ed453d44ed432d426d424d421d3f0d3dbd3cbd3a8d36ad368d34cd34ad333d322d310d2f3d2e5d2c1d2a6d298d28dd28cd285d27cd249d243d23ed235d220d20dd1e8d1d1d1a4d194d185d16cd16bd157d144d12cd11dd107d0fcd0f0d0e7d0e5d0c5d0b7d0a8d094d086d083d07bd067d066d065d056d005d001cff8cfcdcfa2cf99cf96cf95cf7bcf75cf74cf4acf42cf1ccf19cf14cf0fcecacec9ceafce9fce8ece6bce61ce55ce53ce4cce3dce2cce04cdf8cde7cde4cdd1cdc7cdaacd99cd72cd6dcd6ccd68cd63cd5acd07ccffccfdccf4ccc7ccbdccbccc8ccc8bcc4ccc47cc37cc31cc1acbfdcbf2cbd2cbd1cbc8cbc2cbc2cbbccbb0cb9fcb94cb68cb5bcb52cb50cb48cb2bcb19cb0fcafacaf3cae6cacfcacfcabccab1caafcaa6ca8cca86ca6bca2cca29ca17ca01c9f6c9eec9c5c9b8c9b8c9a7c99bc996c98ec982c982c944c927c923c91cc90ec90ec903c8f3c8d6c8d1c8aac8a5c89ec89cc88ac872c86cc85dc852c845c81dc81dc81cc813c812c7d5c7d5c7cbc796c793c78bc785c781c77dc750c74cc71cc710c6f5c6cac6bfc6bac6a7c69cc699c697c694c686c67ac672c65e, 0xe7bfe7bae7b4e7a7e79ee78fe770e76fe768e75ce735e727e704e6f4e6cfe6a7e69fe69be66fe648e643e606e5d9e5d5e5cae5b2e5aee5ade5a9e596e58ae571e54ee54ae52ce4f6e4efe4e2e4c1e4bee4b2e487e47ae458e453e451e449e446e444e43de43be432e423e407e402e3ece3e9e3ace3a9e386e380e367e35de33be32ee323e316e2ffe2f7e2f1e2eee2eae2e8e2e2e2d7e2d0e2cfe2cde2cce29be290e28ae287e277e275e26fe25fe247e23ce225e224e221e207e201e1f8e1e7e1dbe186e173e16fe166e159e14ee14ce140e11ce0c7e0bfe0a0e091e08de085e077e071e06be04ae048e00adff8dfe2dfdbdfcddfb9dfb2dfaedf84df77df6cdf5ddf59df3fdf3bdf39df2ddf26df21df1bdf04defddeb9deb4dea3de9bde99de86de7fde79de5bde21de05ddfcddf9dde8dddeddd2ddacdda7dd96dd95dd8edd7fdd51dd3edd3cdd20dd17dd04dcffdce3dcc3dcc2dcc1dcafdc6edc57dc55dc54dc43dc38dc21dc1bdc1adbf8dbefdbefdbe5dbbbdba7db9edb7ddb7cdb6edb3edb24daf4daf2dae5dadedac9dabadaadda9ada77da6dda47da18d9f5d9f2d9e0d9d9d9ccd9bad9bad9b6d99cd99ad985d97ed976d966d965d952d935d91ed916d911d8e9d8cbd8bbd8b8d8b6d884d880d82dd81bd808d800d7f7d7dcd7ced7bad7b7d7a3d7a1d794d791d776d76bd767d754d74bd72ed727d710d70ad6f1, 0xf9a6f99cf983f97af978f970f956f947f928f910f8f6f8def8d3f8b6f894f892f883f880f86cf869f868f868f843f7eff7eef7d1f793f780f768f767f75af71bf706f6f8f6f4f6ebf6e9f6def692f690f667f65ff659f653f650f647f639f627f618f602f5f3f5ebf5e7f5d6f598f594f58ef570f560f557f551f526f508f4e4f4c8f4c5f497f481f471f469f455f44df444f410f408f404f3fcf3e8f3e6f3d7f3ccf3acf37bf379f376f36ff328f317f30ef2f2f2dff2d5f2a9f296f296f254f242f22bf22af224f223f211f20bf1f3f1e3f195f192f18ff18ef189f174f174f170f123f11bf111f0e6f0dcf0dbf0d6f0c7f0b3f05af054f033f026f00af008f000efb9efacefa9efa1ef6bef6aef61ef54ef3def2cef1def17ef14ef08ef08eeeceec4ee8fee8dee8bee70ee6eee53ee4fee4eee45ee04edfbedf2edeeedecede2edd7eda4eda0ed8bed87ed77ed70ed67ed64ed4bed31ed2fed26ed02ecfcece4ecdcecd5ecd0ecc9ecc6ecbfecb7ecacec67ec4eec4bec45ec3aec38ec34ec2fec2aec19ec05ebf0ebe8ebdaebb5eba3eb5feb51eb34eb2ceb0deb07eb05eaf5eadfeadceac6eabdea9eea7bea71ea68ea40ea14ea10ea0be9f3e9e7e9bee9bce9b6e9aae993e986e980e97be965e951e922e8fae8f3e8ece8dbe8bde89de898e88ee88be888e86fe86fe85ce857e825e825e81be7f2e7dbe7cde7cce7c4, 0xfffdffddffccffbcffa8ffa1ff99ff93ff84ff83ff82ff7dff76ff6aff58ff49ff48ff44ff41ff2eff18ff10ff03fefdfeeefee7feb1feabfea1fe97fe97fe8bfe80fe3efe36fe32fe29fe07fe00fdb5fdb4fdb0fd9ffd76fd68fd54fd4efd48fd2ffd03fcdbfc7afc67fc38fc14fbfcfbbffb94fb86fb81fb7bfb7bfb6afb69fb68fb53fb3ffb35fb2dfb01faf3faeafae1fadffacbfacafaaefaaafa94fa41fa2efa2efa2bfa2bfa24fa09fa01f9dff9d5f9cc]
  | 7 => [0x2eed2e7f2e372e242df02deb2dbf2dbe2d9a2d4c2d3e2d0d2cf32c8e2c3d2baf2b552b542b052ab82a8a2a882a852a0429a42937291f291a28f728da289e2888288528622855284e284828462820280d27dd27c7279f27442708268d25f125e025ab259a25782553251a250324c724b524a9248e246524282412240d236f2355232722d72251224a21db21d021722165214320e3203a1fd41fa01f3c1f381ef21eb91e971e7e1e5b1e2c1e1c1e061d921d671d221cfa1cb21c751bc51b6a1b651b521b2a1b141aee1ade1a751a6e1a3b1a1519eb19c0199a194d191f190218d0188e1877186b1842181117ed17d617d017a8179117841749171b170616a5168916841604160015d915d5159c158e158b158a158415721555154f154f154c1543153c15321527151414fb14b3149f148014471418140313e613971384134a131512fb12c812bb126b122911d4119611891133112f10f910e310d210ad1077105b1023101210010ff00fdb0f8e0f780eb70eab0ea70e7c0e750e4c0dd60db10d8d0d860d540d0e0cd10cc80cc00c990c7d0c580c3e0c000be80bb00ba20b9a0af40aea0a910a0909e3097d0956091d0917087b08640847076b074206e406d206c206a9066506540626060805f505dc05ba0575057204f5042304150402037302f002b702a302a2025c0256021f021601d201c901500133008c006f006a0065000e, 0x6191616c615660d860c760ae603a601c600e5fec5fcc5f565f125ee45e795e545e345e0a5de15d6c5d585cd55c5e5c375c295c155c105bd55bb55b475b195af05aef5ae65ad25ac85ac45ac25a5e5a5459d659545935592e590258f158ba58915843583b57c9578a571456f456f156d956a15691565355f355d855d255d155cc5583555d55515535550d547d547b546753af53a2538352b052745239523952385235522d522d522b521d51cd51bc51ad518c517751715153512d5118511150fe50e75067504f4fce4eed4eaa4ea54e084de34dcc4dc84d634cd04caf4c894c5f4bd94baf4b534b4a4b164b064aae4aa24a954a864a524a0649be4950482f482247c647c247ad46f646dc46d846b346a145cc45b6459a4588454b453144de44c244ae44a7444c43fb43b243654361435f4343433942e642ad42aa4253423a419841784171410d40e340dc40d7405c403e4022401e401d40143fbe3fb43f573f463f373f333ed13e953e613e1a3e153dd53da93cdd3caf3ca33c703c413c153c103b563b4a3b213ac33a6d3a5b3a5239eb398e38d43895386a38323820381037bd37a9379a3781377e3724371e3681361635d635bb357935553550351234d334c734bd349f349c3446342e33d133c833b5330f33073297328f327b323a3231321931d931b631ab3188315330a0308830683051302e2ffd2fef2f7c2f782f772f4f, 0x947394709469940593c69392933e933c930392c492b692ac928592569232922692179216920991db91b59184917f90cc90b290328f9a8f7e8f3d8eca8ea48e8c8e578e408de58dbe8d5f8d088ce38bea8b5e8aee8ad98a928a8e8a688a408a3b8a3189d789b98962891b88a0889c889388748850882e880c87ef87db8784875d8749874886af86978670863685e385ad85a1859a8544850784f48496847b845d843e840683ab839883608345830a82b6826e8226822181f881f781a7817b8171815d80d08055803580227fdd7fcc7fbc7fb47f0a7e8f7e797e717e167dd67dcb7dae7d6a7d307d097cb37ca77c6d7c5d7c4f7be37bd47b8d7b7f7b797b787b737b4b7b467b327b067aee7ac77abc7a6a7a4a7a2a7a217a1879f679c979ae797379717961793e790f78727834781d780377da77a677a177a0779e771476977678763575ec75e275d8756a7505750074a07494745474517426742673e073ca73a1734e733c7313729072787257724c7243722971e871e171cb71b47185717c7173714c705e704e6ffb6f4a6f486ef86eae6eac6e986e956e0c6d6e6d466d2b6d116cfc6cdc6cd96cbd6bff6b7f6b3e6b096b056ab76aaa6aa66a806a696a2e69f769bd69a269056900687d681767f067e967dc67d26760670066e566b6669f667c667966726534653065196511640b63b3637d636d634962f462ed625e61e76198, 0xc847c822c80ec7d5c7c1c7bcc7a2c781c759c749c736c6f9c6bac666c632c61dc5d1c5c2c594c549c4d9c4cec47ac45fc45ec431c424c405c3e0c3bfc380c355c2aac295c232c21dc1c7c1c1c1b9c1a2c172c158c158c150c12bc12bc120c11cc0a3c068c062c011bfdbbfdabfc7bfbdbf55bf52bf29bf1bbf16bedfbedabeb5beb1bea5be74be6dbe2abe13be0ebdf7bda7bd94bd5dbd28bd02bcd9bc5dbbc3bb15bacaba24ba17b9f5b8b5b7b1b78ab704b6fcb6c4b675b626b5dbb542b4fab4cab410b3e0b3d1b3a2b39db358b34cb328b294b288b1d6b1adb17db135b117b0bab0b7b0b1b08ab054b04ab041b033afa5af9baf84af63af3baedcaeaeae3eae35ad0cacf4ace0acd2acb1ac23abf7aad3aaaaaa9faa2baa13a9dca9a7a977a96ea942a8e5a8a2a811a7d2a7b4a7aaa760a721a6f4a6e8a648a647a600a568a51aa509a4cca4bda4a2a499a47aa434a40da40ba405a3e9a392a381a34da26da256a20ca20aa203a202a1f3a1bba190a16fa125a0a8a088a069a05d9fe59fe19fdc9fdb9fc29fad9f179edc9e859e769da29da09d889d339d189d119ce79cda9c989c7a9c6c9c699c3e9c349c129b7e9b6d9b6c9ae69ae09acf9a789a759a1b9a1499e5999b9994991198f998be98b99893981c97de97d697a5978d9760970896a596809677967496489641960b960395f395ab958e9588957b956794a4949f, 0xfd59fd10fd03fcd5fcbbfc6cfc00fbeffbc6fb8efb73fb4afb46faf2fa5af8e0f897f836f82cf815f7cef793f783f702f6fcf6b0f690f667f643f627f61ef601f590f560f551f4edf4c8f4c0f3f7f3eff3dcf398f34af30ff306f2fcf2c9f2bbf296f21ff1edf176f14ef127f105f0e6f093f06bf054efd5efc7efacefa1ee9cee73ee56ee0eedffede5ed8eed67ed3decececcdecc6ec90ec66ec4cec4bec44ebf4ebf0ebb7ebb5eb3ceb37eae7eac3eaacea92ea3ae9fee9fce9c4e9aee975e96ae960e937e921e8fde8f2e8dce8d4e8cbe8b6e8b1e89de875e85ce850e808e7e1e763e758e71ee6f5e6e1e63fe61fe5efe5e6e5e2e5b0e58ae571e4fde4b4e4a3e4a3e433e415e40ae402e3c1e36ae367e2eee291e26ee252e1d6e1c2e14ce133e072e066e057e010dfb9df6ddf5ddf44df2dddf0dd82dd80dcfadce0dcc3dc97dc5ddc1edba0db71db3edb08da7bda6dda25d9b6d987d93fd8b1d881d869d867d826d799d779d6dbd6d4d676d60bd603d5fdd5c6d4e8d497d486d3eed3ecd3ddd3bed35ed34ad342d2d2d2bcd25cd256d235d22bd20dd1f6d1dcd1b3d1acd108d091d07fd067d056d011d001cfeccfcfcf9acf83cf3ecf35cee1ced8cec2ce9fce3dcdb4cd4bccbccc6dcc45cc41cc3ecbe9cbc2cbb7cb97cb69cb43cb2bcb1acb0fcad3ca41ca3cca29ca13ca04c9fac9e1c9dbc976c975c939c8a8c851, 0xff58ff3bff13fef4fec8feabfe97fe05fd93]
  | 8 => [0xf551f3dcf054ec44ebb5e975e850e010d1accf9ace3dca04c975c380c068bfdbbf16bcd9af3ba721a4059677918487ef7bd47aee7ac773a1704e6cbd69bd601c5f56578a523941713f373e953e1a3a6d38102fef2d0d2c3d284621d01d9217911600158e154f139712fb]
  | 9 => [0x154f]
  | _ => []
def S (s j : Nat) : List Nat :=
  let packed := fld ((SB s).getD (j / 256) 0) (SW s) (j % 256)
  (unpk packed).map wireAt
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld ((SB s).getD (j / 256) 0) (SW s) (j % 256)
  (unpk packed).map decW
theorem SD_eq (s j : Nat) :
    SD s j = (S s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, S, List.map_map]
  exact List.map_congr_left (fun i _ => decW_eq i)
def htAt (s i : Nat) : Nat := hk 0 (S s i)
def keyAt (s i : Nat) : Nat := fld ((KB s).getD (i / 256) 0) 16 (i % 256)
def scanB (s h : Nat) : Nat → Nat → Nat
  | i, 0 => i
  | i, n + 1 => if htAt s i == h then i else scanB s h (i - 1) n
def idxH (s h : Nat) : Nat := scanB s h (bsr (keyAt s) (h >>> 16) 16 0 (NN s)) 6
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH : Nat → Nat → List Nat → Bool := fun _ _ _ => false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD S NN htAt idxH ori 0 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 250 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 250 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_250 : ∀ i, 250 ≤ i → i < 293 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 43 250 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 293 → Z 4 i = true := (range_split z4_0 z4_250)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 250 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 250 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_250 : ∀ i, 250 ≤ i → i < 500 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 250 250 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_500 : ∀ i, 500 ≤ i → i < 750 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 250 500 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_750 : ∀ i, 750 ≤ i → i < 1000 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 250 750 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_1000 : ∀ i, 1000 ≤ i → i < 1250 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 250 1000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_1250 : ∀ i, 1250 ≤ i → i < 1500 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 250 1250 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_1500 : ∀ i, 1500 ≤ i → i < 1750 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 250 1500 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_1750 : ∀ i, 1750 ≤ i → i < 2000 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 250 1750 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_2000 : ∀ i, 2000 ≤ i → i < 2250 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 250 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_2250 : ∀ i, 2250 ≤ i → i < 2500 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 250 2250 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_2500 : ∀ i, 2500 ≤ i → i < 2595 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 95 2500 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 2595 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_250) z5_500) z5_750) z5_1000) z5_1250) z5_1500) z5_1750) z5_2000) z5_2250) z5_2500)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 250 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_250 : ∀ i, 250 ≤ i → i < 500 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 250 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_500 : ∀ i, 500 ≤ i → i < 750 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 500 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_750 : ∀ i, 750 ≤ i → i < 1000 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 750 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1000 : ∀ i, 1000 ≤ i → i < 1250 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 1000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1250 : ∀ i, 1250 ≤ i → i < 1500 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 1250 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1500 : ∀ i, 1500 ≤ i → i < 1750 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 1500 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1750 : ∀ i, 1750 ≤ i → i < 2000 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 1750 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_2000 : ∀ i, 2000 ≤ i → i < 2250 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_2250 : ∀ i, 2250 ≤ i → i < 2500 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 2250 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_2500 : ∀ i, 2500 ≤ i → i < 2750 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 2500 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_2750 : ∀ i, 2750 ≤ i → i < 3000 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 2750 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_3000 : ∀ i, 3000 ≤ i → i < 3250 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 3000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_3250 : ∀ i, 3250 ≤ i → i < 3500 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 3250 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_3500 : ∀ i, 3500 ≤ i → i < 3750 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 250 3500 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_3750 : ∀ i, 3750 ≤ i → i < 3930 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 180 3750 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 3930 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_250) z6_500) z6_750) z6_1000) z6_1250) z6_1500) z6_1750) z6_2000) z6_2250) z6_2500) z6_2750) z6_3000) z6_3250) z6_3500) z6_3750)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 250 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 250 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_250 : ∀ i, 250 ≤ i → i < 500 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 250 250 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_500 : ∀ i, 500 ≤ i → i < 750 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 250 500 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_750 : ∀ i, 750 ≤ i → i < 1000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 250 750 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1000 : ∀ i, 1000 ≤ i → i < 1250 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 250 1000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1250 : ∀ i, 1250 ≤ i → i < 1289 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 39 1250 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1289 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_250) z7_500) z7_750) z7_1000) z7_1250)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 53 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 53 0 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 53 → Z 8 i = true := z8_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := z9_0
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found S NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735275603276799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446735275603276799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735275603276799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446735275603276799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_126504__k10

theorem PEqualNP.Outside.V_meta_126504__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735275603276799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735275603276799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_126504__k10.upper, PEqualNP.Outside.V_meta_126504__k10.lower⟩
