import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126303__k10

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
def goal_63 : Nat := 18446650206340295343
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 0), (4, 5), (4, 7), (4, 13), (4, 37), (4, 52), (6, 0), (6, 2), (6, 3), (6, 5), (6, 7), (6, 22), (6, 23), (8, 0), (8, 1), (8, 2), (8, 9), (8, 26), (10, 0), (10, 2), (10, 11), (12, 0), (14, 7), (14, 22), (16, 0), (16, 1), (16, 9), (16, 18), (16, 48), (16, 50), (16, 52), (16, 56), (17, 9), (17, 18), (17, 19), (17, 37), (20, 5), (20, 48), (20, 52), (20, 56), (21, 23), (21, 52), (24, 0), (24, 18), (24, 22), (24, 56), (25, 13), (25, 27), (25, 41), (28, 26), (28, 30), (28, 52), (29, 13), (29, 15), (29, 31), (29, 61), (32, 0), (32, 2), (32, 37), (33, 5), (33, 9), (33, 11), (33, 37), (33, 41), (34, 2), (34, 3), (34, 54), (35, 3), (35, 7), (35, 37), (35, 39), (35, 43), (35, 49), (35, 51), (36, 37), (36, 48), (36, 52), (38, 22), (40, 41), (40, 56), (44, 41), (46, 47), (46, 62)]
def r1sG : List Nat := [4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 10, 10, 10, 12, 14, 14, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 20, 20, 20, 20, 21, 21, 24, 24, 24, 24, 25, 25, 25, 28, 28, 28, 29, 29, 29, 29, 32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 38, 40, 40, 44, 46, 46]
def r2sG : List Nat := [0, 5, 7, 13, 37, 52, 0, 2, 3, 5, 7, 22, 23, 0, 1, 2, 9, 26, 0, 2, 11, 0, 7, 22, 0, 1, 9, 18, 48, 50, 52, 56, 9, 18, 19, 37, 5, 48, 52, 56, 23, 52, 0, 18, 22, 56, 13, 27, 41, 26, 30, 52, 13, 15, 31, 61, 0, 2, 37, 5, 9, 11, 37, 41, 2, 3, 54, 3, 7, 37, 39, 43, 49, 51, 37, 48, 52, 22, 41, 56, 41, 47, 62]
def mpG : Nat := 0x7ffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def WD : List Nat := [0xaaaaa0a0aaaaa0a0ffffffffffffccccffffcccc000000000000333300003333ff00cc00ff00cc00f0f0c0c0f0f0c0c0aaaa8888aaaa8888ffffffffffffaaaaffffaaaa000000000000555500005555ff00aa00ff00aa00f0f0a0a0f0f0a0a0cccc8888cccc88880000ffffffffffffffffff00ff00ff00fffff0f0f0f0f0f0ffffccccccccccccffffaaaaaaaaaaaafffffffffff0fff0fff0fff000000000fffffff0fffffff0fff00000fff00000000f000f000f000fccc0ccc0ccc0ccc0aaa0aaa0aaa0aaa0ffffffffffccffccffccffcc00000000ffffffccffffffccffcc0000ffcc00000033003300330033f0c0f0c0f0c0f0c0aa88aa88aa88aa88ffffffffffaaffaaffaaffaa00000000ffffffaaffffffaaffaa0000ffaa00000055005500550055f0a0f0a0f0a0f0a0cc88cc88cc88cc88ffffff00ffff000000ff00fffffffffffff0fff0f0f0f0f0ffccffccccccccccffaaffaaaaaaaaaaffffffffff000000ff0000000000000000ffffff00fffffffff0f0f0fff0f0f0ffccccccffccccccffaaaaaaffaaaaaafffffffffcfcfcfcfcfcfcfc00000000fffffcfcfffffcfcfcfc0000fcfc0000fffcfffcfffcfffcfc00fc00fc00fc000303030303030303a8a8a8a8a8a8a8a8fffffffffafafafafafafafa00000000fffffafafffffafafafa0000fafa0000fffafffafffafffafa00fa00fa00fa000505050505050505c8c8c8c8c8c8c8c8fffff0f0ffff0000fff0fff0ff00ff000f0f0f0ffffffffffcfcfcfcccccccccfafafafaaaaaaaaafffffffff0f00000f0f0000000000000fff0ff00fff0ff000f0fffff0f0ffffffcfcccccfcfcccccfafaaaaafafaaaaafffffffff000f000f000f00000000000fffff000fffff000f0000000f00000000fff0fff0fff0ffffcccfcccfcccfcccfaaafaaafaaafaaaffffffffeeeeeeeeeeeeeeee00000000ffffeeeeffffeeeeeeee0000eeee0000ffeeffeeffeeffeeee00ee00ee00ee00fefefefefefefefee0e0e0e0e0e0e0e01111111111111111ffffccccffff0000ffccffccff00ff00fcfcfcfcf0f0f0f033333333ffffffffeeeeeeeeaaaaaaaaffffffffcccc0000cccc000000000000ffccff00ffccff00fcfcf0f0fcfcf0f03333ffff3333ffffeeeeaaaaeeeeaaaaffffffffcc00cc00cc00cc0000000000ffffcc00ffffcc00cc000000cc000000fcf0fcf0fcf0fcf033ff33ff33ff33ffeeaaeeaaeeaaeeaaffffffffc0c0c0c0c0c0c0c000000000ffffc0c0ffffc0c0c0c00000c0c00000ffc0ffc0ffc0ffc0c000c000c000c0003f3f3f3f3f3f3f3feaeaeaeaeaeaeaeaffffaaaaffff0000ffaaffaaff00ff00fafafafaf0f0f0f0eeeeeeeecccccccc55555555ffffffffffffffffaaaa0000aaaa000000000000ffaaff00ffaaff00fafaf0f0fafaf0f0eeeecccceeeecccc5555ffff5555ffffffffffffaa00aa00aa00aa0000000000ffffaa00ffffaa00aa000000aa000000faf0faf0faf0faf0eecceecceecceecc55ff55ff55ff55ffffffffffa0a0a0a0a0a0a0a000000000ffffa0a0ffffa0a0a0a00000a0a00000ffa0ffa0ffa0ffa0a000a000a000a000ecececececececec5f5f5f5f5f5f5f5fffffffff888888888888888800000000ffff8888ffff88888888000088880000ff88ff88ff88ff888800880088008800f8f8f8f8f8f8f8f880808080808080807777777777777777ffffffff555555555555555500000000ffff5555ffff55555555000055550000ff55ff55ff55ff555500550055005500f5f5f5f5f5f5f5f55050505050505050dddddddddddddddd4444444444444444ffffffff333333333333333300000000ffff3333ffff33333333000033330000ff33ff33ff33ff333300330033003300f3f3f3f3f3f3f3f33030303030303030bbbbbbbbbbbbbbbb2222222222222222ffffffff0f0f0f0f0f0f0f0f00000000ffff0f0fffff0f0f0f0f00000f0f0000ff0fff0fff0fff0f0f000f000f000f00cfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0cafafafafafafafaf0a0a0a0a0a0a0a0affffffff00ff00ff00ff00ff00000000ffff00ffffff00ff00ff000000ff0000f0fff0fff0fff0ff00f000f000f000f0ccffccffccffccff00cc00cc00cc00ccaaffaaffaaffaaff00aa00aa00aa00aaffffffff0000ffff0000ffff00000000ff00ffffff00ffff0000ff000000ff00f0f0fffff0f0ffff0000f0f00000f0f0ccccffffccccffff0000cccc0000ccccaaaaffffaaaaffff0000aaaa0000aaaaffff0000ffffffff00000000ffff0000ff00ff00ffffffff00000000ff00ff00f0f0f0f0ffffffff00000000f0f0f0f0ccccccccffffffff00000000ccccccccaaaaaaaaffffffff00000000aaaaaaaa00000000ffffffffffffffffffff0000ffff0000000000000000ffff0000ffffffffffffff00ff00ff00ff0000000000ffffff00ffffff00ff000000ff00000000ff00ff00ff00fffffffffff0f0f0f0f0f0f0f000000000fffff0f0fffff0f0f0f00000f0f00000fff0fff0fff0fff0f000f000f000f0000f0f0f0f0f0f0f0fffffffffcccccccccccccccc00000000ffffccccffffcccccccc0000cccc0000ffccffccffccffcccc00cc00cc00cc00fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c03333333333333333ffffffffaaaaaaaaaaaaaaaa00000000ffffaaaaffffaaaaaaaa0000aaaa0000ffaaffaaffaaffaaaa00aa00aa00aa00fafafafafafafafaa0a0a0a0a0a0a0a0eeeeeeeeeeeeeeee88888888888888885555555555555555ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa, 0xfcfcf0f0f0f0f0f0eeeeaaaaaaaaaaaaffffffffccc0ccc0ccc0ccc000000000ffffccc0ffffccc0ccc00000ccc00000333f333f333f333feeeaeeeaeeeaeeeafffffcf0fffffcf0030f030f030f030f0000000033ff33fffcf0fcf0f0f0f0f0ffffffffcc000000fcf0f0f0fcf0f0f0eeaaaaaaeeaaaaaaffffffc0ffffffc0003f003f003f003f000000003f3f3f3fffc0ffc0ff00ff00ffffffffc0c00000ffc0ff00ffc0ff00eaeaaaaaeaeaaaaaffffffffc000c000eeee0000cccc00001111111133333333fffafffafff0fff0eeeeaaaacccc0000fafafaf0fafafaf0ffaaffa0ffaaffa005050f0f05050f0f005500ff005500fffffafff0fffafff0ffaaff00ff00ff00fafaf0f0f0f0f0f0eeeeccccccccccccffffffffaaa0aaa0aaa0aaa000000000ffffaaa0ffffaaa0aaa00000aaa00000eeeceeeceeeceeec555f555f555f555ffffffaf0fffffaf0050f050f050f050fffffaa00ffff0000faf0faf0f0f0f0f0eecceeccccccccccfaf0f0f0faf0f0f0ffffffa0ffffffa0005f005f005f005fffffa0a0ffff0000ffa0ffa0ff00ff00ececececccccccccffa0ff00ffa0ff00fff8fff8fff8fff88880888088808880ffffffff88880000ff88ff00ff88ff00f8f8f0f0f8f8f0f0ffffffff88008800ffff8800ffff8800f8f0f8f0f8f0f8f0ffffffff80808080ffff8080ffff8080ff80ff80ff80ff805f005f005f005f0050f050f050f050f05500ff005500ff005050f0f05050f0f044444444ccccccccff00ff0055005500f0f0f0f050505050cccc4444cccc4444ffff555555555555ff555555ff555555f5f55555f5f55555fff5fff5fff5fff55550555055505550dddd5555dddd5555ff55ff55ff00ff00f5f5f5f5f0f0f0f0ddddddddccccccccff55ff00ff55ff00f5f5f0f0f5f5f0f0f5f0f5f0f5f0f5f0ff50ff50ff50ff503f3f3f3f000000003f003f003f003f0033ff33ff0000000030f030f030f030f0ffffffff3333ffff3333ffff000000003300ff003300ff003030f0f03030f0f02222aaaa2222aaaa3333333333330000ffff0000333300003333222233332222ffff333333333333ff33ff3333333333f3f3f3f33333333333333030333330303333330033333300fff3fff3fff3fff33330333033303330bbbbbbbb33333333ffffffff33330000ff33ff00ff33ff00f3f3f0f0f3f3f0f0bbbbaaaabbbbaaaaf3f0f3f0f3f0f3f0ff30ff30ff30ff300f00ff000f00ff000a0aaaaa0a0aaaaa0f000f00ff00ff000c0c0c0cccccccccff00ff000f000f00ffff0f0f00000000ff000f00ff000f00cccc0c0ccccc0c0cffff0f0f0f0f0f0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fffffff0fffffff0f0f0f0f000f0f0f00cf00cf00cf00cf00cfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0faf00af00af00af00afaf0f0fafaf0f0faf0faf0faf0faf0fcfcfcfcfccccccccff0fff00ff0fff00afafaaaaafafaaaaffff0f00ffff0f0000f0f0f000f0f0f000aaaaaa00aaaaaa00f000f0f0f0f0f000cc00ccccccccccf0f0f0f000f000f000ff00f000ff00f0ffff00ff00000000f0f000f0f0f000f0cccc00cccccc00ccffff00ff00ff00fffffff0fffffff0fff0fff0ff00ff00fff0ff00fff0ff00ffc0f0c0f0c0f0c0f0ccff00ffccff00ffc0ffc0ffc0ffc0ffa0f0a0f0a0f0a0f0aaff00ffaaff00ffa0ffa0ffa0ffa0ffccffccffccccccccf0fff0f0f0fff0f0aaffaaaaaaffaaaaffff00f0ffff00f0ffffffff000f000f000f000f00000000ffff000fffff000f000f0000000f0000cccfcccfcccfcccf000c000c000c000caaafaaafaaafaaaf000a000a000a000a0000ff00ff00ff000000f0f0f0f0f0f00000cccccccccccc0000aaaaaaaaaaaaff00ff000000ff00f0f0f0f00000f0f0aaaaaaaa0000aaaa0000fff00000fff0f000f0f0f000f0f0aa00aaaaaa00aaaafff0fffffff0fffff000ff00f000ff00a0a0aaaaa0a0aaaaffffffffccccffffcc00ff00cc00ff00c0c0f0f0c0c0f0f08888aaaa8888aaaaaa00ff00aa00ff00a0a0f0f0a0a0f0f0ccccffffccccccccffffffff0000ff00f0f0fff0f0f0fff0ccccffccccccffccffffffff0000f0f0ff00fff0ff00fff0ccccfcfcccccfcfccccceeeecccceeeeccccddddccccddddff00ff0fff00ff0f00000f0000000f00cccccfcfcccccfcff0f0f0fff0f0f0ff000000f0000000f0ccccccffccccccffcccc0000cccccccc00000000fff0fff0cc00cc00ccccccccfff0fff0ffffffffc0c0c0c0cccccccccccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffaa00aa00ff00ff00a0a0a0a0f0f0f0f088888888ccccccccff00ff00ffffff00f0f0f0f0fffff0f0aaaaaaaaffffaaaaf0f0f0f0fff0fff0ff00ff00fff0fff000000000cccc0000ff00ff00ffaaffaaf0f0f0f0fafafafa0000000033330000ccccccccccccffff000000000000ffffff00ff00ff000000f0f0f0f0f0f00000cccccccccccc0000aaaaaaaaaaaa00000000000000ff00ffffff0000ff000000f0f0f0f0f000f000cccccccccc00cc00aaaaaaaaaa00aa00000000000f0f0f0fffff0000f0f00000ff00ff00f000f000ccccccccc0c0c0c0aaaaaaaaa0a0a0a00000000033333333ffff0000cccc0000ff00ff00cc00cc00f0f0f0f0c0c0c0c0aaaaaaaa888888880000000055555555ffff0000aaaa0000ff00ff00aa00aa00f0f0f0f0a0a0a0a0cccccccc88888888ffffffffffffff00ffffff0000000000000000ff000000fff0f0f000f0f0f000cccccc00cccccc00aaaaaa00aaaaaa00fffffffffffff0f0fffff0f00000000000000f0f00000f0fff00f000ff00f000ccccc0c0ccccc0c0, 0xfffffff0fffcfff0fffffff0fffafff0fffefff0fffefff0ffffffffccccccc03333333f3333333f00000000333333ff0000000033333f3fffffffffccccc000ffffffffcccc8800ffffffffcccc8080fffcfff0cccc0000eee0aaa0eee0aaa00003000f0003000faaa8aaa0aaa8aaa0fffffffffffcfff0fff0fff0ccc00000fffcfff0fff0fff000000000333f333fffffffffccc00000eeeaaaaaeeeaaaaaffffaaaaffffaaa055555555555f555f5555555f5555555f0005000f0005000ffffafff0fff0fff0ffffaaa8ffffaaa855575557555755570000555f0000555fcccc8880cccc8880ffffaaa0aaa0aaa0ffa0aaa0ffa0aaa0faf0aaa0faf0aaa0eeecaaa0eeecaaa0ffffaaa0ffff0000eeeceeecccccccccfff8fff0fff8fff0ffffffff88808880ffff8880ffff8880ffff555fffff555f5550fff05550fff05555555555505550fff0fff055505550fff05550fff055505554555455545554fff55555fff55555fff0fff0f5f0f5f0fff0fff0ff50ff505555555055555550fff5fff5fff0fff0fff5fff0fff5fff0ffff5550ffff5550f5f0fff0f5f0fff0ff50fff0ff50fff0333f333f000000003333aaaa3333aaaa3333f0f03333f0f03333ff003333ff003330fff03330fff0aaa2aaa2aaa2aaa2fff3fff3333333333333333033333330fff3fff0fff3fff0f3f0fff0f3f0fff0ff30fff0ff30fff00f00fff00f00fff000f0fff000f0fff0000aaaaa000aaaaa000c000cccccccccffff000f00000000cccc000ccccc000cffff000f000f000fff0f000fff0f000ff0ff000ff0ff000fcccf000fcccf000fffffaaafffffaaafaaaf000faaaf000fcccfcccfccccccccaaafaaafaaaaaaaaaaafaaaaaaafaaaaaaaeaaaeaaaeaaaeaaabaaabaaabaaab0000fff0fff0fff0fff0fff00000fff0aaa0aaaaaaa0aaaafff0fff0f0f0fff0fff0fff0ff00fff0ccc0fff0ccc0fff0fcf0fff0fcf0fff0ffc0fff0ffc0fff0aaa0fff0aaa0fff0faf0fff0faf0fff0ffa0fff0ffa0fff0ffffffff0000fff0ccccfffcccccfffcf0f0fff0fff0fff00f0f000f0f0f000fa0a0aaa0a0a0aaa0ccccff00ccccff00ff00fff0fff0fff000ff000f00ff000faa00aaa0aa00aaa0ccccf0f0ccccf0f0ccccaaaaccccaaaa0000aaa00000aaa0cccc5555cccc55550000555000005550cccc0f0fcccc0f0fcccc00ffcccc00ffcccccccfcccccccfaaaaaaafaaaaaaafccc0ccc0ccccccccaaa0aaa0aaaaaaaaccc0ccc0ffffffffaaa0aaa0fff0fff0faf0faf0fff0fff0ffa0ffa0fff0fff0fff0fff0fffffff0fff0fff0fffafffaaaaaaaaaaaafaaafffffaaaacccc8888fffff0f0ccccc0c0ffffff00cccccc00fff0fff0fff00000fff0fff0ccc0ccc0fff0fff0aaa0aaa0fff0ccc0fff0ccc0fff0aaa0fff0aaa0cccccccccccccc00ccccccccccccc0c0cccccccccccc888800000000000f000fffff0000fff00000ccccccccccc0ccc0aaaaaaaaaaa0aaa0fffffffffffffff0fffffff0000000000000000f0000000fccccccc0ccccccc0aaaaaaa0aaaaaaa0cccccc88cccccc88cccccc00cccc0000000000ff00ff00fffffffff0f0f0f0f0ffffffccccccccccccccc8c8ccccc8c8ccccc0c0cccc000000000f0f0f0f0f0ffffffff0fff0fff0fffffff0ff00ff00fffffcfcccccccccccccc000ccccc0000000333333333333cccc8888cccc00000000555555555555ffffeeeecccccccccccc8800cccc8800cccc8080cccc8080fffff0f0fff0f0f0ffffaaaaffaaaaaaffffff00fff0ff00ffffaaaafafaaaaa0000ffff3333ffffffffff00ffccff00fffff0f0fcfcf0f0ffffaaaaeeeeaaaaffffff00ffaaff00fffff0f0fafaf0f0fffffffffffcfffcfffcfffc00000000fffc0000fffc00000003000300030003aaa8aaa8aaa8aaa8fffffffffffafffafffafffa00000000fffa0000fffa00000005000500050005ccc8ccc8ccc8ccc8fffffff0fffff0f0000f000f0f0f0f0ffffffff0ffff0000000f000ffffffffffffcfffcccccccccfffafffaaaaaaaaa000f0f0f000f0f0ffffffffffff00000fff0000000000000000fffff000ffffffffcccccfffcccccfffaaaaafffaaaaaffcc0000cccc00000033003333333333fffcf0f0fffcf0f0ffeeaaaaffeeaaaaffeeffeecccccccc0055555500555555fffaf0f0fffaf0f0fff0fff0fff0f0f0fff0fff0fcf0fcf0fff0fff0faf0faf0fff0fcf0fff0fcf0fff0faf0fff0faf0fff0f0f0f0f0f0f0ffccccccccccccccffaaaaaaaaaaaaaafffffffcfffffffcfcfc0000cccc00000303030333333333fffcff00fffcff00fefeaaaafefeaaaafffffffafffffffafefefefecccccccc0505555505055555fffaff00fffaff00fff0fff0fff0ff00fff0fff0ffc0ffc0fff0fff0ffa0ffa0fffffff0ffffff00000f000f00ff00fffff0ffc0fff0ffc0fff0ffa0fff0ffa0000f00ff000f00fffff0ff00ff00ff00fcfcccccccccccccfafaaaaaaaaaaaaafcccfcccccccccccfaaaaaaafaaaaaaafffefffefffefffeeee0eee0eee0eee0ffeeff00ffeeff00fefef0f0fefef0f0fef0fef0fef0fef0ffe0ffe0ffe0ffe0333333333333fffffffcfffcfff0fff0ffffffffcccccc00fcfcfcf0fcfcfcf0333333ff333333ffffffffffccccc0c0ffccffc0ffccffc033333f3f33333f3fffffffffcccc88883333777733337777ffccff00cccc0000fcfcf0f0cccc0000111155551111555503030f0f03030f0f003300ff003300fffffcfff0fffcfff0000000003333ffffffffffffffccff00ff00ff00cc000000fffffffffcfcf0f0f0f0f0f0c0c00000ffffffffeeeeaaaaaaaaaaaa88880000ffccff00ff00ff00, 0xaaaaaaaaaaa8aaa0000000003333333fffffffffcccc8880555f555f555055503333fff03333fff0ccccfff0ccccfff0cccc000fcccc000faaa0aaa0aaafaaafffffaaaafff0aaa0fffcaaa8fffcaaa8fff0fff0fcf0f0f0fff0fff0ffc0ff00fffffff0ccccccc0ccccccccccccccc0aaaaaaaaaaaaaaa0aaaaaaaaaaa8aaa8aaaaaaa8aaaaaaa8ccccccc8ccccccc8ccccccc0cccc0000fffffffcccccccccfff0aaa0aaa0aaa0ffffaaaafffaaaaaaaa8aaa8aaa0aaa0fffc0000cccc00000003000333333333fffeaaaafffeaaaafffefffecccccccc0005555500055555000f555f000f555ffffcccccccccccccfffaaaaaaaaaaaaa0000000f000f000faaaaaaa0aaa0aaa0]
def wireAt (i : Nat) : Nat := fld (WD.getD (i / 256) 0) 64 (i % 256)
def stateIds : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => fld ids 12 0 :: stateIds n (ids >>> 12)
def INP : List Nat := [0, 1, 2, 3, 4, 5]
def selIn : List Nat → Nat → List Nat
  | [], _ => []
  | i :: is, m => if m &&& 1 == 1 then i :: selIn is (m >>> 1) else selIn is (m >>> 1)
def unpk (p : Nat) : List Nat := selIn INP ((p >>> 3) &&& 63) ++ stateIds (p &&& 7) (p >>> 9)
def P1D : List Nat := [0x7fffffe387fffe003ffe00fe3e0000c3c00000003ffffff800000007ffffffffffff00000000000000ffffffffff80001fffffff00000000000003ff8003ffffffff01f8007ffffff3c000000000000e01fffffffffe00000001ffffff88ffc0000000003707f03fffffff8e187807fffff803f8f8000000000000000000001fffffffffffffe0000003fffffffc000003e000007fffffffffffff8000000fffc0000ffe000e780001fffffffffffffe0000003f80fc003807fff11ff807fffffffffffff800000000000000dc1fc0007f1f1fffffffffffffe0000003c70c3c000000000000007ffffffffffffffffffffffffffff000000000000000000000000001ffffffc00000003fffffffffffffffe00007ff0007c0000000000000000000f800001ffffffffffc0000000003fff000000000001fffff8001ffff800fffffffffffe03f000e01fffe78000000000000000001cf00003ffffffff807ffc0000007f01f8000000007fc0000fffff000ffffffe000001fc000001c0000030ffffc07f03ffc7f8003ffffff800000006e0fe0623ff0000000000000000c47fe01ffffffffb83f80000000000000000000003f1ff807ffe00007fffe0600000000000000dc0000e7ffe01fc07e001f83fff880000000000003007f00ee007fffffffff91f01fffffffff1c30f00000000007f1f00000000000000000fe3e3fffffffc00000000000078e187800000007c3f8f8ffff0f00ffe0000000001e3800000000001cffe3e3ff0ffc03807ffc00000078018000000000623fff8f1c30f00dc1fc0007f00000000000000001ff01c1c38f3c3ffffffffffffff800000000000000000000ffffffff000000f800001fff80001ffc001cf00003f80fc003807fff11ff80000000006e0fe0003f8f8f1c30f00000000, 0xc47fe01e3861e01b83f81ffffffc38f3c3fffffffffffffff8e000000000000000000000000000000000000001fffffffe0000000000003c70000000000039e00007fe1f800700fffe23ff00f1c00000dc1fc0ffffffe1c7ffffffffffffffffffc00c0000000000000000000000000000000000000ffffffff0000000000001e0060000000001f000003fffc0003ff800000000078000000000000623ff00f0030000dc1fc0ffffffe1ff9ffffffffffffffffc0000000000000001fc0000000000000000003f800ffffffff000000000000000000000000001f0fe003fff00003ff80000000000000000000000073ff800fe03f000e01fff000000000000000000001ff01fffffffffffffffffffffff871e787fffffffffc070700000000000000ff80e0ffffffffffffffe000000038f3c3fc000003fe0383fffe787ffffffffc000000e3c0000ffe000ff80e0ffc7fe1ffffffffcf000003803c003807fffffff83871e787fffffffe20070000000000dc1fc0ffffffffffffffe47c07e77003fc00000000000000ee007fffffffff91f01f8000000ffffffff000000fb801ffffffffffffc07e7000003fff000008f8003fe007ffffffffff1ffff91c0000fe03f00020003f3bff1fffffffffe47c07e00003e3c70c3c00000003ffffff80fe07ff8ff0000c3ffff00000000000000187fffffffffffe3fc000000000007f03ffc000003e1fffffffe07fffff0000c0000001fc00001fe000dc7fffe03f81fffbfff8000ffc000000000070000061fffff8ff87ff8ff000003f8f801c00f00000000ffffffe0007fffe003ffe0fffffc000000000000001fffffffffffff800fff80000000003ffff000000e7ffffffc07ffffc03ffe0f00000000fc000007fff1fffff8001ffffee0fff823ff0000000000001fc0, 0x1800e0e007801fe3fc00188fe00000000003007f039e00007fffffff8000007fc0000fffc0000ffe000187ffffffffffffffffffcfffc0000000003707f039ffc7c78e187800000007fffffffe03f000000000000000000000000000001f000003ffffc003ff8003ffffff80fe07ffffffffe23ff00fe03f000dc1fc0007f1f1ff87fe00000001ffffffff8000003800003800000000000000000007000000ffffffffe000000000001fc0000000000003fffffc07fffffc7fffff91ff807f0000007e0fe0703f8f8ffc30f00e00000fffffffe3861e01b83f8188fffe00000000000000311fffc7fffffffee0fe00000000f1c30f00000000fc7fff1fffe1e01ffff818000003c70000037000039ffffc7fe1ff807e0fffe200000f0030000c01fc03b8000e1c79e1fe47c07f88ffc03fffffffc000003f1ff807ffe00007ff00073fff00fe03f000e01fff3b801ffffffffffffffff88fffe3c70c3c00000003ffffff80000000000000000000000000000000000f800001fff80001ffc001cf00003f80fc003807fffffffffffffffffffffff803f8f8f1c30f00000000ffffffe00000001b800018000000000000000000030000007fffffffee0000000000000000000000000e780001fc07e001f83ffe7fffffffffffffc8fffff01fc7c78e187806e00007ffffff00000000c01fc0c400000000000000000018800003ffffffff007f00000000000000000000007e00000fffc0000ffffc0c0000000000000180000077ffffffffffffcff80ff11fc7c78e18780600fe0003f8f8ffffffff000000f87f1f1fff80001ffc001cffe3e3f80fc003807fff11fffc000000006e0fe07fc0707fffffffffffffffffffffe3861e00000000000000000000000000003e000007fff87807ff00073c0000ffc3ff00e01fff, 0x1e3861e00000001fffffffffffffff707f0311ff80000000000000001dc00ff0000000023e03fc000001fff80001b800018800003f80fc003007f0001fc0078e187800000007ffffffffffffff000000007f1f000000000000001ff01c1c00000003fffffc0000007ffe00000000000000000fe03f000000000007f00000000000000001fffffffffffffffffffffe000007ffe00007ff00073c0000fe03f000e01fffc47fe0000000001b83f8000fe3e3c70c3c00000003fffffffffff8007fffffffc000000000000000000ff80001fffffffffffffe0000003ffffc00000000001ffff800007ff800000620000000000000dc1fc00000001e3860000000001ffffffffff00003ffff03f1ff80000000000000007e3ff00ffffffffffffc00000001fff8000000000007003fc000ffffc0000ff9000007f000000700fe0003f800f1c00000000000ffffffffffe1e01ffc001f0fe3e000000000000003e1fc7c7ffffffffff0000000000ffff0f000000000780e0e0001e1fe003fffc000003f80c000380000301fc00000000006e00007c00000ffffffff00000007fffffffffffffffffffff00003f80fc003807ffff1ff80000000006e0fe07c3f8f8f1c30f00000000ffffffffff80000000000000000000000000000003ffffff8001fffffffffff3c0000fffff000e01fffc47fe01fff80001b83f8000fe3e3fffc3c00000003ffffffff01f8007e0ffff3fff0000000000000000e7ffe01fffffffff83ffe0000003f80fc000000003ffff807ffff8007ffffff000000fe000000fc000018001fe03f81ffe07c00000fe003c00c0000000003ffffffffe1ff80700ffff3ff8f800000000000000e7ff1f1ffffffffc03ffe0000003ff0ffc00000003fffc7c7fffff807ffffff000000ffc00000e00000, 0xffffe0e00000001fffffff0ffffffff00003ff8000600000000000000ff0006e3ffff00000000dfffc0e7ffffffc07e001c03ffe0f0000000000000007fff1fffff800000006e0fff800000000000000dc1fc00000001ffffe001ffffff800000000000003707f03fe00007fffffffffffffe20000000000000dc1fc00000001ffffffffffffff8000003ffffffffffffff1000007fffffffffffff8000000fffc0000ffe0000000001fc07e001c03ffe00fe00000000003707f03e000007ffffffffff00073c0000ffffffffe01fff007f1f1fffffffe000001cf00003ffffc003ffffffe000007ffff8007fffff800000000000000000000f800001fffe1e01ffc001cf00003ff0ffc03807ffc0000007fffffff800000623ff0000000000ffffff000000000000001fffffff000003fff000000000039e00007f01f800000000623ff0000000000000000007f1f1e3861e000000000000000000ffffc007ffc0000007ffe000000000073c0000fe000000e00000c47fe0000000001b8000000fe3e3c700000000000000000000fe07ff8ff0000000000fe03f000000000f800001fc000001c0000188ffc0000000003007f0001fc7c780180000000000000000ffffffff23e03f000000000000000000001f000000000000037000039e000000000000600fe0003f8f80000000000000000000001c79e1fffffffe0000003c70c3c00000003e0000078e0000000000073c0000f0030000000000c47fe0000000000000001fffffffffffffffff8003e000000000000000000003fffff00000000001fffe000001fc07e001c0000180000000000000370000000000078e187800000007ffffffffffffffe01fffe7800000000000000000030ffffc000000007f80038000007ffe0000700000620000000000000c01fc0, 0x187ffffe3fe1ffe3fc00030fffffc7f03ffc7f800371ffff800000006e0fe07c00000fffc0fffffe000007f1f1e3fe1ffe0000003000003fffffffc7f80039e00000001f800700fff803f8f800030f000000000780001fc07e001c03ffe08ffc0000000003707f039e00000001f800000fff83c00000003ffff001fff07ffffe000000000000000f00003f80fc000007ffc11ff8000000000000fe003fffff0003ffff001fffe7fffffffffffffc03fffcfffffc000ffffc007ffc1fffffff01ffff800fffe3c00000003f000c01fff07ffffe0007fffe003fff8fffffc000fffff007ffc1e00007801f800000fff83ffffff1c3ffff001fff07fffffe007fffe003fff8fffffc00000003707f039e00007f01fffff00fff803f8f8f1c3ffff0000000780001fffffffe003fffffffffc00003ffc00000001ffff80000000000000003ffffffffffff000000000000000001ffe00000188ffffc00003fff707f0001ff8000000000000000003fffff1c30fff000000007f1f000001e00000001f000003fff00003ff80039e00007f01f800700fffe23ff0000000000dc1fc0007f1f1e3861e00000001f00000000000003ff80039e000000000000700fff803f8f800000000000000ff8000000000001ffffffcf00003f8000003807ffc01fc7c78e000000000007fffffffffff000fffffff800001fc000001ffc00000fe3e3c00c0000000003ffffff800000007ffffffc0000000000000ffe000e78000000000001c03ffe00fe3e000000000000003e0000078e000007ff00073c0000f0030000e01fffffffffe00000001b83f81ffffffc00000003ff8003fe00007f01f8007ffffffe3ff0000000000ffffc0ffffffe00000001c03fffff00003fff00003ffffff9fff80000000007e0fffe23fff800000000dc1fc0, 0xf8000001ff80001ffc001cf00000380fc003807fffe00000071e00007ff00073c00000e00f000e01fffc400e0000000001b83f81f00000038f00003ff80039e000007007800700fffe20070000000000dc1fc0ff80e0e1c79e1ffffffffff01c1ffff3c3fffffffffe0383ff1ff87fffffffffc0707fffff0ffffffffff800001c79e001ffffffff01c1c38f3c3fffffffffe0383fffe00007ff0007fc0707fe03f000e01fffffffe0e00000001b83f81f000003fff3c3ffff80039e00007f1ff87ff00fffffc0000fe3ff000ffffffff80001fff9e001fffffe77ffffc00000000000000e000007ffe00001ff0001ffffff000000000000002780001fc07e000403ffffffffffffffffffffffffffffff800000000000007c00000fffc0000ffe000e780001fc07e001c03ffe00fe3e3c70c3c00000000ee007fffffffff8000000000000ffffffff00000000001f1fffffffe00000077003fffffffffc8f80ffee007fffffffff91f01fffc00ffffffffff23e03f2380001fffffffe40007e7000003fffffffc8f8003fe007fffffffffffffff9dc0000fffff00023e03f3bff1fffffffffe47c07fffffffffffffffc000003e000007ffffffffff00073c0000ffffffffe01fff007f1f1fffffffe000001ff00003ffffc0038fffffee00007ffff8007ff01ffc0000001fc0000ffe000007f1f003801e000000003000003fff00003ff800001ff80000000006e0fe07c0000001fc00001fe000187fffe000000000000003000003fff000007f800001ff80000000000e00000c3ffff01fc0fff1fe000f87fffe03f81ffe3fc00030ffffffff03ffc7f8003e1fffffffffffffff0000c0000001fc0fff1fe000d80000003f80001bfc00030ffffc07f03ffc7f800361ffff80fe07ffeff0000c00000f1fc00001fe000, 0xe780001fc07e001c03ffe00fe3e3c70c3c00000003ffffff800000006e0fe0620000000000000000000c400001ffffffffb83f80000000000000000000000efffffffffffff91f01fe23f8f8f1c30f00dc1fc0e780001fffffffff83ffe30ffffc07f03ffc0f80000000007fffffff91fffff3c0000fe03f000e01fffffffffe00000000000001cf00003f80fc003807ffc01fc7c78e187800000007e00000ffffffffffffc003ffffe0007fffe00007e0000003fffffffcff80fff000007ffe00007ff0007ffffff00000000000000f800001fff80001ffc00000fe3e3c70c3c00000003ffffff800000006000000000000000000000000003b8000ffffffffe47c07ffffe3e3ffffc003fffffc01fc7c0000000000000073c0000ffc3ff00e01ffff800001fffe1e01ffc00030ffffc00f003fc7f80001fffff8000787f800fffffc0000ffffff00fffffff800001fff80001ffc001cf00003f80fc003807fff11ff80000000006e0fe07fffffff1c300000000000000000000000000000000000003fffffffc00000000000078e18000000000623ff00f1c30000dc1fc0ffffffe1c79ffffffffffcf00003ffffffff807ffc61ffff801e07ff8ff0000000000ffffffff000000e780001fc07e001c03fff88ffc0000000003707f039e00007fe1f800700ffffc00000ffffffffffe00007ffffe0001fffe003ffe0000003fffffffc000003e000007ffe00007ff000623ff0000000000dc1fc0f800001fffe0001ffc001fffe003ffffc003fffffc000000000000000000007ffffff00000000000000f800001fff80001ffc001cf00003f80fc003807fffffffff800000000000000000000ffffffff000000e780001fc07e001c03fffffffffc000000000000000000007fffffff8000007c00000fffc0000ffe000, 0x7f1f1fffe1e00000001f8fffe000000003707f03fe03838000787ffffffff3c0000ffffff00e01fffff80001ffffe001c03fffff00003f80fc003f07ffffe00007fe1f800700ffff3c0000fffff000fc1fffe780001ffffe001c03fffcf00003f80fc003807fff11ff80000000006e0fe0003f8f8f1c30f00000000ffffe01fffffffffffffe00000000000000000000060007fffffffff91f01ffc00000fffff000ffe000007f1f1ff87fe00000001fffe3e3ffffffffffffff9ffffc000000006e0fe07fc0707003c00fffffffff800001fffffe01ffc001ff00003ffffc003ff8003fe00007ffe00007fffe07fc0000ffff0000ffe000ff80001ffffffffffc00000ffffc000ffffc007ffff000007ffff8007fffe07c00000fffff000ffe00007ffffe00001ffe003ffff000003fff00003ff800311ff80000000006e0fe0003f8f8f1c30f00000000e47fe0000000001b83f8000fe3e3ff0c3c00000003fffffc7fffff807fffffe200000f1c30000dc1fc0f800001fffe1e01ffc001cf00003ff0ffc03807fff9e00007fe1f8007e0ffffe00000ffff0000ffffc03b801ffffffffffffffffffffc03ffffc003ffffffffffff800000006e000073c0000fe03f000fc1fff3fffffffffffffe47ffffffffffc00000003007f03f000007ffe00007fffe01dfffffffffffff3fe03fffffffe00000000000001ff01fffffffffffffffffe000000000000000000073c000000000000000000ff80e0e1c79e1fffffffe30ffffc07f03ffc7f80001fffff8001ffff800fffffc0000fffff000ffffff0000001ffffffffffffffffffffffff00003ff8003e00000000000000000007fffffffe03f000e01fffe78000000000000000001fffffffc70c3c0000000001fc7c000000000000007c00000fffc0000ffe000, 0xc47fe0000000001803f8188ffc0000000000000000000000000007ff8000000000000fffff000000000c47fe0000000001b83f8000fe3e3c70c0000000003ffffffffffffffffffffffc000000000000000000007fffe00000000000001880000000000003707f0000000078e18780000000603f80000000000dc0000c000000000000000000000fffffc000ffffc007ffffe00007f01f800700ffffe3ff0000000000dc1fc0c47f00000000001803f8188000000000000000000061ffff80fe07ff8ff0007fc0000fffff000ffffffff80001fff80001ffc001cfffc0000000003707f03000000000000006000001dc00ffffffffff23e03f007f00000000000000001ff01c1c38f3c3ffffffff11fffc000000006e0fe0000000000000000000000000000000000000000001cf00003ffffc003807ffc01fc7c7fff87800000007c00000fffff000ffe000007f1f1ff87fe00000001fffffffffffffffffffffe000007ffe00007ff00073c0000fe03f000e01fff007f1f1e3861e00000001f000003fffc3c03ff80039e00007fe1ff80700fffffffffffffff000ffffffffffe00000000000000000000003ffffc00000000000007f800007ff800000003f800f1c30000000000ffffffffffffe01fffffffffe3e0000000000000000000007fffff800000000000707000000ff000000c47f00000000001b83f81ff00003ffffffff807ffc01ffff80fe07ff8ff0007fc0000ffffffff000000007ffffffffffffffffffffffc0000000003707f03fffc7c78e187800000000c3ffff00000fff1fe000fffffffffffe000000000000000000000000000003ffffff800007ffffffffe23ff00fffff000dc1fc0007f1f1fffffe000000000000000000000000000000e007fffffffff91f01ff3c0000fffff000e01fff, 0xff8000003f80001ffffffff00000000fc003fffffc01fc7c00000780000000003ff0000000000dc1fc0007fffe0000000000000000ffc000000000000000001ffff800007ff800000003fffffffc0fff000000007fffffc07fffe00000000ffffc00003ffc00000001ffffffffffff800000003fffff1c30fff000000c47fffe00000001b83f8000fffffc70c3c0000000001fc7c78e187ff800000003fff8f1c30f00000000007f1ffe3861ffe000001ff00003ffffc003fffffffe0000000000007fffff803f8f8f1c30000000000ff80001fc07e001ffffffff00003fff00003fffffffe0000000000007fffffffc0000fe03f000ffffffff80001fff80001ffffffff00003c70c0003fffffffe00007fe1f8007fffffffc0000ffff0000ffffffffffffe00000001ffffffffffc0000000003fffffffe00007ffff8007fffff803ffff01fc0fff0000000000001e0060000000001f00000000000003ff8003fe00007ffff8007fffff803ffff0003ffff0000000000001e3800000000001cf0000000000003807ffc01fc7c00000000000000000000000000000000000ff80e0e00000001ffffffff0000000000003fffffc61ffff800000000ff00003fffff00000000001fffc47fffe00000001b83f8000fffffc70c3c00000003100000000000006e0fe00000000f1c30f00000000c400001fffffffffffffe0000003ffffc003ffffff9e00007ffff8007ffffffc00000fffff000ffffffff80001ffffffffffffffff00003fffffc03fffffc01fc7c78e187ff800000003f8f800000000000000e78000000000001803f81f00000000000003700003fe00007ffff8000000007fc000000000000dc1fc0ff80001e38600000000018800003ffffc003707f000000007ffff800000000623ff0000000000dc0000, 0xff80001ffffe001ffffffff00003fffffc03fffffffe00007fffff807ffffffffffff00000000dc1fc03bffffffffffffe47c07e0000003fffffffc8ffffc0000007fffffff9ff01ffffffff00000000c00000ffffffe00000000000001ffffffc00000000000003fe0000000000000000000000000f1c30000000000007fffe00001ffe0000000000003c70c0000000003fffffffffff8007fffffffc000000000000000000ff80001ffffe001fffffe0000003fffffffc8f80ffffffff80000000000000003f8f8f1c30f00000000007f1f1fffffffe000001ff01c1c38f3ffffffffffffffff871e787fffffff803ffff000000ff000000ff80001ffffe001fffffe00fe003fffffffc000003fe03ff871e7ffffffffffffffff00000000ffffff0000000000000000000000000003c70c00000000000000007fff80000000000000000ffc3f0000000000000001e38600000000000000003fffffffc00000311ff80000000006e0fe07fc0000fffff000ffffffffffffe000000000000000000003fffffffc000003ffffffffffffffffffffffc00000e3cf000ffffffff80e0e1c79e001ffffffff0000038f3c003fffffffe00007ffff8007fffffffc07000e3cf000ffffffff80e0fffffe1ffffffffff00003f8ffc003fffffffe00007ffe78007fffffffc00000e3cf0ffffffffff80e0fffffe001ffffffff00003ffffc3fffffffffe00007fffffffffffffffc0000fe3ff000ffffffff80001fff9e001fffffe77ffffc0000000000000001fc7c7fffffff80000073c0000ffffffffe01ffff800001ffffffffffc001ff00003ffffc003fffffc00007c78e187800000007fc00ffffffffff23e03f3b80001fffffffe47c07fff00003fffffffffffffffe00007ffff8007fffffffc0000fffff000ffffff, 0x3f8f8f1c300000000000000001fffffffe47c07fffffffc00000000000003ffffff871e78007fffffffc0000ffffffffffffffff8000000000001fffffe00ffffc0000000000000000000078e187ff800000003f8f8fffff000000000007f001ffffe000000001ff00003f80fc003807ffffe00007ffe00007ff0007fc000000000000dc1fc0c47fe0000000001b83f8000fe3e3c70c3c0000000001fc7c78e18000000000003f800f1c30f00000000c47f00000000001b83f81880000000000000000003ffff80000000006e0fe00000000f1c30000000000007f1f1fffffe0000000000fe003c70c00000000000000000000000000000000000ffffffffff23e03f007f1f1fffffe00000001fffffe000000003707f03fe03838000007ffffffffffffff00000fffffffffc47fe0000000001b83f8000fe3e3c70c3c0000000001ffff800007ff8000000000000f1c30000000000]
def P2D : List Nat := [0x6fffffff3befefffbfffe01de93000047009015c5befffffdcb37cfbbef3ffb44e0c401000800000010f89f7ffefc9330effcfbed0202c0c5000410440023ba7ffffeabaca3feffffa04704c3040180040061eecdfffeefba3e5fffffbe8036c8880000001621611a3fdfff8e28e83befbefb44fafc3140190651471e9763e77fdffefffffffde08000011a641822086003f04dddfbfecbc7ffffe7800003076c00104130008c68fefffdbebe9ffffffe0804021d144400300783b116f9dbb6e8b97ffffe78201b2266990608da9d846cff7ffefba3e1fffffbe00068e1c3045419455c38100d9dbb6e8b87ffffe7fffe4c4cfbbeef882183093608011045c1e0000040d13effcc510641df79f7feff27a7ff174fa09801c7c0808081208080000000ff70961fff7cff926305120000031a8202000800001fbfa7840fbf3df67ffbffff4ccfd73f8f0c01e3ec28c88910049080000061afdd133fbeffbe30878fa1802006609a020400c107f4f4fcfff3d9c4d31e3ec000001e880000000001072e2ecc0eb29efcff8707fffff377ddf77c6d4eda602c40000000020000000d77be45dd77cdf1b53b4908810011a6418a2086003f16fd97bfcc3d66dcec6600802066800000120000c6dfeddfdb6bcd1b53f7d881500190440003007010ee906eccb37ceb92b13dfdffefcf9e3fdf651573e68fc18902001000000021ffffbf3ffeffffb4d7cf8018000604082000008007c7fafcf7e19d8653571e6810161e3800208220011ddffbf3f74d751b457cf902382678208c00200b0f767fffef7d91f2edbdf9e405b440c1020800a02a092e0140c38fb8be6baa387eff262449174780000184bb0400cebbe6f8821820f810161efc103082600118d1d133f14d61030078fb116f91334c83146d4ec2347fafcf1c11d0651571e, 0xc47be45cd320c51b53b09ff3fffcfdfbefffffbfffeff27a7cf174fa08801c340808081000000000000ff70961fff7cff9263050000000302000000000003ba7a7e7ee9aca2688f1f762dfb2f7d9072cdb9d8c97efe9e1c7ffdf7ddffeff7fd333e58fe3c10058f9023022400004000000086bf744cfefbfef8c21e3e000000180020000002001f13c3f3df8666114c587900000078200000000004626ff6ef6d91e28da9f9ebf71f661f7dcfff7fd3c3f7ffb93a68fb3c14054d1016000000000000000006bbde20eebbe6f8d21d24004000081020800002001f0b6ac3df8616114c543100401030400000080000636fe6cfcd35c40d01f3e400a000c00200008028097f4977e7dfbeffebfabeffff2e3c79f757cd75478c9804000822e0f00000209760a079d7fcdf35d71c32e0100038eb8be2082083fc42d9ffff71fedfd474c80000006208080020000d78ea9ffcfff5f3dd7dff0c01000304901020020835d6f91b75ff37cff5ef2c200502061802288a8880fbfc9bb32cdf3ee4ac4f67748312248ba3400000c2ff926eefffffffd3bd3d89900008822e0d0000020fbb41fbffcdf3ae6ec4f6700024245820610040023feba6efebbfcebf2bf3f814204c9842584000023a7bff5fbf3cffbaeeaeefe51483724500641805086beff7fbc5d777ff9ff0f89cb80800120a0b0000000bf71f679f7fcfff7ff3c222c00000aa29ae0080003e5c5d9fbf653df9ff0e49c080b003a08184130000fd7bf66cf7b4f7ffffb8a00a2c880a2018a06a0601e7fdfff9f6dfdfbffbef9438ab001800506114100fffff9f127ffdf7d9ffee07d91102009a1c00000c25fbfa7e75fff7df77ffb83b0400081b6678801820c7efe9ff8befcf7d9fffe0d1d130204d61030078db1fffb7b74fbf3dff7ffb8225f0200190628c89d84, 0x1100206045945725d418388b7881924410034074135fb222675df77c410c187d4e4f4ffe2c9c41300383d73776effb6f7fffff9f8dbfd9bba6d39a36a76d3abff7e7ce1aea328ab9f7ffe4c4cd33e8f0801830820080110048080000041fc212c3ffcf07124c60a1e7fdff99f65fdfbff3efe32df22ee9b4668da9da4eeffdf9fba6ba8da2be7df7f9313f58ba3c00000e3000000400000000000006bb0400fefbe6f88218288000001880000000000007fffffc2effffffffffdf116f917b6c83146d4ec6747fafcf5c11d0651571effffffdfff7fffdb7bf7dd1f931204002080000043ffffff7ffdffff6defdf4230400c6990628821800fcffffdeff33f5db7bf3dd0202c3df0004104c0023bbffff7fedafb76defdf624744cf4511800c01e1e1300002104dc1a24840c3aef10033aef9be2086083e162587bf040d2098004636f44cfc535860c01e3e3fa77ffffffffbfffffffd1ffbf3c7047499455c7bfff26267ddf77c410c18402040000000020000000fc50961eff30f592630118d9d133fb6d79a30878f9eefdffdcb37cebbef3fff67fefcf7d91f2ed35f1efbfc9c9df45d1e02400618020000000000000000035dc210775df37c490c10400000046800000020000c69e8d9fda6b081a43c7c7fdff7e65ffffffb7ffffa3fd7e7be08e8329ab8f7fff4c4ed33e8f0c01c34c00880000000000000001aed5003baef9be308709210020022088000400c007e0d4b0f7f18184d31c0cc000000c800000000000077eaffe6fbbfffcff8fefb3ff7e7ae88e8368af8f7ffe4c4cfbbeef8821830f8fc1e9efc11308260031ddfd333f54d61030078fbb3fff373cc87146d4eca4b81f3b7efff7ffffffeffbfc9899347d9e000206000c000200000000000003e1c0587bf0c2c2098804637744cfcd35c40c01e3e, 0x40ee099e1823800802c3dfffff9bbeefbbe36a76d34de2004411707800001014420dd1144190725625bd010041cd4101002400018c15003b04d010300709101ed1070408200280a827fffefcfffbfffed35f3efbfc9891245d1e0000060000040c00100004b28307e040587bf040c2098004634744cfc535840c01e3ec45bc40cd320c51a43a08d93effddf747c3fffff7fedc2587ff170fa0980146bf744cfc73f8f0c01e3ed77be45dd77cdf1b53b49f7ffbf3e78ff7d9455cfbfffa7e7ff9fcfa698f1f7d4e4c48922c8c0000030fffe9f9fff7fff9a63c7d2c010033acf03020860800585818006131d9670e0e20d42066910000d21c04689e1f9e3823208a22c3dfffffdbffefbff36e76f3e16240409040500000007fbdfb2fffbe7fcdb9dac94408018d730d5104300007481342019e14c9189cf102a007a288000600e06342dab0f1c1050451150cfbffdf9ffc7fbeca6ae7df1f831204822200000043ffff7e7ffdffff69af9f4830000c6a184800210000700a06103cc4f35951c3811c133d104600100587b016d1033408200290a827fb8480cfbbe6f882182007efefefdbefefffffffffd3d333f5cf63030078fbf16fd173dcc3546d4ec27c7fafcf1e19d8651571efbfc9899f45d1e0040061200000200820200000001bfffff9cafbfbffeffffeb4744cfef3d8c0c21e3ed45be45cd730d51b53b09f1febf3df8676194d5c7bfffff77ffdff7c6d4fdf616e44488024860000030d7ffeddfdf7fdf1b53f7d0c810033a6d19a2086083fb7fff7ffdeff66dcfdf6008020f6c0000012000839201220249432e4ac08281be9b3c3047001405c7bffff7e7ef9fefb68af9f757e4c489024840000030ffffdf9fff7fffda6be7d0cc1003324d1102006083fbff7e7ff9eee369af9f74080b0f5c00104110008, 0xc45be46cd3a0c53fd7b8bf022ecfdf92061cff8724a0405800800082088000762dfb3679d072ffffdc5c68fe9ff8aeb087d9fffe011c1300000600100185b137fb7b34e8f15ff7febc221f2266990628da9d840402070eda22209a63c1d8826c899a6418236a7613fa7fffffffefe7ffffffe205f2266990608da9d848443e76edba2e5fffff9f8826ceddb745c3fffff3f102f9dbb6e8b87ffffe7b4080b0f7c00104130008448e099e8a23001803c3c88b6c899a6418236a7613f040587bfcc3c6498c04634744cfedb5e48c21e3e6cff5f9efb23e1da6be3d8d1d1f3fb4d65134c78fbf0485c7bf8c8c2698f07020000046990608821800f813571efc32b0ca6ae1d8d1f9f3f34d751b457cf800000000000000000000622df3b76dd172fffffcf00036766088220efbcf9ff0202031e8202000800031a32226609a420400c18622c4004699062882180068fc189830218000020200806c2c0074582fb3ff1e4d8200675170780100106146444fc424840000038c058840cd000040240000d1f83d3c7002410440060000599814603879ff0e0cbb0400cc33e0f0801820f810101eac1010000001188b500190440083007011a3f86678a08c00200b0f00000191044110725624b97608019d77cdf1043041f0202839e8202004800031a3a227609a420600e1a347fae4e1810c0050151404002060c3804135d518326c1003228f93c0004083e0405878f040c2088004614744cf843584040163ec05bc40c1020840a02a09fff93d3ffefbff24c60e3edc240449170780000100047b4f000418036ce7d7c600801f8a6808100305188a10819a6418a2486001a1c05878e082820888047fff4ccfffbfef8c21e3ed3ec8891045d1e00000605022ecc0410041cf787074000007b704040010004622540066990628c21c04, 0x3971767875b4f7e7fe382f2e2ecfcfb29efcff8727f5efd133dcd35c6d4ec27cb80b0f7e8a7bc13000879ff5f9e7d37f7ca6ae3d7ee12c33eef9ff24c60811a3a261c29ac20600f1f347fafc31411d0651571e068e898f8a6b081803c7c0897c899a6418a36a76131a3a264409ac20600f1b03f744c081b7e78c01e3693ec8891045d1e00000610d1d133304d61030078da112f81234c8314654ec24bf7f4f883ffefbecfff7d7efe9ffdfffdf7ddffff8fdfd3e207df9efb3ffde1fbfa7e60fbf3df67ffbe34744c6c135840c01e3687efe9e9d3efcf7ddffef8fdfd3db07df9efb3ffdd1a3a267c29ac20600f1f03f7f4fc89f7e7becfff747efe9ff0befcf7d9ffff8fffd99ba6db9e36a76d31fba267e2dbf3c600f1f37ffefcf9db7f7ed15f3e97ee8999d77fdf1843c6df7fbf1e24bbbbecb387c4058000000010180000004bb0f03cebfe6fbaef9e1016000000104c700000018af7c8d9a7498effbf714010581000403140440c034ffbfff1cd3f3f7df7df006140000000804008200d0202c1df0004104c00211238263a288c00600f0f220db2266990608da9d84689f5f8e3823a0ca2ae3df0202c2c58206104400230a3a265c212c2020031f347fafcb140190651471e689e1f862803208a20c3d811c133d1006001001879a27d7e78e00c8328a38f7f4fffffff7d9c7ffffffe810161ea800208220010d13ebf3c5046419455c7bfffffffffffffffffffff4080b077c00104130008c48e898e8a23001803c3cd1bebf1c7047419455c79a0405878e00082088004204704cf041180040161eecdffcccf321c51b53b29f7f93d2e58ba7d04400e3ba7a7e7ea9aca2688f1f762dfb277d9072cdb9d8cfbfe99972c5f1e0800c7df13c3f3df8266114c187b137fb73b6c8f146d4fcf766fffe77d91f2edbdf9e, 0xb8101600f4103082600010d1d130304d61030078dbe040581bb040c2098004634744c3c525840c00e3e8403e44cd320c51b53b09f0202021c8202000800031a3222460924204004184220502469906288a98809760a071c7dc5f35d51c32e0140f3afb8be6baa3865c0281e71ff17cd75c70ffcf5fffffffbfdffbeff96008001c6581810410412e8140d3aff9be6bae387ec42587ff170fa0980146bc744cfc73f8f0c01e3ed75be44dd77cdf1b53b49fe212c3ffeb8ff24c20a35e3a267f3dfd7c610f1f6b4744cfe73d8c0c21e3efe10961ffe5838926105077e8312248ba3c00000c0e0405849f040c20980041df64c48922e8f0000030068e89930a6b081803c7df7ffffee59be7ddf79ffdeef062449174680000183c080b0b1608184110008428e0997084b080800c7cd17ebf2c5006419451c78ee90624491746800001849b04008822e0f00000203ba41b932c5f3ac02847577c9376659be7dc9589efeed06eccb37ceb92b13dfdd64dd9966f9d725627b13a409930c5f1a00004747640242658b87500400a3fefa7efffbfcebfbbf3f9d420dc9962d9c401023a7bfc1bb32cdf3ae4ac4f7f7f9312248ba3c00000c3ecc0587ff170ea0980146bd744cfc73f8d0c01e3e7bff5f9f3c7fbaca2ae7dfd1d373f5cf67130478fbea507e7ff16ce209811d3c080b033e0818413000868ff5f863803a0ca28e3c70202c1df8206104c0020114d91334c83146d4ec27c080b083a08184130000bb709011245c1e000004170202c31e8206104c0002114791234c83144d4cc05db8fb38baee7ff3fe1e1f97176707594f7e7fc38372e2ecf1eb29efcff8707fdc7d9fffff3ffdffcf49cb80b003a8a7bc130000f810160cf4103082600017ae3ecd1ef69efeffe707e5c5d9b3d653df9ff0e0bc080b0f3e08184130008, 0xc6ce899f8a6b0c1803c7dd1ffbf3c7047499455c7bfffa7277d9f478690e1a600c40000000000000000d77a841dd77cdf1a4384908010011a440002086000ef95efccb77fff96f1fdf67fefcf7d11d06d35f1ed7fe8d9fdf7fdf1a43c7c72c2e4c04b29efcb78704100d8d882e8b87f6ffe7e34f44cfc535840c01e3efbfc9899f45d1e00400618d1d133fb4d61030878fba3fd7e7be08e8329ab8f7fbd4b0fffbe7fcd31c2c03e569e101cfcf659c7e60002cec4b305c3cff8f2fe062587bf040c20980047ffe4c4cd33e8f0801830fc10961efe30309263011d9ffbf3d744741b457c7beff262769174780000184230400c6990628821800130003230cde3ae4ac4d7fdfd3f3ffcf67134c78fbb3f26263cc8714410c08777f4fcfdd35d44d11e3ef8fe1f9efc33b08a62c3c7222ecc0cb28efcff87041e3fa7840f3d3df677fbff7f4fcfff3ddc4d31e3ef870161efc103082600118ddd133f14d61030078fb11ef91734c83146d4ec27dff4fcf9e3f9f451163e689c18902001000000021fffd3f3ffeffff34c78f800000060408000000800766fffef7d91f2cdb9f9e9761e061c7dcdf75dd3c3fffd3f3ffeffff34c78f84585818116535d9770e0ffb8480cfbbe6f8821820ee9e999faa6b081803c7dd8b7e8b9e6418a36a76131a3a267e69ac20600f1f7fff4fcfffbfffcd31e3e0761e06103cccf759d3c3afd91133aefbbe20860c3e2707a7bf044c209800c626ff66e6990e28da9d94f810161efc30308262011fdbfbf3ffcf77134c7cf900681030408000280a027dfe4c4c9a3ecf0001030f850161efc30b082620118d9d133f34d71030078fbeff27274d174780800186bb8420eebbe6f8921820c69e8d9f9a6b081a03c7df7fd313a48fa3c10050d35daa00775df37c610e127c0d0b0f7e1818453140c, 0xfcffdf9eff33f5da6be3df9fff9b9ee63aa36a76501c0281840f313cd65470eb7744cfef3dcc0c21e3efe9e999ffe7b181843c7dfd3d3b3ffcf63034878fbfa7a7e7ef9ece2688f1f6b4f46cfef3d8c0d21e3efe9e9f9ffe7b389a63c7dad1d133f1cf63030078fb516f91735cc3546d4ec27c7fafcf1e19d8651571effffffdfff7fff9b73f7d0c810033a6d19a2086080e4804c88b258cb92b125ff284b0fffbc7ec931828eeffdf9ffb6bedda6be7dffffbf3ffeffffb4d7cfbbbfff377cda7346d4eda0880103022ca2b92ea0c1fe70961ffe78b89263051fd393d3ffcf27124c60e3fa7a7a7ff9e4e2698e1e7d4f4fcffe3d9c453163efffc9e9fff7dff92630700ac6c2c0074d8efb3ff1ff86a587ff9e0e2698e167f4f4fcfff3d9c4d31e3e01ef69e00187c76d9cfaff4212c3ff8b07104c00a3196f91774da3346d4ed2757fefcf9c35d4651573ec45be45cd320c51b53b09d1febf3d7047419455c7bfbffff7ffdeff76defdf764f4fcf7d11904d31e1efc70961eff30f592630118ddd133fb6d79a30878fbba7a7e7fe9aca2698f1f7e4f4fcf7f19984d31e1e3ba77ff72cdf3aefbcffffdbd3f3ffcf67934c78fbfff27277ddf77c490c18636f46cfedb5e68d21e3e3baf7bf32cdf3aedbcffffffd313beefbbe30870d3f16a587bfcc3d6698e061ddabff9966f9d73de3fbffffdc9df77ddf1a43a68774877e659be75cb78beff1424063dcc354410c006366444ce9b4e688218301300206104dc1a25941c27262ecc0492865cf787040ebda784033c29b673fbff6f4fcfffbdfecd31e3e00036766088220efbcf9ffff93d3ffefbff24c60e3e0404063d040400100007fff4ccfffbfef8c21e3ec68c88998269081003061ffffbf3ffeffffb4d7cf9a3f06260c086000008087c284b0f7e081a4130008, 0xc45a800cd320c5184380988b78819a6418a3487410000581800603059670e0cbb0400ceb3e0f0821820c45a840cd220041a43808d1fc3f3c704641144587bfffa7e7ffdfffe698f1f7dfe4c48922e8f000003000016060008000659c38388b50819a6418a3487011a3f87e78e08e82288b0f622de2066990628d21d04c4508008d320c51043000091ed3c0074782fb3ff5ffffa667eb9fc78600f1f7fbdfa2efbbe6f8da9da4c45bc40cd320c51a43a0988910011a6418a2086000a045d981c603879ff0e0ffff4fcfff3f9f4d31e3efbfc9e9ffc5d3e8260071afffd9bbaefbbe36a76d3110200334c8314410c0014420dd1144190725625bc4588008d320c51043000080040c18700826baa307fffff377ddf77c6d4eda622842066990628921800c44a800cd320c51843809afdd133fbcfe3c30878fbefff7e7ff1fefb29ab9f7fb84b0fff3e1f4931828ffffdf9fbe7fbeda2be7cd13effcc510641df79f7ffdc2587ffdf3fe498c146bf744cfefbfef8c21e3effffdf9fff7fffda6be7df6e12c3ff8f97d04c40a35fba267e79fe78600f1f7fffffefffbfffcdb9fbefadc989124591c00000612c810033aef1ba208608004800080021009923020b46fafcf1c11d0451171effffdf9ffe7fbeda6be7df5f9312248b23000000c25982006759e260410c100080103000c22392ca0c1c45bc40cd220801a43a09fffd333ffeffbe30878f80585998146139f9ff0e0fffe4c4cfbbeef88218300563676edba6e7fffff9ffdbff9bbeef3ba36a76d3ebff7e7cf1eee328ab9f14b8bb3010c273f3de1c1fffc9899f67d1e10430612401002208b0300000081a7fdff98a61f9fbef3efeb2df22eebbc6e8da9da4feffdf9ffe7bb8da6be7d28810031ae61aa20860000e902e8c233cab92b13deb6744cfefbdee8c21e3e, 0x789e1f867c13308a60c3cdd3d3f0e54d65134478f9a3fd7e18a00e8328a38f0221b2266990628da9d8493608011045c1e00000410883c091a6418a22a66024d8781c417737d9670f0c8b0b03c6aca6bb2ee1c18761e07983eccf759f3c30ac3c0d1a7498eebbe707ffffffffffffffffffff80b0b03c08d263b2cf1c1c57be44cd324c71b53b08d3febf3c704f4d9455c79a7fd7e78e49f9f28ab8f347fbfef1c91f2e59d79e69ff5fbe38a7a2eeaeebed93c3f1df4464134c787bea7a7e5cb16ce228831f344fafcf1c1190651571efe9e9f9fae7b389a23c7df53d3f3ff8b67114c18fbb27a7e3be88c82698f0f774f4fcffd35944d31e3efc9e9f9efe33309a63c3cd13c3f3c704641144587bba7a7e7ee9aca2688f1f7c4f0fcf7e1998453161efbfe9f972c5f3e8a20c7dd9bfff9df647cb36e7e7bba7a7e7fe9aca2698f1f08b0b0302aca6bb2ee1c1689e1f9e2823208a22c3dd8a12c1df641cb24c6023f2787e7bf8ccc2698f0f03b0f03081f667bacf9e1689e1f9e3803208a20c3d899d131db6478a308787bb37f7e3bec8f9769af8f344f0fc3140190451061e8440a068d3a0c535d7182000000000000000000002b147d9a3ce8397dffce0c267f4f469d1e2beeffd7c45be46cd3a0c57fdfb8ad1fefffc714741df7df7f106f91334c83046d4ec2344fafcf1c11d0651571ec41be76edba2e1fffff9ed93c3f3df4464134c787bba7a7e7fe9aca2698f1f7e4f0fcf7f19984d31e1efe9e9f9fff7bf99a63c7dfd3fbf3ffcf771b4d7cf9a3fdfff8e68f87befbefffffee4efbbeef8d21d34d7ee889dd77ddf1843869fee1283beef9be2486083fa726267d9e460410c187f4f4e4efb3c8c0d21c34fa9e9f9f3c7b388a22c7dac35083bacf0303487093fa7a7e7ff9ece2698f1f622c42066990628921800, 0xfffe9f9fff7fff9a63c7dfffd3f3ffcff7d34c78fbfbfa7e7ffdeff6698f1f7fff4e4efbbeef8d21c343ba57bf32cdf3ae5bc7f60006c6c4110441db79f3c00059d882208839ef1e5fffe4c4efbbeef8821830fffc9c9df77ddf1243061fffd313beefbbe30870d3fb726267dde774410c18764f4fcf7d11904d31e1e01216060008402659c382d1bc3f3c704741144587bfffa7e7ffdfffe698f1f7f4e4c4cfb3c8c0821830fede9f9ffe7b3c9a63c7c0002c6c41305c3cb78f2ffff26267d9f478410c18767fefcf7d11d06d35f1efffe9f9fff7fff9a63c7d2e03c0c38fb9beebba7865c0781871f717dd774f08080b03000c223b2ce1c1fefe9f9ffe7b389a63c7dffffbf3ffeffff34c7cfa5c8281871f717dd774708000b03000400032ce1c1c45a840cd320c51a43809f7fd3f3e78fe7d14458fbe2787e7bf0ccc2298b0f774f4fcfdd35944d11e3eecde9f9efb23e59a63c3dfff93133eefbbe20860c3b37ff373cc87146d4eca7f6f4fcfff3ddc4d31e3efbfe9c9d347d1e0a02869aef5083baef9be34870925d8781e75ff37dd77cf0ff4f4fc3f72d9c4d30e3e97008001c65c1e1041041fd393123ccb23020820c25802006759e060410c104b005020e3ac2e88a88a09700a079d7fc5f35d71c3fd3d333fdcf63030878fbfa727a7ff964e249841c4b804000e3ae2f8820820ff9e9f9ffe7f3e9a63c7dff3d3f3ffefeff34c78fa5d8200675df37c410c107f4f4fcff73d9c4d31e3efe9e9f9ffe5b389a61c7c77c8312248ba3c00000c1eefd7e5cb17ceb28a39f29d704cb862f8d040063e7b3016172c5c3a8220050f53c3f2e58b67114418f9a2f87e78e08c8328ab0f7dde4dd9966f9d725627b3ba41b932c5f3a8020475ff7d3f3ffcfe7534c78fbfa7a7e7eb9ece2688f1f7d4f0fcffe2d9c453063e, 0x347f0fcf1c11d0451161e00016362088220e5bc797fffd393beefbbe34870d25d8200071970784104103ddf0fcb962f9d451063eecde9f8efb23e59a63c3d0883c0d1a7418aebbe705a27dfff8e68f87befbefffff4fcfff3f9f4d31e3efedfdf9fff7bfd9a63e7dfd3d333ffcf63030878fbfa727a7ff9e4e2498c1c7fff4e4efbbeef8d21c34c45a840cd320c51a43808d1fc3f3c7047411445879a3fd7e78e08e82288b8f347fafcf1c11d0451171ec45bc40cd320c51a43a0988b10011a6418a2086003fffff377ddf77c6d4eda7d4f4fcf9e3d9c451163effffdf9ffe7fbeda6be7cd1bc3f3c704641144587a590200675de374410c1000900191044311725624bfeffdf9fff7bfdda6be7dfdfff9bbeef3ba36a76d00400818006111c96506080b0b03000c263b2ce1c1d65be45dd778dd1b53b49f5ffbf3e78f7719455cf8000581800603059670e0b47f0fcf1c1190451161e]
def NW : Nat := 801
def DR : List Nat := [0x1e000801405f005017805c05d017003805c00a017000801403b00500e803803900e003803800a00e001809c09d027003c09c00b027001c09c00300501cc01407200401cc01007201c01c407000601c000801405700501580100570040158054055015002805400200500cc01403200400cc01003200c00c403000a00c0018010093024024409000b024001c090003005022c01408a022022408800b022001c088003005013c01404e004013c01004e003013c00c04e013013404c00200500ac01402a00400ac01002a00300ac00c02a00a00a402800600401fc00c07f01f01f407c00701f000c01407700501d800c07701d01d407400701d000c01406f00501b801006f00401b806c06d01b001c06c003005008c014022004008c010022003008c00c022002008c0080220080084010063003018c0080630180184060003005016c01405a003016c00805b0160164058003005014c014052004014c010052002014c050051014000c01404b005012801004b004012800c04b0030128048049012000c01003f00300fc00803f00100fc03c03d00500dc01403600300dc00803700100dc03403500500bc01402e00400bc01002e00200bc00402f00b00b40140270050098010027004009800c0270030098004027009009401401f005007801001f004007800c01f003007800801f002007801c01d005006c01401a004006c01001a003006c00c01a002006c00801a001006c00401a005011c014046004011c010046003011c00c046002011c008046000011c00004600501ac01406a00401ac01006a00301ac00c06a00101ac00406a00001ac00006a005021c014086004021c010086002021c008086001021c004086000021c000086005026c01409a003026c00c09a002026c00809a001026c00409a000026c00009a004029c0100a6003029c00c0a6002029c0080a6001029c0040a6000029c0000a600500540140130050048010011005003c01400e004003c01000e003003401400b005002801000b004002800c00b0030028008009005001c014006004001c010006003001c00c006002001c00800600100140140030050008010003004000800c003003000800800300200080040030010008000001000000000000000000000000000000000000000, 0x209cc2700030050e8c0143a20040e8c0103a20e80e843a0003004093c24c24d097097400825b005094c008253094000c01023308c08c424024100308fc01423700308dc23400300508bc010216085085407003f01600fc0084170030ffc200201081081420400b003082c00820b001082c01439f0050e7801039f0040e7800439f0e70e740101e707907940101f300207cc0041f300207ac0101cb07207240101d7003075c0041d7003073c07001f01c00780141af00306bc0081af005069c0101a7002069c01419f004067c00c19f00306f80081de00307e80081fa001084819400e065002818c006027006c08801b01d006c07001b01c006805801b003064c008193001064c00c18b002062c00818300305ec01422a00308a801424a0020928014267005099800c2660020998000266028011816c01200e011809c047024011c07c04701e011808c04601c011c07004600f011c014163003058c008163000058c00815b003054c00c2d60000b5800c2ee0010bb814400e00504f813c00e04f001809c06b02401ac08806b02301ac08c06a00304b805806b01401ac00c12600d01ac02c06b001050c00c13b00004ec0101330020d180003460020d7800435e0470028078086005045811400a045001809c087004043c07c08701d021c008106016021c04808700203f8034087009021c00411b002044c000113004042c0143a70050e980103a70040e980043a70010e980003a70000e9800c3ca0020f280043ca0000f280f400e03d00280f400201c02680ec00a03b000800c0e700303980e4002005037c00c0de00203780dc00200303580080d600103cc0140eb00203ac0040eb005038c00c0e3001038c0040d30010f6c00c40b003102800440b002108c008422001108c0cc00601c02980c400600302fc0bc006016029c0500a7012029c00c0ae00202b80040ae003032c0080cb000032c0080c300302ec0100b200302ac0080ab004114800448f02802840a000e02800280a00060280008094095025004809400a0250018094002020020408001202000380800060200008064065019004806400e01900280640020100104040012010003804000a010001801408f005023808c08d023002808c006023000801407b00501e807807901e0038078006, 0x25d002c96800b01c0a8c0149db276276485485521221240149a7005264c01498f0ec016c070262208208482000209d01cc27407201c09cc7f47f50051fac7e800300427ac9e89e9275275478078101c082c01095325425447687691da001809c39f0220e7c07439f0160e7c01076f0011dbc0701af0051c9c0107270041d7c0701fa0ed006819407206301c832401a0ea006c6e800b0031b9c3ac01a01c064c07018b0041b3c0086f70031bcc0147e600e0998078266023099807026619900083b00470eb01180701630021a4c00c68f01c0b58070346000245800492e00516085800060270e9c0883a701d0e9c0583a700415cc0343a7001161c00058700015fc000577000255c0703ca03d01c8540002156002c00c55701c037800853300314bc0700d6002149c00c523005153c00454f00215ac51451514500080580eb003159c50850914200080580e3016034c0700d20160f6c0703da016102c058423001277c0009df13500184d40020e8029c0700ae002130c00c4bf01c032c0700ab00027dc06403a01901e806408e02801c806407201001c805c07200e01c842800610400183e00060ed0ed43b40120ed00183b40020050ebc0143ae0eb0eb43ac0060eb00083740060d800183c43c5109002c4240070c300182f40060f00f043c000f103003c40c0070b000183bc3bd08800183b83b90f7001c1ec006074001847400b11d000c46000f118000c44c44d113003c44c00b113000c43800f10e002c0143270050c980103260c90c943240020050c1c0143060040c183043050c1001801035b0d60d640103b30ec0ec43b00070ec000c3403410050eac0143aa0ea0ea43a80070ea000c0103560d50d5438c00b0e3000c3780070ce0ce437000b122002c44800b10d002c3ec00b0f5002c34800b0d2001c348003023013c0102ea0ba0ba400c32b0ca000c08c02b0c4001c2cc2cd0030c2c00c487003111c00c4330040bcc2f02f10030fac00c3d30b60b6400c2df0b7001c2dc0030b1001c2bc00301c008c0700220030a8c0082a30020a6c00c2931201204070063005106c00841b1061064014403003100c4004010050f3c3cc3cd024016c07c05b098098426826909b09b426c00b09d09d427400f09d003827400b09d002827400309d000800c273, 0xbc40022fc2fc4014b8f0ed1d783ac266016153c0589df0e727dc3b403a00e0c9881400b003203c0643ae27900189e400225800088cc00222e0018930006278001c3b807227c000c85800200424a8928929256000c9480072432434a04a05246001c91800326c26c49b0002]
def PW : Nat := 83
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
  | 3 => 3
  | 4 => 179
  | 5 => 1513
  | 6 => 2819
  | 7 => 1135
  | 8 => 51
  | 9 => 1
  | _ => 0
def SW : Nat → Nat
  | 3 => 33
  | 4 => 57
  | 5 => 57
  | 6 => 45
  | 7 => 33
  | 8 => 21
  | 9 => 9
  | _ => 0
def SB : Nat → List Nat
  | 3 => [0x1518ed048064c650403263a82]
  | 4 => [0x70d000e40c000bc427439d060004240381ce8300000009d2ef4500000007597ca2800027407075d060000005f81d28a0002fc01c0260580017e00700e20c0003b4064769060000005f81d68a0002a30262980980004e80e07b20c000000274b71140000005ec0388a00009d01c27a4180004e80e059a0c0002747680710600013a0385d8830000ed0192814180000e04c103a0c0000003acc7d1400000003852f8200009d01c2f44180000010a93ba280002745140981600000013a5828a0002fc01c0e74180004e80e140a0c0002743a40981600013a01c1d28309d00e01c0260200004e87581302c0002743ac039060000005762b8920002120eb0260580010907580720c00006439c9f50600003800c40e8300021501c0064180004e87700e20c000a8c39c0982600013a28404c0b00000009d2f34507680c8738130100002740700d10600013a0383fc8300031e01c0e74180000000e103a28000000c6c09a1400000041040e8a00009d15c0e94180000c8ae0b0a0c0000003acbe91400000042a0388a0000002152084500004e873874a0c27407039c0980800013a1d61ce8300009d01c0984180004e90404c20c0000002749dd140003b40380b10300009d01c2f24180000015a95da480009e406439d060005f81d604c0b00009d2082f24180017e07580720c0000008489dd140000000385338200031e1da01c4180007680c93aa0c0007680700de060000000006339100000009d26c450000000ed0a9c48000274070b7d060000003b42c11200000009d2c64500004e80e00320c0002748200190600042403800c830000eb00e0588180004e80e13aa0c0003ac0380de060001da1de1ce830002fc0eb0e74180004e80e19020c000000274071140000000006358900009d06301c4180000004e904228000000bf09dd140000004240388a0000ed1130e74180000010910422800000027454d1400000013a2c08a0002150eb0064180007684e873a0c000000000c772200042a1d64ea8300000000031cc484e80e01301a010000000274b01140005f803800c8300009d01c25441800000074903a2800007009881c1600001c03840e8300009d01c1b341800000075903a28000bf00709d50600000042a1d28a00021501c0260580010a80700e20c000000070b270400000042a1d68a00000001c2f94500004e84c074a0c274070260098080001da1ce2288300009d0eb0984180000017e00e228000000a8ca61240000005f84108a00009d01c1a24180000004e95b228000070a6409a0600013a038364830000002f701c4500000e073903a0c0a00647680700800042a0381ce8300009d0060e94184e80e003013010000000070c7d1400013a1d600c8300009d01c1ea4180010907580320c0002743ac9d50600000063c0388a00000009d1454500010907593aa0c0009e40649d50600013a4b60388300000009d2ff4500000004e874a280002740700981600013a01c0388300000009d0eb4500004e90401302c000274038821060500321d601c040000002120e94500010900e01302c000848038071060000004241d68a00009d02615305800000151873a48000000274509140001da0321ce8300000009d1e04500004e92180e20c000000be007114000000000637890000ed0191d74180017e07580320c0002740703390600013a0382b88300000001c2fa4500004e80e105a0c000bf03ac9d50600013a0383e2830002150eb0260580010a87580720c00027407039d0600013a4101ce83]
  | 5 => [0x1c0f3006c180000e0eb814a4c000000070ac7240000001d620d8a00009d0eb01c45800000075831e48000000b640732400002e3b40391300000001c23fc900000007393ee480000002740713400000003835f8a0000000370e9c500000c873874e0c0000700dc09a1600000028402d8a01901c0e70268200000700e01be0c0000005cc071340000001d606f8a00009d09a0066180000c875873e0c000070a8809a1600013a1361348b00000009d2084d0000000f013ae4800016c07001b060000000005979900001c0f60294980000e04280360c0000943bc071160000000383778a00000021201c4d0000000f000b62800090c07005b060000000384218a00009701c0164580000e073808e0c0000000705631400013a03803e8b00000026c0e7c90000000a18a1268000064070263060000005f80398a00009d01c00c4580000014300e6280000002743a5140000384f4052930000000261538d00004e80e01302c00000003854f2400013a01c0388300000020f01cc50000a281301a44c0000002743ad140000000384fd8a00002801901c4580000017e00e2a8000000070ab3240000002c004d1a00000000e160c900000c80e014a2c0000000649df140004f20320388b00010a01901c4580000c80e091a2c000410064071160001a60320388b00009d01c0244580000c80e01e22c000000000a9f320000000383718a00001c14e0268980004e80f00330c0000dc09854e1600013a03c1368b00006301c1b8c180000007593562800007033805b060000004241d68a00001c0b3029498001510130a9c2c0008480788451600004a2260388b0000000232fa5500000e00b0ae60c000000274019c40001da1ce04d1300000009d09b550000000000a1664000000a9c0df1400000042a1d6ca00000030701cc900004700700e44c00007075c0470600003802c417830000002122115500010900f00330c00000007055f240000000384838a00001c2c5011c180000000e0806283b406407039d0800039003802c8b00009d02102615800000109003388000274038085460000000003c19900000024301cc90000000a101be2800000025c071340000380221ed8300014d01c0268580007481301a44c0000707c405b06000000038619920001da01c029498000001040806280000000703cf140000000385a1920000eb0260348980e0738148162100002740703b11600003802c1cf8300000009d09a6500000000015266400082005839f060000000b60398a000000000295e480000e13d008e0c0000000702171400000003847b92000000000000fc0000000ae0b0e480000005145131400004a13a0388b00000024a0e9c500000012a074e4800092807009a160000000384ff8a00000e24a01cc180000000e0676480000000649b3140000384a804d130000002cd01cc900000e0a001342c0007f4070055160000001d64958a00000001c15cc900000017e00e328000000848269940001da0321ce830000000eb254c900007680c94222c00007039c163060000003661d39200001c1b3026898000000748166280003ac05c03a2600003804c0590b00000e01c02cc180000000e105e480000003ac6cf24000038166023830000002ef016c500000007581662800009406439d4600013a0381288b0000000eb19bc5000000077874e280000702641621600003802c3af830000000eb292c900007593b073e0c0003bc07009a160001de01c039830000001c801c4d000000000155e640000003ac3bf1400000013a03cca00000001c310c900000000e0f8e4800000027468d9400000003843f8a00000001c30fc500000c80e00360c000000b100731405003203c01c4400001c0160f6c180000000004eba400000007039f2400028a04c0521b00014229b026898000fe80e008a2c0007680700470600003828804d0b0ed01901c27a4200000016e00b62800096c44c0730600003820c1cf8300000030d01cc500000010900f328000000bfc44f1400000013a0c6e20000002080e7c900000010a875a680005080980d22600042a0460348b02001901c0064200004e80b80e22c0000a044c0721600000000058fa90002150eb1064580000e13b014a2c0000009d89df140000320384eb8300001c0370e7c18000000001093a4000000000ae73200003226a0388b00001c01627ac18000000b00ae648000000b04267140000002261d38a00000001c231c500008980e01342c0007f43240711600001c2260398300001c2810294980010304e80e22c00039c0a44dd260000001d62278a00000001c2ddc5000000000177e640000380704ff060001da4940388b00000029c0268d00000013c873e480007f40700192600013a2260388b00000001c1d7c90000001690036480000702cc05b0600000003832f8a0002fc0eb2764580000004e8842a800000039c54f2400013a0381ce830000e90260290d800007074814a4c0380700980a42800000003858b920000002aa0268d00007581301486c00000058039f240001d601c05293, 0xe01c099c1800075883014a2c0000003ac2671403828004c069040000002150067100000010a84daa80700dc0980a4180000000382418a000000145011c500000000e17de2800027407026516000000038345920000000002b6cc80000004e8773880002740700198600013a0381368b00000009d01cc500004e80f00e22c000064070a07060000006280398a00000009a2076500004e90404da2c000000000a833200000013a4118a00000001c1334d00e073808814a100000002740715400004013a0388b00009d01c2034580000017e00e228000000000a2f320000004240398a00021201e01c4580000004e80d32800009854c0a43600013a03802a8b00000009d2085500000b003074e0c0000002741c9540000000383cf8a01c0160060268200000004e81a3880000643a409a1600003201c1d38301900e01c0268200007580b00360c0000643ac09a160000000383138a00000001c0bac500000c87580760c00007035401b06000000424038aa000000145006c900003180e07b44c0000000706cb240005bc0381cf1300000001c13cc500004e84d84c28c0000707a805b06000000424034ca09d01c0160064200000c80e13ea2c0000002747f9c400003800c229830000000eb2c3c5000000008874e2800007004409a1600000003c40eca0000002d1006c900000700e008e0c0000009b009a340000005ac00d9200000026c00ec900007580b13ae0c0000003ac0471400013a0381308b0000001420294d0000000001576640000000704c53400000000040ee900000001c2d7c900000000e0a56480000003b4a072400001c03841d8300009d01c0114580000e04c079e0c0000640701191600000028a02d8a00001c1000294580000008013be280000003ac4e7140000005760389a00000021501e650000000f0014a6800090c0700a52604a0320381ce8400001c1410268580000e079814a2c000274268261860000006160399200001c03714ac18000a30a281306c000a8c0700983600000000042ae900000001c235c500000000e14c648000bb40700591600000000c1d3920191dc01c0e74200017e075811a2c00007001809a2603802c1ce0528400009d0c901c458000000a294fe48000000070b97240000321dc0398300000001c1e8c50000000758036480007b0070059160000b60380528b0000002b20e9c900000004e80e32800004409854e160001d620c00d8300001c085029458000fe80e009a2c0000000707ab240001da0321d28b00009d01c0064980000e0d780360c3b40640700981803806e00c04d0400000009d2086507680c80700e2100000009d43a72400003228404d0b00001c0ce0294980000e13a81344c0003b40643ad160000000385278a0001da01c2e3c180000e0ae014a4c0000003ac9d72400013a03811a8b00000021201c6500000015d074e280003a40a40b1160000320380698300000001c274c500004a80700e44c00027408c0985603804c0520580c00009d02300e5180700e0148162100000000583a7140001d620c4eb8300001c0160268580000700e00b60c0003ac0a40b1160000400321cec30000000002fecc80004e80f04c30c000000274609940000001d602d8a000000142011c500000000e06ae2800082005809a160000002c05769a00020409d01c4580000710400b60c0000003ac84f1400000000028b9900000000028ccc800000000146e64000a8c09854c3600000042a210aa000000153298c900000004e84c38800001809854e2600013a03802c8b00000030601cc500000000017ee64000b6807039e260000000382298a0000002e601cc9000000075974e480a0064070019080000000005a39900001c1510268980c80e003014a100002c80640711600013a41002c8b00014301c0260d80000000016b6640000001603a7140000005da0389a0000001e0011c500012180e008e0c000274070021160000380b004d0b00009701c0114580000e073814a4c0000380701630600003837000d830000000e7277c90000000a281be28000000274131540000001d60b18a00002001c1144580004e80e003a2c000000508507140000381ce133830000001ec01c4d00004e80e103a2c00000057039f2400000013a074aa00000025b01cc900000000e1726480000645703a7060000000005ff990000eb2760268580007580713b60c00027426c0194600000028400d9200000001c311c900000b0130a9c2c0000008543af1400013a0380128b000000000299f080000000e189648000000070a5b2400013a03800c8b0000000eb0888d00000014400e6280000000003a73200000042a1d6aa00001901c11e4580000e067008e0c00000007009a3400003820000d8300000000e01cc90000000f0003648000070570047060000000001d79900009701c00649800000083074e280002740703a5160000320382c28b00002524a01c4580000e08301342c00000018c3a72400001c03820d8300000009d0796500003180e01344c00000082009a3400000001c41192, 0x2c2cc8000000758cd6280000a03ac03a2600000013a178aa00000001c106c500000e0d9808e0c00000018c07324000000000411990000002a60268d00000707481344c000000070c3b1400000013a62aaa000000208106c500004e90400e22c000000738072340001da02c1cf8300009d01c0ea4580000000e01be280003ac03809a260000320381cf8300000001c264c50000000eb8d9e48000000070a8b140000004d81df8a0002f109d01c4580000010b073e480000000706871400000003857b9202001901c0e74200000004e859b880002740702630600049403800d8300001c1200294580000004e878aa80700580980d20800013a1340428b00002809d01c4580004e80e04c28c0002740700a51600003800c05983000000000153cc80000004e80e22800007026468b0600000028a0699200000001c2076500004e84c00d30c00003818c072260000004d86019200000001c2e1c90000000000b06640000002748211400013a0380268b0000002c0016c500004e80e01322c0003bc07001b0600000000056f9900001901c1d7c180000000e0a7648000000b6c071340003fa0381ce9300000028b0294d00000013500e6280000000dc54f140000004240388a00009d01a04c4580000004e821328000070058953060000005442a78a00000017a1028d000000158074e4800000097c073240000001dc1d39200000021501c6500000000e0976280000702e80a5160001dc03804d130000000002c8e4800000076873e48000000000afb320000320381ed8300001c0161b3c180000000e0bc6480000003ac3bb2400003c01c0b14300000001c2d5c90000000cf00e628000274078085160000000385c19200000001c1324d00000004c103b880000443a40a5160000000005cf9900001903301c4580e0088130148300000002747ad540000000382498a00001c0162074580700e008814a1000003850809a260000385021e78300001c0161a545800075808814a2c00085408c0985600000013a042aa00021502300e518000000118a9c680000640709eb0600000029a0398a0000000e9034c900000e01301a44c00044c07001b0600042403c0428b0000000231608d00000007581a648000000acc3a7140001d620004d0b0000eb00e100c180004e875811a2c0000008548519400000000052fe10000002120215500012600700e44c0000383cc3a70601c0381e604d040000000eb287c50000000001606640700dc0980d2080000001da3af9200000019601cc5000075807079e0c0000640702cf0600013a038130c300009001c0e749800003074814a4c00006420c0711603800c04c0521400000024a01cc500000e0a381342c000000070953240000001d64e18a00001e00e037a180000000e0a06280003ac0180a5260000000005439900000001c1b3c900000000e016628000000750072340000404940388b0000001b701cc900010907588022c0002600583a7060002b81d204d1300001c120006c180000000e0cde280000940643a51603813002c04d040000002a50268d00000000e1496480000709d839f0600004c2a60691302501901c0260601280c80700e210000000a4c9df1400000003840e9a0000eb098016c180000007780e6280000647f4071160000323b4039830000250190eb4580007593a814a4c000000070695340000005f8046aa00009d01c006c180000000e17564800006416c0711600002c1d20528b01c0160260290600000004e840aa80380700580a50813a03813002c840000eb0160294580001007780e22c000274070019460000381aa0528b0000001450294d000000146014a68000000a340a5340000002845379200000001c144c500000010a80e2680002740180698600013a1360348b00002801c11445800000154813468000000070a43240000002840699200001c029114458000000118b1c68000854070419160001ce1d204d1300000029a026a500000000e180648000000070abf2400013a01c04c6300000001c1e5c500000e00b0d160c0000702e801b0600000056c02d8a0000eb0e70268980005e80700e44c00000044c0731400006e55204d0b00001c13301645800003008874e0c000000c0c0731403800c02204d0400000001c19dc500000018c00e6480000002747199400000003827f8a0000eb006011c180001000c914a2c0000002603a72400013a0381348b00001c0980268980000000014e66400008044c0711600000042a1d68a000000006207710000000768ed64800000026c81d5400013a0380448b0000000eb098c900017e00e13b22c0000642400711600013a4101348b00009d01c2f04580000000e0b26480000000709a7140000385c61cf830000000e90294d01400c88980e0300000700980a43600000004c4ef1a00000e01c0294980000e0d900b60c0000000389df2400003228a04d0b00009d01c098498000000001556640000005809de340000001d60529a0000eb275011c180000004c874e280002740980e09600003813204d0b, 0x208098c900000e0c982c60c0000000700a5340000000004ef9900001c275011c180000000c8a2e280000002745ad540000003ae1d39200001c1d70268980000013080e6480000002740e19400003820c0528b000000106277c500000000e179648000000070267140001de1dc0398300006301c02949800000104014a6800000008481d540000001d63af920000e70261538980000e0a001a60c0000009b005b140000000384dd8a0000002082f2c900000010404ce2800000007099b240500320381ce8400001c0370294580c80e073814a100000000705db1400004a0320f28b0000000e90f6c900000000e1196280000700983da260000003400398a00000001c18dc500000000e139e280000003ac3db2400000055004d1a00001c2df016c1800000075989e280000003b0573240000000384c78a0000002fc0eb4d00000000e0c9e48000000854085540000324b6039830000000162c6c500004e80e00da2c3b406407001908000000038257920000000192ffc500004e80e04c20c000000274409940000320386238300000027a0e9c90000000f980e2680000709e809a2600055006e04d0b00009d01c021458000000758364680000003ac9eb2400013a04600ca301c00602902c420000000a9814a680008543ac08d1600003802c00d8300009d02701c4580000000c874e2800006407009a1600013a0381ce8b00001900e01cc18000001090813280000002747c9940003b40381d5130000001600294d00000e080073e0c0000000643af1400041002c00d830000001e00e7c900004b80e073a4c00016c070451160000400321d28b0000000b30e9c900000e079873e0c000000070b0f1404003203804c0c00001c0b30268981000c80700e210000064274071160000000385238a0000200190eb45800000075859e480000641f40711600003802c4eb8300000001c011c5000000000136664000000b080471400003825c0528b00001c006058c1800076873814a4c000000000be1d200013a0380288b00000009d1c75500003180e008e0c0000008200471400000000057f9900005b01c0e7c180000000e10be280000a07680722600013a130042a300001c0850e7c180000000e16fe4800027408c2691600000003841d8a00000009d0d66500000000e09ce280003ac9d801b0600000013a19ce200000009d25c650000000001636640000007f43a5340000003b41d3920001fd01c0260d8000ed00e01344c0007f4038071260000000382838a0000000002fa7480000c8130a9c2c0000000708b71400000038a0389a01c0260340290a0000000fe875a680000003ac76b2400001c0384df8300000009d20b7100000004e849b28000000518515340000005460389a0000000eb26fc500004e80e07422c00000007001b240000000384419200000001c305c900007593b13ae0c00007041801b0600000041000d9200000000028ecc8000000088a9e28000000070acb240000000385949a00000009d1f17100000e07987b60c00007055009a2600000056a1d39200000001c18fc900000016004ce280003b4064071160000002c00238a00001c037006c180004e81180f22c0009280700a5160000000322858a00001c2540294980000700e0cfe0c0000000709d72400000013a1cee20000000002cccc80004e80e00d22c0000706cc0a52600000013a62cca00000001c2bac500000004e811aa80000700a40b11600000003802d8a00000001c1ee4d00000000e09c62800000007087b2400000001c3416200021202301e4580000000e109e28000000274829940000000323c18a000000292277c900000c92180e60c0003b439c0470605003204601c2400001909701c4580001407780e22c00018c07005b0600000041002d8a0000ef01c0294580013280700e60c000000a8c54d3400028c03804c1b0000000900e94d0000000030a9e480002740700190600012003804c1b00009000e01c49800000109011aa8000000070ba72400003813234a8b0000000900eb4d00000000e103e2800000027413d940000002c000d9200001c2dd0e7c180000000e0a8e4800003851409a2600000053c04d2a00000014301c4d00000000e02c6280000000705f7140000005840b18a000000279275c900e00881301a410000000070bb93400000003840eaa0000000002d8cc80004e80e04e22c0000003aca0314000038520052930000002760e9c500000e13b01342c00000006881d9400001c0384ed8300001901c0cec180000015681346800000039c6cf240000001d64ed8a00000021501cc500000c80e0ae60c000000000ad3320000005c40399200009d01c00a4580000000b0a9e280000002743d9c40000005021d39200001c2810268980001408980e22c000360038072260000002c41cf920000001602bac500008980e014a2c0000007100723400000042a038aa0000000eb281c900000000017b3a400000058005b140000000386118a00000000001ccc80000e12a008e0c0002740180854600000042a034ca, 0xe01c0268980007700e00b60c0005700443a7060001da0321cec30000190e9161458000000758134680003ac40001b060000004ee0529a0000000eb00ec900004e80e073a8c0000003ac582340000005621d3920000001c101c8d00000e09f87b60c0003ac41809a1600013a0200388b0000eb00e106c180000e04c814a2c00000007059b140000000006039900000009d0e94d00004e80e01306c0000dc3a409a1600013a01c0389300000001c128c500000000e092e2800050805809a1601c03806e04d0400000001c234c900000017580e6480000002743ad3400000002c5e78a00024701901c4580004e81180d22c0003ac0dc09a160000381741cf8300000001c25ec500007588013ae0c0007ec0380722600003802c0698300000009d1b27100007680e08a22c000000c5c073240000000385c78a0000001631088d000073808874e0c0000704ac0a526000000000529a901c0e701102682000000109075a680000003ac8431404a03203800c8400009d01c01d458000a18a101306c0003ac39c047060000383fc02d830000002fc0ebc50000070130a9c4c000bf03ac0791600041e01c039830000000eb286c500000000017bba40000000707331400000013a16caa0000280190e94580000700e13f60c0a00640700981803802c00c052840000190e90294581400c80700e210000070ab009a2603203804c0520c01900e01c029420000000f3073e4800000008c81d5403203804c0780c0000280190eb4580000017e075aa8000000070ac32400000054e04d1a0000190eb0294580000007700e6480009e40643ad160002140321d68b0001040190eb4580000e04c008e0c00085408c0791600002c2b81d38300001c2910294580004e80301318c0000700440a5160000000224ef8a00009d09b0261580004e80704da8c00000050809a3400054e06e04d0b00000026c0294d0000000070a16480000000708871400000042a046aa00001901c02f45800000000179e640003b409c39d2600013a0381cec300000001c134c500000000e01a648000274038071160000002001d38a00000009d1ea7100000e08001342c0000380704030600013a0460388b0000002430e9c90000000f001346800000025c3a53400048603804d13000142037026858000000070f064800025c070098360000001d62018a0000002cf006c900010104e80e22c000000070acf1400012e01c038930000002de01c8d00000017a80e628000000a1c073140000001e61d38a0000000eb243c900000004b875a680000703cc09a1600000013a100ca00000e01c0f3c180007680c873a4c0000000707fb2400000013258d8a00001c037034c1800000075879e280000000706db240000001d65a19200001c193011c180000b073874e0c07005839c09a0800013a0383f48b00000027001cc500000e003014a4c0003ac05839f060000000383a58a000000006277c900004e84d01312c00000007051f140000000b61d38a00009d00e09a6180000015201346800007035439f060000b603804d0b00005b00e01cc1800000042874e2800007021409a1600003800c1338300000e01c085c180000002d875e280000000706d72400000051c0529a00014514402685800000075842e280000940648e91613a03802c1ce8400000001c1a84d00010900e08022c0000641d8071160000381ce229830000000ce0e9c900000e06701344c00027408c2614600001c0380691300000015c0e9c900000e04c00b60c0000003ac9ff1400000000054b9900001c15c0268980000007586764800000054c0d32400004a0320388b00001c2750294980000013a93be48000000000ba3320000001d62b9920000002fc0eb6500010404c00b60c0000000705c7140000323b80388b00001c0160294580000e09c014a2c0000000589df140000000384599200000009d25b7100000000015c6640000009b00471400003802c5e583000208016029458000001558134680000000704db1400013a0380308b00009d01e0262580004e80f00730c000820058bcb060000001d66219200000e01c30fc180000c803074e0c000000000aa73203203800c04d0400001901c02c45800000075987e2800000039c3a72400000003840e8a00000001c268c500000000014d724000000070c132400000013a04c6a00001c0e70268980000004e8462a8000000274039c40000321d600d8300000001c19cc50000000001456640000701600a5160000001d61cf9200000001c20cc500007680c873a2c0008480780989600013a03840a8b00021201e00e6180000004e821aa80002740680851600000061a1d78a0000000372a9c50000000c580e26800027407039d2600003800c0238300000001c17bc900e01b873813410000000848098d40000004d800d9200000021200e710000f980e00b22c000000070a3d340001d64ec0528b0000b801901c45800000000167e64000000854071140000321d64eb8300000001c098c900004e86080e22c0000007a4071340000005b40391a, 0x1da1de0388b00000001c0f6c900017e07580e22c000000070c4f140000320380628b0002db01c0e74980000004e8ffb28000000000aa3320000005f80389a00009001c0114580004e80e035a2c000000000b73320000000386159200000001e1538d00000e01489422c0000004803a71400003824004d0b0000000ec1b3c900000700e09060c00051404409a160003fa03802c8b0001da01c016c1800000075890628000000078582340000001da4eb9200009d01c00d4580000004e874e280000003acbef1400013a03804d0b00000001c27ac900004e80700e60c000000aa00df1400042a0460388b00001c2ec016c180000004e875e280002743ac079160000001d66298a00009d01c120458000001500134680000940704511600000013a1d2aa00000001901cc500004e80e0130ac0000002749755400013a01c038a300000009d0eb5500000c83180e60c0000000648231400013a03404c4b00009d00e01a6180001180702c48c000070a04047060000005f81d68a00009d0260343180007688980e22c00027407002d1600012003800c930000002120ebc500010907580f22c00008006407116000000038167920000000ba0e9c500000e05d01342c0000380702eb0600000059c00d920001450060268980000c80e08ca2c0000800641c9160000001d61758a0000ee01c02949800000109075aa8000000070b532400003802c0b10b0000000eb13cc500010a81190a22c0000443a409a1600001c0221d3830000001a601cc500700e0088134100000709d801b060001d602204d0b0000eb00e011c18000a101301486c00092807039f0600000013a08aaa00001c2f4016c18000000131039a80000007f4071340000003b40399200000001c1aa4d000000007103b88000240070059160000000005a599000000019153c500000e0a501344c0000704d00a5160000380680529300000001c26fc500000e07381660c0000000708371400028a02c04d0b00000001c2ecc900000000c8b0628000000aec3a53400000013a09aca00000000029dcc80000e13b13ae0c000000070777140001d62000528b00002300e0379180000018100e6480003bc07039f0601c0381e60528400000030901cc500007684e80e22c0700dc52809a0800000058202d8a00000009d0d06500000010a8131a8000070098a622600000042a01ce20000060e90268980000000e0aa648000000000b27c200000013a400aa00014529f0268980000015a80e6480003ac01809a260001da0321cf8300000001c267c500000000e0cfe280000002743a59400003806e02d0b00009d01c0262580000e14080b60c0002740380718600000013a1d6ca00000001c2bcc500007680c873a8c000000070a27240002b81d20529300000009d0f06500007700e008e0c0702600580a5080001d64ea04d1300000026c0eec9000000075949e280000009940731403203804c0690400000001e2f96500000700e13a60c0000000707d53400002c1d204d0b00000e0160e9c1800000109075b28000000070bd32400000028c0389a00e01c0160268200000007593a628000000240071340002260381cf830000eb0160268580007580700b60c0000003543a71400028402204d0b00001c0d50268580000000017cba40000380703570600000000059d9900009d01c201458000000a28134680000000385172400000000053da90000261532988980000007586ae28000000bf00799400013a13004c6300009d01c0124580004e80b074a2c0000002746915400003826c0528b09d01c0160260600000e00881a60c274038070059080000001d22298a00000001c280c500000e01308a42c00027407003d1600001c0382298300009d0eb0164580000000e117e480000003ac45314000000000583990000000002fc7480000000e13b62800039c3a40a52600000056a2c19200001901c254c1800000000156e6407039c0980a42800028a06e04d0b00000028a0294d000075873814a4c0000008209db14000032038367830001421410268580000000f0bd468000000274825540000000385039200000001c23ec500000007389be4800000007090b1400013a04c0742b00009d0210424580e003008814a1000050801809a260000000383358a00001c1200e7c18000000e100e26800085408c0194600000013a344e200001c0980294980000014c81358800027407039f0600000000054d990000002d301cc90000000748134680000640701411600001c5100398300001c098099c1800000007074e480000003ac54e340000001d662592]
  | 6 => [0x1a3ec80006c0075c800003820764000032127ca00001c11bcd000089814ba8000274269940000003897900001e106e500c80e07462c0000183a76400013a039ca01c02902a4d80002d80e62800008c3db64000000357b90000ed0e7cd00e0030134cc00007818fa40000422059a00001c085c500007780e668000000003f00001d600db2000045011d50000ff80b7280700581af1600c03404d5301c0120294d80e005804e4c00000041bd200013a038ea00023301ccd00000f01bf280784000871600003819d92000000063f880e00580364c0006c401b6403801e0529b00001701ccd00005c00e668000070573241d603c4eb930000991a4d5000026808f2806408c07b1600000039d7901c0720e7c98000118364e800007076f3403802c01b8b000000236ec80e075073e4c0000000dfd2000200043aa00001c070cd00000c873f88000000993d20000380c99a01c0260348d8000000bbf6400007046b3400012e042ba00001c080cd00007593aec83ac07805b161da0380238b01901c01ac580000e05d7280000005ffb20001a0023ca000019023d5000079810ea80000701df340320380309b0000160e9d50000000d0fa407005809a5604c0740523b00e01c016d18000000f27640841080a53600013a131e20000eb016d504e80e00b62c0000784233400013a03cca0001200297500f00e07546c00000069fb20000221d3ca01601a026a580000e06aea803805806b8603802204d4b000045006d90000000a2ee40005c80873401c038023c3020019023558fe80e07426c0000883a73402c04c069630000230b3d900e00b005e2c07008809a360002260399a00e01c022c980002d810ea806407001b060001d6023ca00005101ccd00001404eba80a007039f2600010a043aa0000d501ae500004e814ba807039c0a7260001d60459a09d01c016558000030167880000941e734000000211b900000009d7480000e073e48000070a13340000382039a00001c114d500004c8d178807018401b260000384a99a00001904fe500006b010e6800013401ba4000000437b900001c0b6cd000007031dc80004184235400035c00db20000f0011e500013500f7282740580699600042403cca0000ce021d900004e809ba807004c39f26000034229ca01c0e70295980701301c54c0000706cf3400013a04cea01c0e7026c98000000ba7640003bc01bc41da03800d9300007b01ccd00800e014a6c00000053be20000003ffd90000d0006e900000e035e680000009abd2000000424e90000bd01ccd000049810e689280703b31607a03804d1b00016201ccd00000e0176680700181832600008a02daa00000025ff880000e0ec668000000617b20460340529b00000012ef480005d014ba80003b809ae40320380158b0000060e9e900e00301354c000070037340380240238b0000190f6f100000f074e680003dc073340000460859a15001c0268d8000000bc7c407807009a3604a032016ab01e00e01cc980000e02b66807003c047160001d600dd200000019ef4800138811e680003ac07b3400020427b9a00004d016e500000012cf64000070483340000381bd9a00001c0e5cd0000000993e40000003a7720000381f59a0000190337500f01301a54c00007075f2402204c0526b00001c0269d00000012eee4000000493d200002c40eea00e0110297180000700e6c8064018087460000401d39a0000f0006e901000e01346c0800380732600002c34aea01c01d0294d86680c80e62c3b407005b16000032179aa0000000ebdc800073810ec800007038b3400013a0399a0000d0016e500000a874e680000803af3400003404d5a00007d01ccd00e00a81346c000070443340380f21cf9300008c01acd0000000a6fa400003806ba40000e404d3a00e01c015c98000070396c80000980d2e40001d620daa00001c00bcd00010000b6a80000006c77200022600de201102603a9580007580ae680002d80a5740001d64ebd2, 0x24a01ce500e013014c6c000274051d40380281cf9300000016adc80700e014e4c000070953a40000c6023e200001c0268d00000700e64800000058fb203804c0791b000000217f4800014075e680703b005b1600008a0399a01701c011c5800075814e683ac0780a53613a02c042ab00001c086cd00013c875e680000003af320002141d79a0001040ebcd00000e020e6800000049f7200003c4239a000021114d50000ab0134e800000083bd203804c2a71b0000130e9cd00000e0d9f4800052009ab40000b6047aa01c0130268d800074814ae800026805b94000000273e900e01c013c980000e0167280700980a4760001d204d9a000023085d500700e014acc000070093340001d620d8a00e01c026c9800075809e680005803a7340381ce3af930000eb0295d00000c81c728064070447160000461ad9a0000eb026cd00004e80e2680000008477204a03802d8b01a0260292d8000000a0fa400007801ba403806e04d0b00e01a0296980000f04de680000008b7d200000038af901a04c0268d8000000c06e400008c33b6401c034099930260340293980e005814a6c0003bc0739400001c4dfe2000042026ad00000702174800007878f3400003805f9a0001ab006d900e074073e4c0000704835400000000df1000000220f880000004dee40680980ea36000000449b900001c08bcd0000000eaf6400008c24f3401c0385039302603a034998000000c26e40004b40a5740000003c7b9000106006f100004d8836a807808409a36000240035ca01e00e021c980004e80e6a8000044423540381ce0238300001c069cd00b80e00364c0000789d7a40320380378b01c016094c580007987b78800055009ae4000032205ca00000018ff880004084066800027406b940001da032ea0f800e01cc980001b80378800008409a7400004c2a71a00000e021d900000e052e680780a40b19603800c0c99300006301ccd0000070cff880000009d7e200003c02dca00014503acd000022814ae800005868f940320380438b02801901c4580000e06d6680007800733403204600da301901c0294580009c8846a8000274069d40381ce0359300001c03fcd00c81380e62c0000007c3720000461cfb200002902c7500c80e073e2c0000703b33400000002de90000001ee7c80000009c7a400000087be200013a042ba0eb0230268d80008980e7280001340a5b41d604601d930370210269592180e07564c0000702eb54000000427e90001490269d0000b9810ae800000026bb203801a0238b00001909775000014077ba800018c05bc40000ec0399a0000001cddc800077814ba807004415b1602e03802d8b00026500ef100000e02966800062406b941da0380529b0000ba01ae501000e07626c3ac0780471600028c04c7a00001c07ecd000068014b680000184236400013a00ce20000900263d00004e84daa80000781639400004a0399a00009008c5d0000480073c800000050b320000381b79a0000110e9d500004c8d2ba807004409a5600000040fe900e01c011d18000000a8fc40003ac04754000000286f901c0061b3c980000603ce68000770073340001d2052da01901c014c580000002c7a40000005f7d202203404d4b01c0260292d8000a101366803804406b8601c038052d3000000222dc80001081c66800008c13f3402204c0696301c00b011c580000e08062800000078bb20001d6052da0000001e0cc80012180e64800006435b9400013a138ea00009701c4d00012500e6680000702d7340000002cbd90000190cef100000c92e7280a0064085560000381e78a01c02603a8d80005b00d66800007025334032042052ab000000228dc80000f04456800007813eb40001e0052da000000215f48ed00e073e4c07003401b26000288075aa00009d00a7500e005073e4c000070483940000380599a000016108d500e00b073e0c00000007bb20000382bd9a00024c01ccd000014089ba800020409a741d603c00d93, 0xeb01acd07580e13ae4c3b40640713600000027dd900001e098e900c81180e62c08c41809a56000000305d900000018b7c81180708368c0700583a71603404c06953000006011f100004d808ea80000005efe203803e00d93000079016e500003a00e6680007cc059d4000174043aa03714b026a58000000b76e407003001b26000170032ea0000002157487580e00b62c000064203940004ae0399a0000060e9c900000e07ae6800027408d740380520589b000000098f880e00301344c000000853b21820381cf930230370269580000f014b680000701ff3400003802d9a0000001e97c80000f02666800053c09a740001d600d920000001f4ec80010a08372800013c09ab40000381439a00000e04fe904d00b00370c0000782679413613402d8b00001c108cd0000000a9f6404408409a5600013a038ca000208016cd007008810e8c00064c163c403804800d930000991a3e500012500e6a8000070023340000380e79a0000000297c80000e12a6c80700d409a3600003c0759a00000004cdc80000e04fe68000000987e20000002c1d91420260388d80000e003e680004180a5d4000000133e909701c0144d8000778777880000706cf640000c6052f200000016cec80013580f6680000700b35400008a0359a01701c0294d80e076008e2c0000006ff72000280069e200000003adc80000e0aee680003ac9d72403803e02d8b000023038cd0000001377a400008ca1b5400003809b9a0000001c3ec80000e02c66807003005b160000004cdf100009b006d900c8108232ac0000283a734000034059ca0000370297500004d008f280000583a7140004920399a01c00a0268d8000000bb7a403807002b260000381599a000000232f480e00b01342c0000009af720000380ab9a00e01c016c180001307b5c800007014334000000341e90000ef01cd500e00882962c000000637d20000004e7e9000195058d50000758056680a006408d560001d602d8a0000eb105cd00000f01c56800007034334032046052ab0000ed0e7e900000e004e680003a45873404a0380238b10a0190235580000e06ae2800007001b3400000028b9900000025adc80007780d72800000098fd200006e075aa01c024016c58000000c9fc40003ac9db340000324b7e200009d01b7500004b849b6807006c39f26000000257f100009d098710030108134cc0004740733403804c06d1b0001e0081cd04e80e00b22c18c07001b260000002dbb90000bc0269d00f00b00370c0000703a73400001c179b201e09b016c580000e08a6280003c03bba40320380318b01901e026a580000003cf6406407803b8600028a04d9a0000001f37c8000118816680003ac0733400013a042ea01c0e7021c980012380e6680000005fbb20000380cd9a0000001bddc80301481638c0004200a5740381ce0529300001c283cd00e07600364c0003a83a73400002c00de200009d0277501380e073e4c0000005a7b200013602daa01c026034a980e07501346c0380703ab260000384eb9a000019026b501180f08062c0000642335400003201de20000f001ccd00007587566800007041b3400013400dd200009b09acd0000000caee400062806b34000032453aa00005b1147500000c821ea80002000873400003c023ca00002303a9d00c80d010e2c00007020b34000046201aa00011301cd501280e00364c080064098d600016604d7202001900e7180000e01be6805808409a5600012e046ba00001909d7500c80e073e4c038058087460000381919a000045171d500006c00e6680000702b73403805205c9b00001907d7506480e12a64c000000047d20000461e7aa00001c08fcd00008980d7280003c409a7400003803f9a0000f100ed900000e142e680004b80a5d40001d22bf9a0000280e9cd00006a810ea8000018163c4000000319b900001c00ccd01400e01346c0700340a5360321820398b0000e9029cd01400700e64c0000005eb720000001d399, 0x1c00c0294d80000c817ba807840009a9603804204d1b01c007011c58000da00e6680780384038601c0380439300001c048cd00008409d66800007041b540000380d19a0000e90294d0118030134cc00007038f34000000035d901c0260290d80000e00ae6800018c07364000000411b9000175021cd00000e13af480000001cb7201c038052930000270e9cd000075810e6800007046734000000269e902701c0268d80000001a7c400039c3a73401c04e0399300001c1d9cd00000f143f2832407005b160000400e59a00001103ad500e07381346c0003ac0a5340000ca0399a01c008007c980004e8073a800000074fb201c0381cf930000001d6ec800093814ae8000000903b200020c035ca01e00e0f3e1800075813e680700441631600020004d6a00006301ae904d00b014b2c000038403c400013a046ea02301c0e7c9800075873e680700a40b19600003806faa01901c0e7d180e012014a6c0003c00873400003802dca00001c04acd00e02a808e2c00025c098f400040413aea00009700e79000000143fa40002f02eb540320200398b02801c120c580000e036e6800026c263640001e604d6a00010301ccd00001b80d7280000383cfc403c00c052d301c009011c580e00b00364c0000007fbe200000039fb900001c120c500000c874e6800082005b9403203804d1b000037034f100e003008e2c0640380732600000036df1000113021d500007e80e66800064c047c403805e0529b0000190ebcd00001184066806408c06b16000000473d9000000270f480004e80e62807002001b260000381319a000006029790000000e97a400008c9d354000000461b901c01608dc580004d814ae80700443a7160000281d39a00000604cd90000000a3fa48480784019603802804d1b0230160269580003c808f2800000086bb201c0380299302300e016d180002d8135a800016c03bc403800e00d93000085026b507580e008e2c000018267c400001c10be20000eb014cd00004d84cea80000006d7e203c13002dc300001c058e5000075865e6800060805b9404a03203ccb00006c01ccd0000000a9ee4000274071540000461abaa0000d6026ad00000e008e6800003835ba4000000350f900000603ad900000e01f6680003043b334000424200ea0000190767500000e1236680000703d3340002c8043b20000ce026b90000000be6e40000380d2e40000342119a01901c01dc580004e80d3280840980a4760000002c1b9000195011d5007010814acc0009b03c33413a04602cab000098016f10000f300e668000094065d4000046229aa01e0160296580000e0656680003ac9db94000134131d201c009006c980000e016e680000642db540000381758a000093026ad0000000b8fa400003824fa40001d01d39a00001c107cd00e07401346c0703b00a53603801002d8b01c0b301dc980700e07464c0000008ebb200002c052ea0001380297500006480e6680000581335401c0381ed9309001c0124d8000001167c407007c047160001d61d19a000120021d500e003074e4c0000004a7720380180238b01c016007c580004d014b680003b439f640000f200dd20000110e9c500005b059ec8000000073b203802204d0b00e01c011c180000009b7a40000007877200013a030ea01c0180e7c987580e00364c0000580eb5400013a043aa00009a099e5000075808e280009e00733404a0380529b0ed02701c4d80000e08372807002001f1613602c00da300006301ce900000010476400040040b9403200c04d6302301e0268d8000748ade680000640b1d404603c01d9301c024011c5800000103ba42a4038073260000004d1e90000e7026b90000a5813568000000673d228c04c0743b00001a0e9cd00002c014ba807005802716000000419e900001c08dcd00f003008f0c0000700df9403803404d1b01901c0e7e180700e00d64c07005801b1600013a40aea0000230269d00e01301a4cc00008c03b6403201c0398b, 0x1c04ccd04e80b0131ac0000440d3c413a01c02ce300001c10fcd0000001407a430c0380732600004c2296a00018c01acd00004e807ba807003c39f2600001c229e200009d021550000bd00d66800071805b9400009e3159a00001c099e5000075861e680000008bfe203813402d8b02502701c4d80000013b7a40700980d2260004880399a00001e081cd00000e01d6680000641175403804402d8b00001c245cd0000dd0036c80000845d33441013402d8b01e01c006c980800e007a6c0a007803aa604604c0523b02300e02959800000140fc40000008fbd2000000103b9000000242f487680e13d64c07026005b2600003209bca22e00e01cc981280c80e26c0003b8073340003000359a0060110297180b01301c52c00007001b6400045c1d79a00000019af481000e00364c0000603a73400003c27b9a0000001c27c80e00c01346c0380700632603c01c04d531b401c006c987680c80e62c0002600a5e400000c035d201c015006c980000c86872800026c06b340000e400db20000eb018cd0000118906a80700580a5360004940398a00001c254c900009a80e668000068613340ca03800d9300001905075000007144788000260267c400000027bb900008c0269d0000070135c80700582671600001c119b20ed01901c5580007700b7880000706cf2400013a047aa01c02902cc580e00b00370c0700200a53603813602d8b0000190e9e500000e0166280000709d76403203804d4b01e01c016c5800026014ae80800640259603201c039c300001c034cd0a181301c16c000000706f200008604d3a00013f0f6f1000007021ec806808409a360001e21dfaa0000190ebe500e003814a6c0000006a77201c0340439300009d0107500800e073e4c0002640a5d40000002cde90210260349990404d80b62c0700a40b15600003810f9a00009d0263d00000e02d66800007005b5400013a01cf2000000128f48000000937640003bc07314000074052ba0c901c011c5800000092fa40380dc09ac6000000469f10000001acec81000e00b62c00011410b3400000038dd90000190f0e500000e13de680680a40b19601c0381e78b00001c09acd000060874e6800005806b9403802a02d8b000208016d506080e01346c0001c805b54000038023ca00000025ef480706080e64c0000580d3c40000381499a00000026cec80000e011668000728073340001d61839a01c0090294d80001185d6a800082026b3403800c0239301c0060294d80000009d7640003ac427340000380639a0000451089d000095814bc80000007037200003817d9a09b098016d1800078878668094064019c600013a03aea01c0e90294d80e00e873e4c000070163540320380258b000026038ad0000ff00b7880000380e3a40000381999a0000790296d0118088134ac08c038047460001921d19a01901c00fc587580f13b62c00083c03bc41d60380529b0000eb277cd00000f07774800016006b940002fa035ca0000001ccf48000108166a80005703a73400001c4fde20280190263580e04c00b62c0580180a5c613602c052ab02801900e7186480e00364c00013c6279400003826f9a00003d01ccd00c8130149ac0001340873403201c052e300001c091cd00c81301e1ac00044c073140001d64edaa00001c099cd0000000df7640dc0980e2960000001ddf100001c0c2cd00004c008f880000006eb7200003800dd201901c114c580000e04de680003bc087540002a00399a01e0110296580e00b008e2c000078073340004ac0399a0000d0021cd00c81301d4ac00006c3a7340000381639a01c01b0268d80c81082162c03807006f2600004c2055a02802701c8d80010404de6800003840ba40001ac1abca0000e601ccd00012900e6680000781cb340001d60379a01c008011c580000f01a7480000440a5d4000000039b900001c0d7cd0000088266a807007c0a5360000400399a0000210e9cd04d04c00b70c000000887d21da032038cb, 0x260380292d800075873ec80000009837202001c03993000019063f10000758807280000403af340001e203d9a01901701cc58000f580b6a8000204047540001d64ed8a00009d00b7500e073805e4c000240019e403800c0c59302102902c5580001000cba80380703cf86000000167f1000016021d501180d01346c0002880733403805226e9b02300e01ac980e003008e8c000000867b204c0740711b0000ba026b500000705d78808c0980d266000032232ea0000000f1dc87581193ae4c00026808734000316034da0000ee0297900000e0afe680000a00733400c022035c301c0060296980000e04c6c80005ec06ba400043a0399a00001c029cd00000e01966800053009a7403c0380529b00001c11fcd00000b02c5a800034033ba400003c4ef9a00027901ccd00000000e664000428073340000382479a00010401ccd0000a901356800034c073340000380799a00001c0f2cd00000009dee43ac08c05b16000130035d20000001a6f480700881358c00000055b7200003820d8a00001c153cd00000e874e68000000523b20000c603992000000208cc80000e009e6807007409a3601c03803b930000fe01ccd00000e014ae80000009df7200003c4dfca00001c026cd0000000c3f6400007019f340400380529b01911301cc580007580ee68000160087540002c00399a00015c0e9e90000000febe400000076be2000000354f901c098016e181b8a60134ac000240059d4000038133aa00001a0296d01280c80e32c0002d809a7400003806f8a01c0150294d81180e07546c0000702ab34000032211aa0000720295d00000705b6c806407039f060320385098b00001a04ccd0000a50135c800020401b64000268052ea00000024dec80001a014bc800007024b340000004dfe901c01105ac5800000106fa400000010bb2000132035ca02301700e998000b2810e680000009b7b20000380619a000000271ec80e01b81362c0700580a596000046059aa0000001ddf48000000e86e40000680eb340000385039a00003a034d900e011008e2c00008c1373401c1e6052e300001e021cd07680e073e4c0007ec073340000380f99a00025c113e501b8a501358c07039c7272600003822f9a0000001ebdc800011877ea805c07005a360000002a9f101c08500fc580005580e6680003e0073340000461a19a0000250d6cd000000010ee400000054f3200013a0388a01901c00dc580881301c52c00000099fd200000033fe90000e70e9e900001b80b5a80000701e7340381ce04d53000081016d501280c8892ac0004180875400001c1d39a0190eb01ec580000e02be68000000583320000c6043b200e01c0268d800075873f48000000623b20000002b5b90000230e9cd00e008814a6c00009854f340000384399a01c016006d1800000112ee408c07009a360000321d3aa02300e01cc980007580766806407009a560000324bbaa0001ac006e900c80700e68c0000704733400042a046ba0000eb023cd0000000967640000dc0875400012003cda0000190ebd506e80700e64c0003b8047c413002c052e301600601ae18000000a4ee426c05806b1600010004d5a01c006011e180009e081728000038203a403203404d4b01901c110c590a8118832ac0003ac3773403201c035c301e01c011c587581188362c07008801b260000004cbe9019026034b180c80e005e2c0000389d3c40000003eaf901c02d0294d8000118786685040980e2960000382259a00001c04ecd0000000a33e403805809ac6000038131d20000ed0e7c90000000483e400007018b340001d62019a00010e01ccd06480e014a6c000070047540001aa04d6a00000026cdc80000706af880800700471600013a402ea000023113d500700e079e4c0004a40a57400c04c0715300001e276e500000880d7280000700a5b400013a024ea01c0120e7c98000000c3764070054047160000004efd90000250e7d9000039008ea80004d80a5d40000380d59a, 0x1c0f6cd0000d80037483ac08c0a536000258052da0000f1011d50000000c97640000388dfa40000380f59a00009d0947500007587fe68000264162d400017800db20000ee01cd90000778135a80003b43a7340001de01de202801c011c58000228b9ae83b407009a360000380bf9a0000001c87c80c80f00370c3b40380732603802c1398b01c011029c58000680135680006e401ba40000380238a00000e0d0e900000f073f480003b43af340000004d99900001c075cd0000000f8fc40003b806ba400042a047aa00000021ff480e07500364c0009f0073340380260238b00001c04bcd00000c80378807002805b1600004603d9a00001909bd500e008814aac0003ac40b340001520399a00001c15bcd00e00881362c0000583dbc40001d204d5a0001420269d000007074f480000709eb340000001cff10000230889d00700e01354c00000052fb20002300399a0000200e7e901180f08362c0000008af720003c001b9a000079021cd0000a20135a80005180e9740001d604d5a01101a0296580000e00d6680003ac03ba40004b6227e201101a04cc587580f08062c00000008f720000861d39a00001c034d901000c80338c00004410b9400013a02eea01701c0e7c9800014089da8058018087460002d20439a00001c24bcd0000118836a80001c806b3403204204d2b0000f0026ad00c807010e8c00000082bb20001e001dd20000bc016d500000d01a74800008c18f640000002f3d901c0e71dbc98000788036c80003ac4035400006e297ca00001c0dccd01400e00364c078044087160000381679a01c006029c980700e079e8c0000702ef340001640399a00001c006c9000000118fa400044c09ad441003802d8b000023037d500002c80e66800003844fc40381d402d8b00001c0b9cd00c80e07662c0002040a57400040c13aea00000014fdc80006f80e6680383cc06b8600000009fd901c013006c9800008810ea80700180a56600001c27fe200001909ae500e00301364c0000483a7340000383319a01c0120268d8000000fbf640000700d73401c038025930000231e4cd00000e090e680000004bfb200001e1d39a00025301ccd00004e889ba800000075fe203801e04d1b0ed01901c4580e02b808e2c0003ac04b3400c034052d3000142038cd00700e007e4c0002cc05bc40002c60439a00601a04cc981280c80e62c0000702733400000032fe900001c275c909a80e014a6c0003ac03f3400000c085d200001e0f6e90000000986e40000703e7340001e202daa00e0260293984d00b010e2c3ac08c047160002b81d3b20001da01ccd01400e00b62c07026005b4600013a046aa01c02902c4581280c80e2ac00007002b3403802c0538b00001c016c500000e082e680000003dbe200003823d9a00017c01acd07580e13b62c0000640c5d403c00c043930000ee01ce904c00b00d70c0940640699601c04c075330000900117500000f05e6680002741add40000384ed9a00007200acd01082101346c0000705873400041002d8a01c013016c580701082164c0000701733400003c0d95a01c016029558000148943a80004980a5b403802c04d8b000120026b50000070907883bc09c073160002aa04d5a000006021d90000000d876407076039f2600003806d9a0000cd01ccd00b00d014b2c0000002f372038022052cb00009d00d7500e006873e4c0580681331600008a2e59a0000250d57500000c80f7280000802f33400028404d5a00009d026b50000000f7ee40700880a5360000004f5f100009d00ef10000000dcf6400007025b3400002c085ca000185023cd00010a811ba8000358033340000380b18a00020801ccd00004e8903a80000701cb340001da1d99a00001c034e900000e0756680700c40a5360000dc0399a00002511475000073874ec8000000067d21d604600d9300025801ccd00e0738134cc0000703833404003203ccb00001e0b3e9000008074e680780580871602003804d1b, 0x2127c81180f008e2c000000843d200012e02cea00001c05ecd06480e07462c00039c047c40000002d7b90060210295980004d080728000240069b400028a04d3a000000158f480004e80fba807007c39f26000178052ba02801901e6580000c84c788000274031d40380181cf93000000038ec80000e088e6807004406b1600000050de900001c277cd00c80f014b2c06407005b160001ce1d39210401901e65800011808ea80000984227400013a04c6a01c0e7026898000070846c8000274039c400000041fe900001c0fbcd00004980374800007033b340003fa038da0001da01ce900012880e6680003ac39f240000381a99a00000027ef480e07400364c0003ac40734000050032ea00001c15ccd00e075014a6c0000709db540320380118b00000024eec80000c814ba807005805316000214032ea0001c7016d500000c891ba8000410065d4000032099aa0000d30197500004e8123a807009039f26000032078ea098016021d18000000dc7a40940640855600003818f9a0000b001ccd00e02f80364c0000dc0e39400029c04d7201901c007c581184d00b62c07001804706000046273aa05901c011c580002788156800035805b94000038503b20001620e9cd0000000c76e400018c6e3c40002e2043aa00001903ad500006700b7880002cc0a5e400009e023ca00001c01bcd00000a849e6800009444dd400003813192000000102ec80b010814aac08c07801b2600001a1d39a00008101acd00e0088cc62c07003409a3601c03801b930000f10295d00707b80e64c00023803ae40001d601b9a02801c0294d80000f0807280000700873403800c0359300001620bf100c80e004e2c00024c05b941d603c04d1b01c0290324d8000118036c83ac07803b260000380529a000000277cc80c80e00362c0700583a31600012e03cda00002701ccd0000748134e800011c0733400001c1d3b2000000157f880000e073e68000000907d204620c00da300e01c0269980000f079f28000070a0b340000003e5d900001c099c50000000807a400000088f720380260529b00001c27dcd0000e400b3a80640703a7160001d604d3a0000eb00ed900e005008e2c00000090fe20003280b1ca01c0260294d80c80d02832c0000641e79400000012ef90000110f6f10000a68135a803806809aa60003e202de200000b0e9cd00c87580e62c00007033f3403801604d1b02002701c4d80700e005e4c0000003cfd20000381419a01a04c0294d80000c80e6680003ac02f340000464ebb202301e016c580002d80f7280001080a5b400009e00dd201c0ec0e7c980000b073f880000782179400c022043a300019901ccd00004800e3680700a40c13600003849f9a000000172ec80005e008ea808c0a40b15603802c0358b01c03b0268d80000e1286680000700533400004602daa0000001c7dc80000002dfa40000789ff940004d80399a0000cb01ccd00000f06774800007011b340400320389b0001e0080cd00004c010ec800051409ab40000380579a000000085f480f010814a6c0000008ab7200000047bf100001c0afcd000011909ea8000000643720000461359a00000023cec80001284eba809407039f2600002c415ca000000262ec80000006b7640703a8047160000004ffe900001c0a3cd0000000ca76400000033be20000004b9d901901c01fc580000e0ebe6800050009ad4000042052ba0000450269d00c80e00662c07002801b260001d61c99a00000e045d900800e007e4c0700980e2360000380899a00000015cf880e00b00360c0000709db940000321d38a1dc01c0e7c980e01c81346c06407009a1603201c0398300001c10dcd00004c810ea80000980b2d400001c059e20000190ebc500002780b7280005b008734000000417f10000b3011f1000000049f6400008c1635403800c0b993026038034a9800026813568000038137a40000381d19a000000227dc80000e140f48000070207340320380498b, 0x9d006790000d780378800027426d740000460399a037006026b180000e068e6803808409a66000032039aa00009701575000067014bc807006005b1603c02c04d4b02001901cc580f00700b70c0003740733428a04c0751b02301c106c580000e05be6830407001b260001e21ddb2000000080ec80000c80d72800020c0733403203802b8b00009d08d7500000c8396a80000640d3c40000004e9e900009500eb900000f06af280005980875404c0520586b0000ec0e9cd00701481638c0703b009a36000282071ca00001c100cd00000b0135a80380703b326040032038ab0000ee01cc900e00d808e2c00023005b54000038167b20000930296d00000700b7880000707eb34000022205ca0000eb0eccd00e074014a6c2740780599603800c0bd9300009a026ad00000e053e6800003826ba400003c229ca02001901a6580000006afa40002cc06ba40000380939a00020409d7500000e079e6800010c05b5402c0340438b0000001deec80000301c7480700440871604600c023a30000250e9cd00000010c6e40700440a51604a03804d1b0000f101acd00004700e66800050809a3400013a02cea02500e01cc980e00b073e4c09c070047160001860399a000000114f480000e0ebf4807039c047160004d804f9a000215023550000fe80e6680000943af3405003200ce3000023098d900001190a668000274269b40002a204d72019006029718000001396e408c0780a536000164032ea0001430263d00002d80e6680000700d3240000381519a0c101c016c580000011df64000274021d40000b004d6a01c0080e7c980004b808ba800039c0a5e400001c0b1e20001b8006f100000e042e680840980e23604642820d8b00000012aec80e0ae074e4c0007f4071740003b4039b20000bc00acd00001008a3a80700680a53600013a00eea01c0e7007c98000000f63e406407004716000046052ba01c0150e8c58000758806280000703dba400013a40eea00004f18b6d00f10888062c0700980d3260000380859a01c01b006c98000b580b6a80000709573400000c205d200000025bf880011700e6686640700471601c0381e78302310602955800048009ba800008c2675400003817f9a000016038e50a201301d4ac070050047160001dc043b2000211100d50000af074e680000006b7b20000380319a00001c09ecd00000f01356807840001b8603800c0439300001c10ccd00000f04666800007803ba403800c0529300001c0bccd00004e804ba807039c0272604e03800d9300001c084cd00006b008f280000648eb940000384f5d200009d0067500e07380364c06432407316000000511e900001e043cd00000c88f3a800013c0a5b4000328023ca0000ce011f10000000135e400040001bc4000000119b900000000ef88000278266680440840a55600012e00cf200009d01e6d00e073874e4c0000640739400020c04d6a01e037026a58000070837880004bc0a5b40000f21cfd2000063026b9000000114ee400050c0e1b4000000087b90000170e9cd00007980378800000060f720000340439a01701c0268d8000ae074e4807006c05b1602e01c039930eb01c0e7c9800119875e6807026005b0600002c205ca000093011e500c80e00364c0000840d36404a0320388b0ed01c0ec4d80007580be680000008ffe20381d00238b000023079cd000098014ae8000000275f200000035fe900024301ccd00001b8135a80000380dfc4000324023ca02001901c6580000e029e680000702cfa40001200399a0000001737c80e00b010e2c000848079b40380140529b01c014006c981180b00368c0700580a5160000b600de200001e210e500006080e66800007045b340001ec052f20190230269580c81180768c09c07005b160001e20399a000085006f1007079810e8c0000943bdd40000002cfb901c0160e7c58000000ddfa40000007b7720003e402dca00009001c5d00008480e66800035801ba40000002d1b9, 0x1c15cd9000003874e680002000479413a03802c9b00002313acd00e00381346c0640700a5960002de03d9a00e01c007c980004c8135a80000784839400019c035d200001c114cd00000704cf8800000082772000086052ba01a0210294d800075803e680003a45773428004c0696300002603a9d00000e049e680001343a73400001c075b20230260388d80004a80e66800008410b3403803a02d8b00001c0e1cd0000000b7ee400027407b9404a0381d89b037026029358000000907a4080064445960000002abd900009001c4d00000e045668000000607b200013a132ea0000001a2f880005b00b6a80000243a7341820380529b01c0090268d80004e84dba803807002726000000285d90000060e9cd00000004efa4000274079d403c0381cf93000019081d500e00301346c00051409a3401c03800d9303702603a95800075804e68000000647720000461ddb200001c122cd00000e0fce6808c07001b260001d600d9a01901c006d180010900f7280000701c7340b60380238b0000001337c80000e07e6680703a409a3601c0381d39301c0d5024c580000e073ec80001e409ab400001c0f3d20000001cbdc80001004eba808007039f2600010000dd2000000170dc80000e0807280003ac3a73403200c035c300001001ccd00001c014b6800027480dd41d603804d1b0eb00e01cc980000e13b628000000783b200003c175ca00024301ce90000001097a408c0440a55600042403cea00009701c6d00007380d748000274055d403802a1cf930000720e7d90000000f3fa405801809ac613602c04d2b01c0e71d9c980704d80b68c0000703cf940000381b39a01900e026b180000f09e728000000567b20000460359a0000eb275cd0000000c4fa40000e80e334000000175e900001c281c900006a80378800008c0d36403802c1cfc300001c0a6cd00007588366800018c3dae40380300238b01e011026a58000000d97c408c41806b1603c01c023c300e01c016c580000009e7a40007a805bc40004ba227aa09d016006718000000a66e427426c0595604603802d8b01c0370268d8000000a976400016c0739400000c229e200001c089cd000048010ae800007021794000040174ea0000c10e7cd00e00d814a6c0002200733400009e0399a000011026b5000081014b6800007c3a734000118023aa00000e011f1011807079e8c07007c09a3600003c16d9a00e01c01fc9800006074e6800020005b9400003803b9a01c00c0268d80004e84c3a8038070033260001d603f9a0000e90268d00000e0636680000383a72400003819dd201901c022c5800021808ea803807009a260001d60199a00001c1d7d900880d010e2c0784000a5960380420529b0000001317c800138011ea80700587eb160000382b9d200001c054cd00001b8a66a808c0180a5660001d604d1a0000000b6dc81401380e26c0003ac03b24000000295f102701c0294d800007107788000274045d40381ce0239309a016026a580004c079f8803826805b860381ce0529b0000240e9cd00e01201346c000064119d40380a60238b00e01c024c980000e0206680004000a5d403204c0714b0000eb024cd06080e008e2c00050409ad400035a00dd201c018006c980000e07b6c807801809aa60000380f19a00003301ccd000136078e680000008e3b20001e6052ea02801901c4d81184c00b68c0000dc52bc413a13402ccb0250190235580c80e014a6c0000683dba400000046be9000006026b907581193b62c00023001b6400013604d3a00000e09bd906480e073e4c0000006f3b200001c449b20000190eef10000000f47a40003140733403203800dc3000011038e500000e0626680003c03bf940003d802cea01c0140294d81180b014aac064078073160000b6052ea000043006d900000e13d6c800007039fa400c0340439301c02b0294d800042814ba80002f006b3400001c0399a0000001d1ec8000000f57c4398064073160001ac052da, 0x9d01c5d00c80e07562c0000707e33400042c0399a00004301acd0000c180d6689600640731603806e04d2b0000160e9e500e00b01352c03807005b8600013a034da0000eb016e500e00900364c0000004b7720000380779a03701a026a580707981358c0cc0700a5360000381abca037026034b180e00780364c000000517b200000032de90000eb103cd00000f022e6803807003636000322023aa0000190b3f100000e05d66807805c03aa60001e002dca09d01c01665800027810e680000709eb24000032106ea0060260293980000e08a7280003900733400003c059ca00000024af480e073808e8c0000643c75400028e04d6a000000254f88000000a07a400024008d7400000008bb902801901cc580800e008e2c00000089b720000380719a00001e19be500c80e014e2c0000700e7340000320398a01c0e702969800008874e6800009854e74000000367f101c0110268d80700e008e4c0000000b3d200c04c075330000001d4bc80700e014a6c0000783bf940000380c39a006021042c98000000fb7640003ac0473401c0381e9930000001b7f881400c80e2ac0000e00d3a40460220358b02301c0294d800000026f6406407004f160000464ef9a000120006f10000000cdfa40000703ff341fc0320398b01901c029558000000d76e426005809ac603802c0258b01901c026c58000119406a8094064098d600002c349aa01c0ba01fc580000011bf64094064039c600000040ef902001901c4580000e059e4807005803f16050032034cb0000000eff4800040014b680000843db6400000034af90000ed01ccd00c80d014b2c00008c9db5400013a00de201901a04cc580004e84dea8000000343b20000383939a00001905b7500000c8217280003243a73402c04c0526b00e0160297186480e01346c0000008037201c1920399300001c102cd07701380e64c0003ac41f3413a13002ce300001c060cd00e00e808e2c0003ac327340000401deea0000000e9ec80006a814ba800000050b7200002c413aa00001c026ad00000e046668000038073a402003800d93000000248ec80e06701164c0780704031603203c0438b01602603a958000000baf64000000513d200000042af901c011054c5800000075f640002d80475402c0420858b00002319ad50140118074cc00025c07334000050228ea00001c043cd00001488a3a800000077f7200042a20cea0000eb278cd00007588372800008c116740003fa0389a0001da01cc90000000c56e42ac0640731604600c0359300001c100d50000000f2fa40000640875400003c227ca0000161a2f100005d0037880000003c3b20380261d18b00009d01c6d0000000f06e400090c0736400012e038ba01c037026a5800095014b6800040006b9400017a01d7202300e0269980000e079ea80000702bb3400013a135ca000000113f480004b80d3680004cc059d40000380bb9a02001902155800059810ec80000700ab3400c02204d6301c0160e7d18000000cefa40003cc06b940321d60478b01c01d006c980000009ffa404007005b160000380df9a00001c1fccd00000e069668000274269d401c0381eb93000098026b900000e0096680000583a7340000b6039aa0000001a4dc800010089ba807039c047860380300529b01e0260292d80000e05a66807005809a3603c01c052d300e01c016c980000e085e680000702175400013a044ea01c0220e7c980c80e08962c00007003f3400016c00db200e01c011c580000c8483a80003ac05b3404602c0358b00001c0d6cd00000e08ae6800016c06b940460380238b000026153ad0000000b27c4000070357340000004d3e90000080e9cd00004280d728000070303340001180279a01c0080268d81400c8899ac0000980a4f400003819db200e01c008c9800046014ae80000380a5e400036402de20000eb108cd00f01301d46c00013009a7400001c099b20eb01c0ea8d80004e84c3c80a0064071960001d60119a, 0xe02e80364c04408410b160000381ed92]
  | 7 => [0xaffc80e074e680001e7b2044035da0eb01ccd000051fe406407fd4014013f2008021dd00c8067a809408f7401400df201000ff901301c5e8000113f202c00de209b016d501c8135e806409ad403201de200010dfc803810ee8018173e403c023ca0000e8fc800040fe4064093d40001edf900007afc814008fa807001be40000bff901609cf5008814fa807807374000023e901c01fcd004810ee80001d7f20380199a006021dd000074e6407806bb4026023ea01c0268d000025fe40380732401402dea0000a9fc8088137a8080073740001d799000118fc84d00b72800006bf203802bba01c024cd01000d7682d807774034091da01501aed00f00374807005bd404602fba0000dcfc8140037c80002cff200c053f20000bbfc8000597e400001be2000137b901a04aed00002cfe40002e7f2038045da0000dffc8098037c801809be403e043ba012026bd00001afe423004b7401c025f200c021dd000090fe403c09af40ae023ea0210269d007007fc80380876404a033ea045021dd00f005768000273f2038023ba01e016e5020810ee80003e7f2048043ba01101aed01400b7a80a40b1d4000015f9016029f500e07666800005bd200020bf900011efc80004d764078073b402602dea00005cfc86480e6e805809bd41de04fea02501ccd00001b7e4000337f2000039f90220297d01000e76800025bf20000b1e902300ddd00e00af680001cbf20001d5f90310297d0000377e4000383f202004d7a01000ef900c80bfa80fc087741e004fda006062f901400f7680780a7b4000145f900001eec88200f76808c02f74000051f901e013ed000014fe40000cbf203c052fa00011ffc80e00b6e8000003f0000215f9000123fc8000827e407809bb40001a7f900003cfc812810ee80003cbf200020de901601aed00e008f6800018fe2000027f901d026bd00e0046e8038077e40001fdf901701ccd0000137e400019ff2040052fa019113f500e003ee802006bb400006fe90150297d0000557e439008f74000125f901105af500380d76806408f54000061f9037026f506480e76813406bb4044023ea01c009dd00003e7e4068143b403800dba000117fc80b80b5e802406bb410a01fea072009dd000055fe40003e3f200c035da000108dc80004eba407039f240381d3ba01900df500003cfe43ac073740000aff900e026bd00b810ee80440a5f404604d7a02300ef900008e7e437403be4032221ea01e011f50110037c806402fd405a052fa000112fc8000277e4070037340000c5f901c016ed0000877e407007f741d603d9a020011f5007079fc8070033740001d3b901c008ed00a808fa807009a7401c039b200006afc8000267e407c06bb400021ff90c300ef900600d7680003af72014013da01c007ed0118096e806809ab413402dea00e01ae9012813be80980d2e4038049ba01c00bcd011807ee80000ebf204402dea, 0x1101ae500e014b6808c07b740000e3f905b011f501380e7680003f3f20381cfda0d5024f502580d768000043f2038035ba020023dd00006cfe4064073b404602bba000081dc8000537e4060047d401c02dea01c006d900f00ef68070053b404602dea037026bd000044fe406c0a5f4000111f900004ffc80300d74807c09af401c03ff200001dfc8060135e8038033e400018df9019022f50070135c80840a5f40000a9f90280277d013814be809402f7404804d7a053011f50070127c8000103f20381d1da023011dd00e0056e807005b5403000df2000078fc800019fe40a0065f4014035da01601ae500c814be8070047940380459a01e00eed000062fe408c41f7404603dda0000c4fc80a014be806407bd4056052fa00000efc81301c56807006bb41cc033ea000023fc80e0756e8000347f203c201da018016f501000cfa8000377f204620dea0000b7fc800041fe4064057d4000201f90000eef880d808fa807001ba403c0399a00605ef900a80a7a830c07bb400014ff9000049fc800079fe4044087d4050039ba01c029dd011010ee80440a5d4000039b9025026bd0000477e409403be404e023ea02001ccd000061fe40a006bb4034053da00001aec80e00ae6807004f740000e5b9023016dd00002dfe40000d3e2000151f901c026dd000042fe404c06bb4046211ba01a0297d00e00576806809bb4046011ba01a04cdd00e00b728064047d404c069f2000042fc80f00c76806c01be404600fba00e0f3f100005ffe4050047d4000031f900009efc803010fc8000433f203c043ba0060297900005e7e409c01be4000109f9023009dd00e008e6808c01b740381d5da020021dd040006f6805c09af402a043ba01b016f500b8077c826005bc403200df20250197506b0127683ac08f740000a7f9000090fc80b010fa80280a5f402800df201602975000060fe400045bf21920399a027016f5000078fe408c41b74050039da000109fc80e014f68000073b203409dda00005efc80e009f68000447f2022035ea01c0297d00c80b7a80540537403804dda02301fdd00007dfe400033bf2022043ba02300cdd00006a7e40840fb74034099da0230269d00c8047a808c03b6402c029ea01e01bed000063fe40002c3f20be00df2019007f5003008f88164047d4046049ba01e021ed00000dfe4000263e203c052da01c016cd00f013f6803409af401c01bf200e0f7f9014014be8000087f200c035f2019009f50148193e807002334000052f9019006f50000266e400009ff200008ff90000e7fc80e003e68000267d2026052fa01901eed005008fa80980a5f4000075b90eb023ed000067fe402c09af404004efa00e00bf90000507e4000067f203c029da0cb01eed01301d6e807002734052060fa01c006cd00b00d7a80ec09af4038023ea0bc01fdd00000a7e407008b74000197f9000046fc81000cbe80000aff202c043ba, 0x977c80005afe40003cfd204c0757a000094fc8108217680640733401a00df200002cfc80008dfe408c02b740380299a023016d5011882ee80a40a9f40000b7e901b021dd000042fa40003bff203c02fda0000d6ec8098097680581afd4024052fa00b009f900e073fc800033be201600df200f0297d010814ae800005ff201c039ba0000b8fc80800e76809c0877408e043ba02301cdd0060126e8058037d40000e1f900e01aed0000327e40980d2f4000127d900011afc81180d768000203f20381d19a01901af500003bfe4064061f4032043ba01c011c504e80b7a8078407b402c017ea022026bd000089fe40500877401c045f201c01ded00c803788000147f204603d9a021046dd02480d76800039fe2000203f9061006f9014011ee80002dbf20380359a023029dd000011ee442808f74018017f2021044dd00003dfe408c41b54020052fa023013dd000035fe4078037b400017bf9023026dd01e8135e80000bbf200c0c1f201c006c900c8057a8000037f2024023ea0000f7fc80e00c6e807809af400009fd901e00ef900002b7e403c047d4022043aa000120fc80006f7e406006bb40001cbf90000fafc80f005f68038073b404004d7a02000ef900e814be8334067d4046039da0000e2fc80004efe4064073d404a049ba00007dfc80a8135e8000443f201c02bf201a021dd000005fe407002b340ba00df201c016c500007b7c404801be4000077f90c101cdd019814be803c01be400c043b200e00dbd00005e6e40002ebf203203dca0000e4fc81400cfa8040047d4000071f901e0ffed00c814fa80703ab34000073f9000019f48088135e8038047e401c052fa000061fc80707a7c808c0a5f4032027ea0000fffc87f00cfa805804bd403204dea0ba01ff501000cba80002cfe203c205da00a021dd00b007fa8058087540001dbf90000f1dc80e00c76807006f740500399a000102fc877013fc80700a7340000c1f900001ccc80e808fa806c06bb4000119f9010006f90670117c8078403d4038043ba01c013cd00882a7a80700a57400012ff901c026cd01380e6e800010ff20381cfba01a021ed05580cfa80680a5b40340999a02701aed0128123e800010bb200015df901901cdd06080e76807804bb40000bbf900002afc80f007f680780873403a00df201901aed00800b7a80001bff20001a5f900e0f5f900e00a6e800004bf2030052fa0000b4fc814010ee805809af401c02df200010bfc810814ee806444bd400001ff9000021dc807008fa805006bb40001adf9000115fc811808fa8000357f2046045ba0000c0fc8040135e8038023e4026043ba021026dd04e80b3e801c09af401c00ff200c00bdd00008a7e43ac08f34000127f9000095fc80e80b7a80703a3740001c3f901c01bed0000483e400022bf201204d7a01c011d5007004fc801809af401c00df201c021ed00800f76800048bf204600df2, 0x240297d0000257e4154047d404c0753a02300edd00c8087a808410b34050241ea00006dfc800081fe4024047d402c00df2000120f484d80b6e806409af400c023ea01900ef906e811ee80003f7f205e052fa02501ced00004efa402001be4000131f901e011ed00b046fa805009af401c029f2012021dd0038037c803c087740000d9f901c0e7d9000008fe40000fbf20200399a05101aed00007a7e4064077d4000195f902301acd0048037c80000b7f2000175e909a016ed000083fe402005bd416603bf20000c9fc80707b7c8240049f403e023ea00c011f500b003fa80700377402204d6a00e011f107580f6e80700773401a035da0250297d004003fa808c0637402e039da024011f50548077c80002db7202c013ea00008dfc80d0135e803806be4020043ba016006f500e005ee806403bd4032047ea01e016ed06801176802c06bb403e00df2000074fc8060037c80003d7f2052058fa006026b900f0047680001fff200002df90000a1fc80f003f68000423f20381cfd2024006f90000047e40001cff206a04d7a00e01ccd00e810ee808c4277400013ff902301ccd000003fe40640735412e028fa0170297d00004076407c05bd4032035ca00004dfc80f004f68000163f201802dea021040dd00f00376802809af401c015f20000acfc80b0135a8000157f201c02de2000050fc8088297a83b4073740001a1f901c00ded000004fe404c04bd404a023ea0000d5f4810004f6800001bf204802dea0eb01eed00008efe40980daf413a02cea063006f9000074fe4000453d203804d7a019018f500700e7c808c06f740001d7f9000066fc807010ee807002fb4046043ba093014ed0000787e408c0a57400020df9023027dd00f00ff6800020bf204a00df201e00ced00001bfe4000323f20380319a01e026ad00006c7e407803ba400015bf902902e7d000047fe400007ff2032047ba00000cfc81000ff680a009af401a052fa01c012dd0140077c80980a6f401c053f201e024ed0000135e40002337200001df102603cbd00e007ee8000117f202e023ea000086fc80900d768000107f2032039ca023014dd01000fbe804c09af4000087b900e013f900780d76806808734000049f900e026f900c888fa8000275f204a02dea037026b5005814be83b4073b400005ff9021042dd06080e66800022ff2030043ba000069fc80b8037c806406fd402c129ea000038ec811808ea83e003be400014bf9006064f9000031fe4064087d4020039ba0280197500006d7e40980e3b4032052ea00003ffc80c813fa80003b3f2020035da07900bed01180d6e809407bb401a023ea000076fc80e00de6800040bb20220adea017016f50000297e40001fbf2038025da000025fc80006dfe43c409f7403801fda01e100e500e010e6808c01b640380529a01c01ddd01380e668064053d409e035da01c0e7cd005808fa8000403d203a035da, 0xf0037c809006bb402001efa098016f900e004f68094065f40001ddf901c006ed0100037c806009af401a043ba00e018f900a8037c80703a7b402c052fa065006f9000022ee43ac073b402c133ea01901cc50148167a80200a5f413602dea00002cf480f00b7a802807fb4000069f900004dec803814be802c0877400010ff901c0ecdd00002d7e40003bfd203c045da010023dd07680e66808005bd40001a1d900e0f3f500004d7e405405bd403803fda0000a4fc8000117e4070033b4012052fa02501cdd003008fc80003a7b200c052fa01c026ad00700e7480000c7f20001d7d902501aed00005f7e406404bd4000199f901c024ed00c807fa8064087540001e1d902301ddd04c00b7a82040377400007bf9000091fc800089fa4000267f2000185f901e01dbd00c88a7a800026ff202c023ea00001efc81000f7680002c7f203604d7a00e01bf900e0096680a009ef40001cdf901e015ed004008fa807003f340460457a0000d7fc80f814be8000083f2018052fa021026bd003808fa8038087e4000091f9000068fc800071fe40980a4f400002bf900e0297900008cfe409c09af402e039ba00e027f9000032fe402001fe4086043ba01e103ed00882c7a805c06bb40381d9da]
  | 8 => [0x117e407bf2041f9015fc808fe405bf2011f9007fc804fe401bf203ff900cfc8135e403be2049f9025fc80bfe408f7201bf900bfc80cfa407332025f900ffc810ee4043f203bf900efc811fe407372035d9018fc80e76406ff2043f90297c813fe4067f2029f9011f480d7e401be2015f9016f480e7e407bb2051f9029fc8007e004ff204df9]
  | 9 => [0x1f8]
  | _ => []
def KB : Nat → List Nat
  | 3 => [0xa7b834cb0672]
  | 4 => [0xfee8fe2dfe21fb1cfa6df950f869f81ff7f6f75ff72df6c4f5e8f4aff488f1a9ecc5e68be4a4e3c0e196dfd7dc70da7ada11d888d5bed583d2ecce93ce6ace20cd58cd2eca22c991c968c8e8c89ec3d9c196c0bfbe4ebd8cbc82bc6ab91bb7d7b5a7b592b3f1b32cb327b180b0e3af2cabf7abaeaabca6aba4f5a3eba32ba294a193a15ba0f4a0dea0caa0259e679c7b9a1698a296c894e892a9926f910890f88db38bfc89ed89ce89427f457e967e587c147abc7a7479087906778776f675ee753f710c6f6b6cae6b04686f683d6734663162a8614f601b5fb85f6e5f445e955e7c5cdf5af35aa95a8059c259b7519850bc50724fec4f804e594cfd4ca248f048e2482e414e3ced3cd23b0e380d37c3377a37023687344f32c1321730ac2ec12e5128b72878281824cd2483245a239122cc22a321b1210620bd20931fcb1ad316f9148812bb10e610d00cb20bcc0a240a2409f4091b08ab077905b303ef037e035501e70030]
  | 5 => [0x2c4a2c492c272bf82bd32b902b802b0f2b062ae52add2ad92ac92aa72a7f2a772a5d2a5529e9298d297e296b296129582927291f290a28e328e22887283a281d271726d526c026b02684263a25e025d525c52563255b25522548251824cd24a324862483245c245a245523e9239123762324230c22f722e422bb22b2229b2273227322702266224a2246223721ed21de218020d520ce20af20291fef1fe31fcb1fbf1fb11f971f921f221f0a1e931e7e1e6e1e3b1e361e271dd81dca1da31d681d551d0e1bef1bd51b741b361afd1ae31adb1acc1ab11a991a841a841a481a3b1a1019f419de19d8198419801953193318b81855180117d61687165b16201614161015fc15911564154f1523150a14a8142013de13d713c513ad13a71397139413721352132512e512ce12c812c112bb12a2129f126b1258120e11f511b211ab1181112c111c1118110b10b90ffa0f800f6c0f570f4a0f3f0f270f160f0e0ee40ea70e4a0e1c0dde0dbe0da20d6d0d090cec0c630c010bfe0bd80b9c0b9a0b810af70ae50ade0acc0ac00a9e0a5b0a4e0a230a1809fb09e809e409d809af0994098f0972096c090c088c085d084507f207e307d607d107a80799077c073f06b0067506660647063c05e505bb05aa057404d004cf0478047703d20358033c030d030302ca02b5024001f501ef01ea01e7018d0163011900d4008f005100480027, 0x55da553e5511550054b9549453c553a3531452b852aa52a352955276522251fd51b551b1519c51815172504650234fff4fe44f804f6f4ee24e854e594e204def4deb4dd74dcc4dbd4db94db24da34d9e4d694d4a4d434d1a4cd04c774c074c054be34bde4bbf4ba94b6b4b324b014af74a814a5c4a3e4a104a104a0049fb4994494c492048d648c948c648ad486148524838480647e447db4781472446b44687464445be45bd459f457d454244bd44b0447c446544514406440443df43ca438a437742994276422f420741ee41d741c341ad419e41874177416a4134412d411c40de40d040514046403e403b3f9d3f5a3f573f2c3f263eee3ed73e6c3e023de33dd43dcf3d9a3d753d753d703d063cfe3ced3cbc3ca73ca03c843c143bca3b783b653b4a3b3b3b1a3b123b0d3afa3af13ad13ac73abc3a7e3a723a4939ff39f039da39cd39a7398038db38c938bc38b438963892388038743873382a3827381537ee378b377c3719370236c536a4369d3690363d361b35d035b735a935723563355e355b3551354b353935233507350734e834e034de34d434c934bd3481341533ca33aa337c33673361330e32e63242322b321331db31cb31b231883164313230d230c230b02f712f472f1a2f082ee22eba2e9c2e802e6a2e672e462e362e2d2e0d2d902d6e2d442d3e2d342d0f2d0a2d032cea2ccb2cc02c842c822c802c56, 0x83e583af83ae8355832382e782bb82b9827481e481cf81c8816d8148814380f380d780b880a88097804d7fc87f9b7f727f457e5e7e4c7e1c7dc37da57da47d077ce97c307c207bff7b6d7b5e7afb7adb7abf7abc7a707a227a1679c579a379607957791e7906790478977868783e780c77ff77b977af77707766771b770876f676bb7617760a75eb75d975cc7598755a7552752d7529751074c774b774a074987484745d741e741b73827372735672b6729d72767266723b7235721c721b7207720471f3719f71837147712a7120711470f770e17059704a702e6fe46f966f8f6f406ef26df86dd26da86d976d8c6d4f6d4e6d106d016cb76c836c5b6c2c6c206be66bc56b756b1b6b016abd6a7c6a736a1069ef69ce69c76992698b69816866684867e467b0673d670e66b266ab66a5669a6698667066616660665366416633662665fc65ce65c8656f65476542653b65346510650b64d064ac64716438640263b863b7638f630862c662746266620f61ba61b9617061306105610460cd60a86055603360085fe95fe35fbf5fb75f715f4a5f355f0d5f005ee65edf5ed95ed15e355d6c5c9f5c7c5c205c165be15bcc5b975b2c5af95ada5ada5acb5a6f5a5a5a255a0b59cc59b7597d595b595859495933592158d358a45866580c57ee57e057c65790577c57655753573d573b573856cc56c856aa568a566a564d56395603, 0xaea8ae1aadb6ad9ead95ad71ad62ad13accaacbcac72ac69ac52ac48ac3dac21ac01abffabffabd7abb0ab39aad7aabbaa91aa86aa56aa4fa9fea9dda9d2a9b8a9aca998a962a92fa911a908a870a868a85ea825a7d0a76ca74ea749a73ba728a6e7a6dea6c9a6c8a6c8a6aba6a1a5cfa56da52da523a4b1a4a4a467a431a42aa421a405a3bea3a2a387a37da333a316a309a2daa2ada274a264a261a241a1eba1c4a173a169a0a9a089a07ea077a05fa03fa0369fda9fa99f6d9f4d9f4a9f329f0f9e9b9e859e739e379dfd9d929d7d9d649d5b9d599d519d3e9d189d0b9d039cbb9c229c1e9c029bc49b7d9ae29ad39ad39aab9a569a4f9a0c9a0599e399b0998b998299829965992a991a991398c4985998319827981197fc978697669746969b9671961a95b09596955f9546953994cf947f94719450944a942893d393bd93af9375935693389314930092f692c791f091aa918e918091399133912a90ac90aa909a90638fc88faf8fac8f978f968f818f808f578f548f458eff8ef78ef58e8d8e808e608de98de78db68db38d9d8d738d6d8d688cd88cab8ca08c3f8c148bfa8bf18bd88bac8b988b408b318ab68ab38a848a698a5a8a0c897a896d894e892788dd88c188b488a38875885f87eb87dc87cb87b18773873d86fb86c886b0866686578631861285e785e585a1859685748567855a849e8470846e840b83fd, 0xd7d3d786d77ed72ad71bd70bd702d6e4d6e1d69ad650d637d631d606d5bed5bbd595d583d57ad534d4eed4a4d48fd47ad46ed450d43ed41cd41ad3c5d3b2d37bd371d36ed353d30dd298d291d28ad259d22dd104d0e9d0b6d07ad04ad00ed004d001cfebcf84cf56cf2acf2acf0ecf0ace26ce23ce22cdf2cdedcdcdcd66cd4acd34cd13ccebcce8ccc3ccc1ccbecc79cc4fcc3dcc1ecbfecbf9cbe0cbbbcbb4cb87cb4acb48cb48cb3bcafec99cc91bc8efc859c855c83ec834c80bc802c7fcc7e1c7d8c762c75ac748c73fc689c656c628c61dc589c547c52ec4fdc4d4c4c3c494c460c458c44ac44ac436c40fc40bc3ffc3fac3e8c3e5c3cdc3b2c3aec364c358c31cc31ac309c2f0c2dcc2cec278c266c228c21dc208c1e9c1e7c19dc172c0f3c0acc0abc0aac095c04ec029c024c024c022bff3bfdabfb1bfa1bf57bf33bf2ebee8bee0bedcbed0be65be53be44be29bddebdd5bdc8bdb7bd6dbd22bd05bcdfbc9abc9abc99bc95bc7bbc6dbc5fbc3cbc24bbe8bba3bb9cbae4baaeba3fb9f2b9e0b9dab961b958b951b93ab884b83bb811b7c4b7a6b7a5b77bb6cdb692b689b673b66db629b608b5c0b5abb5a7b595b583b576b563b561b53eb539b537b4fab4efb486b46fb465b3eab3deb3d0b3b5b384b34eb2f8b2b5b262b208b206b1d8b1a9b19cb191b173b169b13eb131b10db109b0e3b0c7b05eb01bafa6af79, 0xffaeff9cff70ff51ff43fedafeb3fea2fe79fe76fe66fe63fe37fdd0fdb4fdb4fd6afd49fd40fcdbfc82fc7afc78fc2efc13fbe4fbc6fb8dfb7cfb5dfb53faeafae9fa94fa8afa86fa56fa11f9e9f990f980f96cf936f935f90df844f7b8f7b6f79df774f770f73ff72df710f706f6f1f6cdf6c4f6bff699f679f5f3f5a9f580f557f531f52bf4ccf4b7f490f47ef411f3b9f355f323f2e6f2bdf286f273f20df1aaf181f148f13bf08ef069f04ef046f03ef02ef024f012efd4efbcef85ef6eef63ef27ef0fef09ee77ee58ee1aee16ee06edf5ed9ded7aed51ece8ecaaec72ec36ec1eec1cebcdebadebadeb89eb65eb60eb3deaaaeaa2ea9aea96ea40ea01e9b4e97be963e93ce930e8f2e8dbe8c9e800e777e76ee690e625e5f9e5e9e5e0e591e575e574e4e3e4e0e4bae4afe48be483e459e43ae42de422e40fe3e7e3d6e3cae347e31de2d9e2a1e28fe278e266e260e243e23be211e1e5e1b5e19de17ae152e141e12ae113e10ae0e0e0bde0b6e0aee099e064e05be03bdfeedf76df72df72df38df17def1deeedecadeaedea7de83de35ddb5dd60dd44dd42dd16dce4dc9fdc90dc64dc3fdc09db8fdb4cdaf8dadadaceda63da50d9d0d9a4d90dd8e0d8add899d847d83ed839d82cd81dd7f2d7ef]
  | 6 => [0x17211710170716e016d416c51687168116451636162a162516151614161315ee15e715e015dd15cc15911568154f14ee14e114a214561447143a1429140313df13db13da13d013a7139b139a137b13541325130912ce12bf12941259122512231210120a11d311d311bc11b51198118e118d1177112d11231113110e10db10a0108f107d1075106f10591052104010000fe30fab0fa80f7e0f6f0f2c0f250f020efc0ebc0e880e840e330e120de40dde0dc90d9b0d970d8f0d8c0d7c0d630d450d380d270d270d1c0d100d0f0d0c0d000cf00ce00cc30cc00c990c6b0c630c530c530c4d0c4b0be80be30bdb0bd90bd10bcc0bba0bb40ba20b9c0b9a0b7f0b540b500b500b320afd0aef0aef0ab00aa60a8c0a830a560a500a4c0a3c0a330a1809fe09e409e209b7099309890977094709450922091d08c608bb08b4089908660857081a07fa07d607b3075c0754073c072906f606ad067d06780672066c0667060d060905f005ed05e6059c0597059405780575056805620540053d052b0504050204cb04ae04aa045204400439040f03f503ca03c403bf038a037d0333032503150305030302fc02e902e802e602e402d202c002ba02a602a3025c0232022702230223020b020501f701f201e401d6019c0181016a01500146013701360135012b012a0127011d010d00f300c400ab00a4008900850076005c004500430039, 0x2e7f2e752e5d2e5b2e502e4c2e3d2e3b2e362e0d2e0c2dfa2df82df52df02dd12dc52d832d7f2d712d4a2d442d442d442d372d172d152d112cf52cf52ce22cc82cc72cb72c972c8b2c7e2c792c762c5c2c542c532c2f2c2b2c082c062bf92bf82bb82b8c2b712b5d2b3d2b222b122b0e2aef2add2acf2a982a962a902a882a7f2a6d2a632a622a452a352a2b2a1e2a0b2a0a29ea29b629a4299129672964294428e52864285628462825282127f627dd27d527b8277b276c276a274e2727272226fa26d426d026bd26a626682642263a2624261c2617258d256f255f25502550252a24d624d024b324a5248e248e248624642462244c241a23ea23e023d523cd238a2387235c23532324230022dc22da22b222af228a22882278223722272211220a21c621b4218b218a217a214321352111210f210020e820d6209e2096208c20692041203a203720241fdf1fd71fd11f821f6d1f6b1f611f601f531f1f1f151efd1ee01ed91ec91ec51ea61e981e931e7d1e6e1e621e5c1e581e531e3b1dfd1dd31db81d891d801d601cd11c971c781c6e1c541c3c1c351c2d1c201c101bf01bec1be61bc71bc21bac1b9e1b8a1b631b441b361b051af91a991a841a741a5a1a481a3119f319d619831983197c1953194c19371933190a19081908190318f218bc1898188e188b181d181b1813180517de17d617911784175717371731172f, 0x4431440d43f443a2438043734361435a4342433842fe42fe42e642c142b8427e4273426b4248423b4226420041f241ec41c341c341b841a5417741764154414b413e412d411940f840f640d740d440cc40864076404d403b401d3fcd3fb93fb13f903f6d3f5e3f473f313f2f3f2e3f2c3f163f043efa3ef03eee3ec33eba3ea33e953e813e5e3e373e343df83d9c3d8d3d8b3d5d3d493d1d3d083d013cfb3ce13caa3caa3c973c7c3c6b3c543c413c193bf63bea3bca3bc43bbd3b9b3b8f3b8d3b663b613b373b363b173b153b013afe3ade3ada3abc3ab73ab73ab23a8e3a893a783a723a683a633a493a423a3a3a0f39fa39f339f139e739dc39c5399b3980395939363933392939273924391738fb38ea38c93896387438693861384c383e38353829380c380737bd37bc37bb37a8378b3784376737423723371936e136d736cf36c436c336a5369e369d3686365636543637362b361f360d35eb358735833581356d355635533530350034e834e034c234aa349b3482346734653461345d3453345134273425341333ef33ee33e9337f335f33443331330c330b327632513249323432343231321831fe31b531ae31523152313f311f311630d930ca30bf30ba30b830a03092307f30783040303c302a2ff02fef2fca2fc32fb92fa92f882f802f6f2f532f3c2f312f202f172f042efb2ee72edd2eca2ebf2ebe2eb92e80, 0x58415828581f581d57fd57fc57f557f457eb57df57d657d257c657a45795578a577c5770576e576c576a576557565753574b572b57285708570156fd56da56d856d756d056cd56c956955690568a56835678566956675667565d565b565a563d5612560f560155dd55d555bc55b355a355a1559e5599556b554a553f5524551b5506550354ee54da54c5548e547b546b5454541d541053fa53d453d253d053ce53c453c353ae53a753a3539d5364535453465335532a52fd52f752e152c9528a52615253521d520f51d351b551b1518e518c518a518951715167516751625140512b510850ff50f750e950d750d450cd50c050ba50915053503750265013500e50054fee4fc04fbc4fb04f9e4f964f814f774f724f6f4f404f3e4f304f144f084eec4eda4ed04ebd4eb54e964e644e644e4d4df54de54ddc4dda4dd74dd44dd14dab4daa4daa4d904d7a4d544d3f4d144d134ca34c5b4c294c1a4c004bf94be34baa4b8d4b814b4a4b3e4b004afa4af64ae64ad74ad34ad14ac04a914a704a684a5b4a414a284a0e49fb49b949b8499b49994980496a492e4920490648df48d648ad48a4489348864884487d4831480d480747e447b047a247a1479347874753472a4728471b470946ef46ea46e846c646994687467c4675464145dd45da456f456d456645604545452b452845274524450644fa44d144b044ad449744844439, 0x71c371c0719d7196717c7178714e7144713f713b7139711a711470f370e870df70ac708570567049702e6ff76fe46fae6fac6f856f3e6f386f156ece6e9a6e936e5b6e146dfb6df36dca6d7f6d706d6a6d1f6cbc6cbb6cb66ca26c806c796c656c2c6c286c196bd96bba6b8c6b6a6b4d6b436b206af66af56af26acc6a846a806a676a5d6a5b6a4c6a2e6a1a6a126a1069ce69a56988697a691e6919690b690b68b868b36899688e688668656848682c68236811680067ec67ec67e467a967a267a0677a677a6779674d6714671166fe66e666d466c866ba66b066a366a1669f669b66996663665a663b663665dd65d065846563655f655a654e654b6547653c6531652f64fc64fa64e864d164bc64ac64a9645f64446420640d63de63c663ac63a863946392637f6378636b6339630f630a62fc62c562a2626a625a6257622761dc618d61446140611e60ee606f606f604c603f6035600a600960085ff45ff15fec5fea5fc35f8c5f7d5f4d5f245f195f0b5ee05ed25ecd5eb55e6b5e5b5e4b5e455e3c5e0e5df35dca5dca5dc85da35da15d885d885d7b5d765d595d315d2f5d2e5cde5c9f5c9e5c5e5c535c355c295c0c5bde5bd75bd55bbb5bb05b9f5b795b775b6c5b645b515ad85ab95aa15a5c5a575a3f5a2e5a1a5a0759fa59f159d059cd59b659985965595a593f5935592358e458d458ce58955867586558425842, 0x893289228913890b8897887a884388258822880a880a87eb87d187cf87ad878b8782877987608758870386e886c886c186be86b98696869286898660865b860b85e385d185b2857c856f852c85208520851b851284f284d384af84ac84ab84aa84a4849984978493847084708470846d846384608447843483bf83938387837983668353832e8323830282ee82d082bb82b982b782a4827a826a826982518249821b821981e881db81bd81b281988160814e8125811e810e810a80f480f280f080d080ce80c480b880b680ac80a9809e809c809a8097807b806e80658061804e804880438019800780037fe97fca7f577f557f4d7f167eae7ea97e637e617e5b7e597e477e307dcf7da37d9c7d517d167d097cfa7cd17cd17cb67cad7c697bf17bce7bbe7b9d7b8a7b2f7b207b087af77af47ac77abf7abc7a947a8c7a5b7a437a1a7a107a0b79d079a67988797b794d79367929791e7913790378de78ab78a178867876786a78557855784e783d78307813781177e677e577de77bc779b777b774b773e771076f876f476f276c976c076bc76a376977682767576657659764d7632762e76297623760475fe75f375c375c075a0758f756b75467543752d75287515750274ef74ce74b774b67495742c741573d773c2736f734e7346733573237316731172fe72e37238722972257221721f721a7210720d71f771f671ea71d7, 0xa0cba0aba091a084a083a07da07ba074a05fa045a02a9fff9ffd9fed9fe09fc49fc09fbb9f969f899f879f849f6c9f699f4e9f279f249f0f9efd9ebc9ea49e9b9e979e829e649e539de99d819d5e9d579d449d439d2c9d289d1d9d089cfb9cdf9cda9cba9cb79cb69cb59c8c9c8c9c7a9c5d9c439c179c139bed9bdc9bca9bc19baf9bab9ba89b7a9b6f9b5d9b519b3b9b0e9b009ae79ad79ad09a6f9a6a9a529a509a4c99fa99d999d1999a9990998a99739961994a9949994499379932991998fe98d998be985f9857981797a997a897a597a39782976f9766975597469737972f972d971c96c696c096b096b0969b96869664960b95f395ae9567955f955795379511950494e094bb94a1949894919453943a9432941f93f693ed93e393d593d393c993c993c693c493ac9394938493659358932e932092f692eb92e392c192bd92849247921f91f991ee91ea9192916e915c914d9133912a911290f190eb90ac9085907b9064902f902e902390008fb98fb48f798f598f568f4a8f468f388f248f098f078ef58ef38edf8ec08eb48ea58e948e918e578e4a8e208e128df88dbe8db48d9d8d7b8d268d0c8d088cc58cc48cc28caa8ca18c9c8c8e8c7b8c718c5c8c468c428c3c8c328c2d8c1a8c068c038bc98b948b408afb8af18ae58ad18a8c8a8a8a868a728a708a5e8a4c8a418a3c8a1489fe89ba899a897f89458935, 0xb7f7b7c8b78fb764b742b73ab71ab715b704b701b6f0b6eeb6c0b6b5b6b3b64eb646b63bb628b626b626b616b5fdb5f8b5e1b5d4b5c9b5abb588b586b568b563b561b53fb539b534b4ecb4dab4d6b4b5b4aeb4a0b46fb46bb456b430b429b404b3feb3d0b3cab3b7b3a7b392b36cb353b353b350b346b331b32ab326b324b317b2f2b2beb2b7b285b281b27fb26eb260b259b20db206b1f4b1cdb1c5b1b3b153b13ab10ab109b105b0f2b0c2b09eb092b091b075b072b05eb054b049b01fafa8afa4af80af5eaf34af29af05aeaaae6cae66ae58ae57ae53ae48ae20ae20ae00adf2adddadd6adb6ad9ead92ad75ad6aad3bacfaacf5acd0accfaccaacb5ac91ac86ac75ac6bac61ac3dac16ac14abfdabfdabc2abbfabbeab94ab90ab63ab62ab61ab58ab34ab28ab1baaf0aaedaabeaab4aa83aa76aa6baa67aa41aa33a9e3a9b4a98da978a96da964a935a910a8e9a8dea8b6a8b2a85ea851a845a7f4a7f2a7afa7a8a7a1a799a78aa781a730a723a717a6f4a6e7a6dda6c9a6c8a6baa6baa6b8a6b6a6aaa6a1a671a64fa646a643a63ea623a5e7a5d1a5c8a588a586a586a584a577a52aa4a5a499a491a487a486a485a432a432a40da408a3f8a3e7a3dfa3dea3dea3bfa3bca3aea3a2a386a37da366a34ea333a309a2f1a294a28ba261a241a22fa222a20ca1f8a1e4a1b8a1b7a19aa180a157a139a117a10fa0faa0f6, 0xceb4ceafce8ece76ce55ce33ce2bce1fce08cdcdcd95cd94cd92cd6acd55cd50cd2acd01ccc4ccbdccbccc86cc78cc6dcc58cc52cbfacbf2cbedcbeacbd2cbd1cbc4cba7cb7acb66cb57cb52cb51cb4ccb4acb30cb2dcb2ccb2acb29cb26caf3ca88ca7fca3bca39ca01c9e2c9d7c9bfc9b3c9a9c993c97ec976c974c973c93dc923c91cc8f6c87dc86cc861c855c822c81dc812c802c7f9c7f9c7f7c7dac7b1c77dc772c769c766c75ac73fc730c6fac6d6c6b0c6a8c697c689c686c66ec652c63ec635c61dc611c60ac5edc5e7c5e7c5e5c5c8c5c0c5bdc5b4c5b1c564c564c52ac521c4f9c4f1c4d6c4aac4a3c48ac487c441c42dc42dc419c40bc40bc3eec3e5c3d8c3c8c39ec387c351c350c34ac30bc305c2f1c2f0c2e0c2ddc2b4c2a3c262c252c1d0c1a1c196c194c15dc159c158c158c14fc14dc13dc133c12ec0acc098c050c04ec031c01ec017bfcfbfccbfc2bfc0bf8ebf7cbf79bf47bf39bf31bf26bf16bf0dbef1beedbed7beadbe1ebdffbdedbddbbdcabda0bda0bd78bd62bd61bd55bd4ebd37bd36bd2abd0fbd02bcecbcdfbccdbcc2bcb1bcafbc9abc90bc84bc83bc75bc5fbc1bbbfabbe6bbd9bbcfbbcabbbdbbb9bbb3bb5fbb35bb1dbb08baf9bae8bacfbac9ba93ba38ba37ba27ba19b9f2b9eab9d1b9ceb9c2b9c1b9aab980b976b972b967b948b91ab918b906b8fdb8f9b89cb889b870b86eb7f7, 0xe781e76de75ce73ae724e723e721e71be6fae6e3e6c5e6c1e6bee6bae697e67de648e631e5fbe5dfe5bce5b7e59de593e583e555e542e519e4f8e4d9e4d7e4a7e4a5e483e46ce432e3d6e3b4e394e38ae383e339e334e314e2eae2dde2c1e2aae2a6e295e291e28fe267e25ce23be233e205e1f8e1dbe1c1e198e184e16de16ae116e111e0ece0d4e0c3e094e089e060e052e04ddffedfd5dfc8dfc2dfc0dfb2dfaedfa6df97df7ddf6edf6cdf65df4ddf24df17df08df04def3decfdeccdecbdeb7deb4de9dde9bde81de7ede48de23de01ddfaddc3ddb5ddb0dda2dd3edd21dcfadce5dcccdcc3dc9fdc9fdc94dc45dc31dc19dc12dbf9dbf8dbe1dbd5dbcedb78db61db1edb18daefdae5dacadab2da9fda9ada83da74da5fda2eda00d9efd9e5d9d7d9cad9c6d9b6d99ad998d991d98cd967d94fd93fd925d90cd8f8d8ddd8c2d8bbd899d85cd847d825d81dd816d7f9d7d7d7d3d7d0d7b6d7a1d79ed79dd793d76ad761d73ed737d72dd723d70bd6fdd6f2d6e1d69ed681d67fd65dd65bd63dd622d613d610d609d5c0d59dd599d596d592d55cd4e9d4cdd46ed457d453d450d44fd44ed439d431d39dd388d379d345d311d2e6d2e4d2d6d2d3d2b6d28dd20dd1f2d1e8d1e7d1bed1bcd1a4d17bd126d11ed107d0d2d0c5d0b1d083d07dd076d069d061d03ad02ed010d009cff8cfe7cfb7cf42cf3ccf19cee2cec9cebd, 0xff90ff87ff77ff76ff72ff49ff39ff32ff2bfee1feb8fdf7fdeffdebfde1fdc4fd99fd97fd77fd38fd0cfd05fce4fcc6fca8fc83fc7ffc7afc55fc04fbfffbe8fb88fb6afb5dfb5bfb53fb0dfb0bfb06faf0faedfadffacffaaefa6bfa4dfa41fa1dfa0efa01f9f9f9b9f9abf988f96cf94ff941f939f928f8f7f8cdf8c4f8b3f890f882f869f83bf839f835f805f801f7eef7d7f7d3f7c1f7bcf7baf7b4f7a5f77af777f770f767f765f75af741f730f717f710f706f702f6fbf6def6dcf6a8f699f679f64af63ef627f602f5f3f5ebf5cff5ccf58ef58cf56bf567f560f53ff518f4c7f4a2f498f46ff458f44df42ef427f415f412f3e8f3b6f37df366f354f2eff2eff2eef2d3f2a6f281f27cf265f242f233f22bf206f1f8f1f3f1e5f1e3f1d7f1b3f19df17ef151f150f141f135f0c7f0c3f0b3f097f084f067f063f046f03ef03cf01df017efeaefc6efc4efc1efbfefb9efacef60ef4def4cef37eefbeeeeee70ee51ee4bee4aee06edafed80ed7fed62ecffecf6ecf1ecd0eccfecacec89ec77ec6dec47ebd4ebbaebaaeb7deb77eb70eb3aeb14eb05eaf4eaddeac7eac6eaaceaa9ea9fea9eea99ea93ea74ea69ea52ea44ea29ea27ea24ea0ee9f3e9dce9b3e9a1e95de94ae938e92ee916e8f5e8ece8e9e8cee8cbe8abe891e886e881e870e85ce85ae858e837e833e81de806e7fee7fbe7d1e7bde7ace793e78f, 0xffecffe2ff9c]
  | 7 => [0x371e36c3363736163587357935643555351234d834d334c734bd349f349c3482345d342e341333e933d133b532973231321931d931d531ab315330a0308830683049302e30172fef2f882f7c2f772efb2eed2e802e7f2e372e362e242e0d2e0c2dbf2d9a2d482d442cf32c762c3d2c232bf92baf2b6a2b052a8a2a8829ce299c293728f7288828852862284e284628212820280d279f276b2744268d25f125e0259a2578257625712553251a24b524a9248e248b2464243824282412240d23e323cd236f23272251224a223c220a21d021ca21b4218b21652143203a1fd41fd31fa01f441f361ef21e5c1e5b1e061d921d221d051cfa1c201c0e1bdf1bc51b6a1b651b521ade1a1519eb190218d01877186b184217d017a817911784171b160015d9158e158b158a1584157f154f154f154c1543153c1527151414b3149f140313e6139f139b13971384136d135a134a132512fb12c812bb129c121011d4119811961189118210f910e310770fe30f8e0f430f010ea70e7c0dd70db10d540d490cd10c7d0c3e0c0f0c0a0c000be80bb00ba20b9c0b9a0b760b740aea0a3a0a0909e3097d0956091d08f3087b07d2071206e406d206800626060805f505970575053c04f5043b0439041503f103af0333032a02f002e902c002b702a302a2025c022e021601f701d201cc016b015001290127010d00c400ac00a4008500650018, 0x7229722571db71cb71b471aa717371397132705e704e70106f0c6e956dfc6de76d6a6d116cd96c586c196bff6b9f6b926b7f6b3e6ab76aaa6aa66a806a2e6a0569bd69a26978690568d868b3687d681767d267606700669f66796676667265a965a765a4655f6530651965116425640b63c663b3637f62fc625e61e761b5619861916156614160c7601c5fec5fcc5fa95f565f3d5f125e795e755e725e345e0a5de15d585d4d5c375c295c105bd55b645b195af05ad25ac25a5e5a5459d659d45962595459355923590258f158d958ba58955891583b57c9578a5770576a57565743571456fd56f156ce569155d155a855835560553555315521551b550d54a8547d547b546753d453d0538352b052395238522d521d51bc518c5177511150fe4f9b4f304f0d4efa4eed4de34dcc4dc84dac4da24d7a4d634d3f4d004bfe4bd94baf4b724b164b064ad14aae4aa24a914a564a5249bb49904950491e48df482f4822472646f646dc46d846a946a1468a45ff45cc45b645884573454b453144de44ad44974484444c43b243654361435f433942e642ad427041784171413e40d740cc405c403e40143fe53f463f373f333f003ed13eba3e953e723e343e1a3dd53da93d5d3d1d3cdd3caf3c703c413bf63bba3b563b4a3b473b213ac33a6d3a5239eb39a1392438d438963879386a38323820381037af37a9379a379937813724, 0xab28aad3aa33aa2baa13a9b1a98da96ea8e5a7b4a768a730a723a6fca6f4a6f4a6e8a671a648a647a577a568a535a51aa509a4bda487a47aa434a40da405a3efa3e9a3dda392a34da329a2f5a2b3a26da256a203a1f3a1e4a1bba190a16fa139a139a088a05d9fe59f0f9ef29e769dc09da29da09d889d799d4c9d439d339d289d119c989c7a9c349c129b979b6c9b5d9b269ae79ae79ae09a14999b999a9994992e98f998b998939892981c97d6978d976696cd967796749648960c960b95f395e195ab958e956794a4949f94739469940593c693ab933c93129303930392e592c492b6928e925692269217921691ed91b5918490f190cc90ac907b8eca8ea48e818e578de58dbe8d5f8d088ce38c8e8bea8afd8aee8ad98a928a8b8a8a8a688a4c89d789ad8962891b88e1889c889388508847881087f787db8779875887498748872a870386af85e385c985448520850784f484af84968470845d83ab836083458313830b830a82b782b682698221821b81ee81a7817d817180fd80d0806e80557fcc7fca7e8f7e407e3d7e167dd67dae7d307d097cb37ca77c8a7c5d7c4f7bf37be37bd47b7f7b797b787b737b497b327b067b047aee7ac77abc7a4a7a2a7a1879f679c97973797179617937790f7872781a780377da77a0779e774b7697763575f975ec75d8750074b6749473ca73c273a1733c731372c672907278724c, 0xe61fe5e6e5e2e5bce5b3e54be542e534e4fde4b4e4a3e4a3e483e47de433e415e40ae3cce3c1e36ae2cbe295e291e26ee252e247e1d6e1ade14ce133e066e057e04de010dfb9df6edf6ddf44debadd82dd21dcfadce0dcc3dc97dc1edbd6dbc6db71db48db3adb08da7bda79da4ad9b6d98cd8ecd8ddd8b1d881d867d7d0d794d779d75cd6fdd640d60bd603d5dad5c6d5b1d557d519d452d3eed3ecd3bed35ed34ad2d2d256d22bd20dd1dcd1b3d1acd091d07fd011d009cfcfcf9acf83cf3ecf3ccf35cee7ced8ce76ce3dce1fcde8cd4bccbccca4cc86cc6dcc45cc41cc17cbe9cbb7cb97cb6ecb69cb52cb43cb29cb1acad3ca82ca13ca07ca04c9fac9dbc9a9c976c975c915c8a8c847c822c7f9c7c1c7a2c77dc759c736c72fc708c666c632c594c513c4cec4a4c45fc42dc424c3b2c2aac295c232c21dc1b9c172c159c158c158c12ec120c11cc0a3c068c004bfdbbfdabfc7bfbdbfa7bf9dbf55bf2cbf1bbf16bef1beedbedabec1beb1bea5be2abe0ebdf7bddbbda7bd94bd5dbd37bd34bd28bd02bcd9bc98bbf2bbbdbb77bb5fbacaba3fba24b9f5b9ceb8b5b7b1b704b6fcb66db64eb626b586b585b542b4fab4cab433b421b404b3e0b3d1b392b358b317b294b288b26cb1d4b17db117b0b1b091b054b04ab041b033afa5af63af3baedcaeaeae7eae58ae57adddadb6ad90ad3bad0cace0accaac23ac16abf7, 0xff3bff13fef4fd9bfd93fd60fd59fd05fc6cfc00fbeffbd6fb46fb32faf2fa5afa41f9f6f979f96cf903f8e0f8ccf8c4f880f836f82cf7baf783f6fcf6b0f667f643f627f61ef5e5f5cff5b1f560f500f4edf48cf3f7f3eff3dcf36bf34af30ff306f2eff2bbf2a6f27cf21ff1b3f176f14ef0d0f06bf068efebefc4efacef54eeaaee92ee56ee0eed7fed3decececcdec9bec90ec4cec44ebb7eb3ceb37eb0eeaf4eae7eaacea92ea3aea0ee9fee9c4e9aee975e921e8fde8dce8d4e8cbe8b1e875e85ce850e833e808e7e1e7d8e7b8e763e758e71ee6f5e6e1e63fe623]
  | 8 => [0xf3dcec44e975e850e010d1accf9ace3dca04c975c068bfdbbf16beedbcd9af3ba4059ae7967791848a4c84707bd47aee7ac7704e69bd601c5f565923578a523948df41713f373e953e1a3a6d38102fef2c3d284621d0218b1d9217911600158e154f139712fb]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3_0 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 179 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 179 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 179 → Z 4 i = true := z4_0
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
theorem z5_1500 : ∀ i, 1500 ≤ i → i < 1513 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 1500 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 1513 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_250) z5_500) z5_750) z5_1000) z5_1250) z5_1500)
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
theorem z6_2750 : ∀ i, 2750 ≤ i → i < 2819 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 69 2750 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 2819 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_250) z6_500) z6_750) z6_1000) z6_1250) z6_1500) z6_1750) z6_2000) z6_2250) z6_2500) z6_2750)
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
theorem z7_1000 : ∀ i, 1000 ≤ i → i < 1135 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 135 1000 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1135 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_250) z7_500) z7_750) z7_1000)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 51 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 51 0 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 51 → Z 8 i = true := z8_0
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650206340295343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446650206340295343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650206340295343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446650206340295343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_126303__k10

theorem PEqualNP.Outside.V_meta_126303__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650206340295343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650206340295343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_126303__k10.upper, PEqualNP.Outside.V_meta_126303__k10.lower⟩
