import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126304__k10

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
def goal_63 : Nat := 18446740690138759253
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (1, 4), (1, 17), (1, 21), (1, 24), (1, 25), (1, 35), (1, 37), (1, 49), (3, 0), (3, 2), (3, 34), (3, 43), (5, 0), (5, 17), (5, 20), (5, 37), (7, 21), (7, 37), (8, 0), (8, 4), (8, 16), (8, 24), (9, 0), (10, 0), (10, 24), (10, 34), (11, 43), (12, 0), (12, 6), (12, 24), (12, 44), (13, 21), (13, 29), (13, 37), (13, 44), (14, 6), (19, 2), (19, 17), (19, 18), (19, 21), (19, 22), (19, 25), (19, 39), (19, 49), (19, 51), (23, 17), (23, 22), (26, 18), (26, 24), (26, 28), (26, 58), (30, 22), (30, 29), (31, 29), (31, 59), (31, 63), (32, 0), (32, 4), (32, 34), (32, 48), (32, 50), (33, 0), (33, 17), (33, 34), (33, 37), (33, 48), (36, 4), (36, 34), (36, 37), (36, 38), (36, 44), (36, 48), (36, 52), (40, 44), (41, 37), (41, 43), (41, 44), (41, 45), (41, 57)]
def r1sG : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 8, 8, 8, 8, 9, 10, 10, 10, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 19, 19, 19, 19, 19, 19, 19, 19, 19, 23, 23, 26, 26, 26, 26, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 36, 36, 36, 36, 36, 36, 36, 40, 41, 41, 41, 41, 41]
def r2sG : List Nat := [0, 4, 17, 21, 24, 25, 35, 37, 49, 0, 2, 34, 43, 0, 17, 20, 37, 21, 37, 0, 4, 16, 24, 0, 0, 24, 34, 43, 0, 6, 24, 44, 21, 29, 37, 44, 6, 2, 17, 18, 21, 22, 25, 39, 49, 51, 17, 22, 18, 24, 28, 58, 22, 29, 29, 59, 63, 0, 4, 34, 48, 50, 0, 17, 34, 37, 48, 4, 34, 37, 38, 44, 48, 52, 44, 37, 43, 44, 45, 57]
def mpG : Nat := 0xffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def WD : List Nat := [0xaaaaa0a0aaaaa0a0ffffffffffffccccffffcccc000000000000333300003333ff00cc00ff00cc00f0f0c0c0f0f0c0c0aaaa8888aaaa8888ffffffffffffaaaaffffaaaa000000000000555500005555ff00aa00ff00aa00f0f0a0a0f0f0a0a0cccc8888cccc88880000ffffffffffffffffff00ff00ff00fffff0f0f0f0f0f0ffffccccccccccccffffaaaaaaaaaaaafffffffffff0fff0fff0fff000000000fffffff0fffffff0fff00000fff00000000f000f000f000fccc0ccc0ccc0ccc0aaa0aaa0aaa0aaa0ffffffffffccffccffccffcc00000000ffffffccffffffccffcc0000ffcc00000033003300330033f0c0f0c0f0c0f0c0aa88aa88aa88aa88ffffffffffaaffaaffaaffaa00000000ffffffaaffffffaaffaa0000ffaa00000055005500550055f0a0f0a0f0a0f0a0cc88cc88cc88cc88ffffff00ffff000000ff00fffffffffffff0fff0f0f0f0f0ffccffccccccccccffaaffaaaaaaaaaaffffffffff000000ff0000000000000000ffffff00fffffffff0f0f0fff0f0f0ffccccccffccccccffaaaaaaffaaaaaafffffffffcfcfcfcfcfcfcfc00000000fffffcfcfffffcfcfcfc0000fcfc0000fffcfffcfffcfffcfc00fc00fc00fc000303030303030303a8a8a8a8a8a8a8a8fffffffffafafafafafafafa00000000fffffafafffffafafafa0000fafa0000fffafffafffafffafa00fa00fa00fa000505050505050505c8c8c8c8c8c8c8c8fffff0f0ffff0000fff0fff0ff00ff000f0f0f0ffffffffffcfcfcfcccccccccfafafafaaaaaaaaafffffffff0f00000f0f0000000000000fff0ff00fff0ff000f0fffff0f0ffffffcfcccccfcfcccccfafaaaaafafaaaaafffffffff000f000f000f00000000000fffff000fffff000f0000000f00000000fff0fff0fff0ffffcccfcccfcccfcccfaaafaaafaaafaaaffffffffeeeeeeeeeeeeeeee00000000ffffeeeeffffeeeeeeee0000eeee0000ffeeffeeffeeffeeee00ee00ee00ee00fefefefefefefefee0e0e0e0e0e0e0e01111111111111111ffffccccffff0000ffccffccff00ff00fcfcfcfcf0f0f0f033333333ffffffffeeeeeeeeaaaaaaaaffffffffcccc0000cccc000000000000ffccff00ffccff00fcfcf0f0fcfcf0f03333ffff3333ffffeeeeaaaaeeeeaaaaffffffffcc00cc00cc00cc0000000000ffffcc00ffffcc00cc000000cc000000fcf0fcf0fcf0fcf033ff33ff33ff33ffeeaaeeaaeeaaeeaaffffffffc0c0c0c0c0c0c0c000000000ffffc0c0ffffc0c0c0c00000c0c00000ffc0ffc0ffc0ffc0c000c000c000c0003f3f3f3f3f3f3f3feaeaeaeaeaeaeaeaffffaaaaffff0000ffaaffaaff00ff00fafafafaf0f0f0f0eeeeeeeecccccccc55555555ffffffffffffffffaaaa0000aaaa000000000000ffaaff00ffaaff00fafaf0f0fafaf0f0eeeecccceeeecccc5555ffff5555ffffffffffffaa00aa00aa00aa0000000000ffffaa00ffffaa00aa000000aa000000faf0faf0faf0faf0eecceecceecceecc55ff55ff55ff55ffffffffffa0a0a0a0a0a0a0a000000000ffffa0a0ffffa0a0a0a00000a0a00000ffa0ffa0ffa0ffa0a000a000a000a000ecececececececec5f5f5f5f5f5f5f5fffffffff888888888888888800000000ffff8888ffff88888888000088880000ff88ff88ff88ff888800880088008800f8f8f8f8f8f8f8f880808080808080807777777777777777ffffffff555555555555555500000000ffff5555ffff55555555000055550000ff55ff55ff55ff555500550055005500f5f5f5f5f5f5f5f55050505050505050dddddddddddddddd4444444444444444ffffffff333333333333333300000000ffff3333ffff33333333000033330000ff33ff33ff33ff333300330033003300f3f3f3f3f3f3f3f33030303030303030bbbbbbbbbbbbbbbb2222222222222222ffffffff0f0f0f0f0f0f0f0f00000000ffff0f0fffff0f0f0f0f00000f0f0000ff0fff0fff0fff0f0f000f000f000f00cfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0cafafafafafafafaf0a0a0a0a0a0a0a0affffffff00ff00ff00ff00ff00000000ffff00ffffff00ff00ff000000ff0000f0fff0fff0fff0ff00f000f000f000f0ccffccffccffccff00cc00cc00cc00ccaaffaaffaaffaaff00aa00aa00aa00aaffffffff0000ffff0000ffff00000000ff00ffffff00ffff0000ff000000ff00f0f0fffff0f0ffff0000f0f00000f0f0ccccffffccccffff0000cccc0000ccccaaaaffffaaaaffff0000aaaa0000aaaaffff0000ffffffff00000000ffff0000ff00ff00ffffffff00000000ff00ff00f0f0f0f0ffffffff00000000f0f0f0f0ccccccccffffffff00000000ccccccccaaaaaaaaffffffff00000000aaaaaaaa00000000ffffffffffffffffffff0000ffff0000000000000000ffff0000ffffffffffffff00ff00ff00ff0000000000ffffff00ffffff00ff000000ff00000000ff00ff00ff00fffffffffff0f0f0f0f0f0f0f000000000fffff0f0fffff0f0f0f00000f0f00000fff0fff0fff0fff0f000f000f000f0000f0f0f0f0f0f0f0fffffffffcccccccccccccccc00000000ffffccccffffcccccccc0000cccc0000ffccffccffccffcccc00cc00cc00cc00fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c03333333333333333ffffffffaaaaaaaaaaaaaaaa00000000ffffaaaaffffaaaaaaaa0000aaaa0000ffaaffaaffaaffaaaa00aa00aa00aa00fafafafafafafafaa0a0a0a0a0a0a0a0eeeeeeeeeeeeeeee88888888888888885555555555555555ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa, 0xfcfcf8f8fcfcf8f8fcfcf0f00000000003030f0f03030f0fffeeffaaffeeffaafcfcf0f0cccc0000ffccff00ff00ff00fcfcf0f0f0f0f0f0eeeeaaaaaaaaaaaaffffccc0ffffccc0ffffffffcc88cc88cc88cc8800000000ffffcc88ffffcc88cc880000cc880000fcf8fcf8fcf8fcf83377337733773377fcf0fcf000000000030f030f030f030f000033ff000033fffffffcf0fffffcf0fcf0fcf0cc00cc00ffffcc00ffff0000fcf0fcf0f0f0f0f0eeaaeeaaaaaaaaaafcf0f0f0fcf0f0f0eeaaaaaaeeaaaaaaffffc8c8ffffc8c8ffeaffeaffeaffeac080c080c080c08000003f3f00003f3fffffc0c0ffff0000ffc0ffc0ff00ff00eaeaeaeaaaaaaaaaffffc000ffffc000eaaaeaaaeaaaeaaaffaaffaaffaaff00ffaaffaaffa0ffa0ffaaffaaff88ff880055005500ff00fff0a0f0a0f000f000ffaaffa0ffaaffa0ffaaff88ffaaff88fafaf8f8fafaf8f8fafaf0f00000000005050f0f05050f0ffefefcfcfefefcfc005500ff005500fffafaf0f0aaaa0000ffaaff00ff00ff00fafaf0f0f0f0f0f0eeeeccccccccccccfaf0f0f0faf0f0f0ffa8ffa8ffa8ffa8005f005f005f005fffffa0a0ffff0000ffa0ffa0ff00ff00ececececccccccccffa0ff00ffa0ff00f8f8f8f800000000070707070707070700770077007700770000777700007777fffff8f8fffff8f8f8f8f8f888888888ffff8888ffff0000ff88ff88ff00ff00f8f8f8f8f0f0f0f0ff88ff00ff88ff00f8f8f0f0f8f8f0f0ffff8800ffff8800f8f0f8f0f8f0f8f0ffff8080ffff8080ff80ff80ff80ff807777000077770000770077007700770070707070707070705f005f005f005f005500ff005500ff005050f0f05050f0f055005500ff00ff00ff00ff0055005500f0f0f0f050505050ff005500ff005500ffff555555555555ff55ff5555555555ff555555ff555555f500f500f500f500f555f555f555f555dd00dd00dd00dd00dddddddd55555555dd55dd55dd55dd55f5f5f0f0f5f5f0f0ffff4444ffff4444f4f4f4f4f4f4f4f43f3f00003f3f000033ff000033ff000030f030f030f030f022aa22aa22aa22aa3030f0f03030f0f033330000ffff000033003300ff00ff0030303030f0f0f0f022222222aaaaaaaa3333333333330000ffff000033330000f0f0f0f030303030f0f03030f0f03030ffff333333333333ff330000ff330000f030f030f030f030f3f30000f3f3000033333030333330303322332233223322bbbb0000bbbb0000ffbbffbbffbbffbbb0b0b0b0b0b0b0b0ffffffff33330000ff33ff00ff33ff00f3f3f0f0f3f3f0f0bbbbaaaabbbbaaaabbaabbaabbaabbaa3030303000000000ffff3030ffff3030ff22ff22ff22ff220aaa0aaa0aaa0aaaffff0f0fffffffffcfcfcfcfffffffff0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0affff0f0f00000000ffff0f0f0f0f0f0fff0f0f0fff0f0f0f0f0a0f0a0f0a0f0acfcfcfcf00000000ffffcfcfffffcfcfcfcfcfcf0f0f0f0fcfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0fffafffafffafffafafaf0f0fafaf0f0f8f8f8f8f8f8f8f8fffff0f0fffff0000ff0fff0fff00ff00cfcfcfcfccccccccafafafafaaaaaaaaafaaafaaafaaafaaffff0c0cffff0c0cff0aff0aff0aff0a0303030300000000ffff0303ffff030300f0f0f000f0f0f000aaaaaa00aaaaaa00aa00aaaaaaaaaaf0f0f0f000f000f0aaaaaaaa00aa00aaaaaa00aaaaaa00aaffff00ff00ff00ffa0aaa0aaa0aaa0aa88aa88aa88aa88aaccffccff00ff00ffaaffaaff00ff00ffaaff00ffaaff00ffa0ffa0ffa0ffa0ff88ff88ff88ff88fff0fff0f0f0fff0f0ffff00ccffff00ccf0fcf0fcf0fcf0fcffffffff005500550055005500000000ffff0055ffff00550055000000550000f0f5f0f5f0f5f0f50050005000500050ccddccddccddccdd00440044004400440000ff00ff00ff000000f0f0f0f0f0f00000cccccccccccc0000aaaaaaaaaaaaf0f0f0f00000f0f00000ffaa0000ffaaf000f0f0f000f0f00000fcfc0000fcfcccccffff00000000cc00ff00cc00ff00c0c0f0f0c0c0f0f08888aaaa8888aaaaccccffff0000ffffcc00ffffcc00ffffc0c0ffffc0c0ffffffaaffffffaaffffa0a0f0f0a0a0f0f08888ffff8888ffffaaaaffaaaaaaffaa0000f0f000000000ccccfcfcccccfcfcf0f0fcfcf0f0fcfcff00ffaaff00ffaa000030300000303000000f0f00000000cccccfcfcccccfcf00000000ffaaffaafffff0f0fffffffff000f000ff00ff00a0a0a0a0aaaaaaaafcfcfcfcffffffffffaaffaafffffffff0f0f0f0fffff0f0f0f0f0f0fff0fff0aaaaaaaaffaaffaaffff0000ffffccccf0f0f0f0fcfcfcfcff00ff00ffaaffaaf0f0f0f0fafafafaf0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0f0ffffccccccccccccffff000000000000ffffff00ff00ff000000f0f0f0f0f0f00000cccccccccccc0000aaaaaaaaaaaa00000000000000ff00ffffff0000ff000000f0f0f0f0f000f000cccccccccc00cc00aaaaaaaaaa00aa00000000000f0f0f0fffff0000f0f00000ff00ff00f000f000ccccccccc0c0c0c0aaaaaaaaa0a0a0a00000000033333333ffff0000cccc0000ff00ff00cc00cc00f0f0f0f0c0c0c0c0aaaaaaaa888888880000000055555555ffff0000aaaa0000ff00ff00aa00aa00f0f0f0f0a0a0a0a0cccccccc88888888ffffffffffffff00ffffff0000000000000000ff000000fff0f0f000f0f0f000cccccc00cccccc00aaaaaa00aaaaaa00fffffffffffff0f0fffff0f00000000000000f0f00000f0fff00f000ff00f000ccccc0c0ccccc0c0, 0xfca8f0a0fca8f0a0fcf8fcf8000000000307030703070307fca0fca0fca0fca0fcecfcec000000000313031303130313fca8fca800000000fffffca8fffffca80357035703570357ffffffeeffaaffaa0000005500550055f0f0f0a0f0a0f0a00011001100550055f0e0f0e0f0a0f0a0ffeeffaaffaaffaa0000337700003377fffffcf8fffffcf80000ffff0055fffffffff0f0fffaf0f0ffffccccffeeccccf0a0f0a0f0a00000fffff0f0fffff0a00f0f0f0f0f5f0f5ffcfcfcfcfcecfcecf0a0f0a0c080c080fffaffaaffaaffaaffeaffeaffaaffaaf0f0f0a0000000000f0f0f5f0f0f0f5ffcfcfcecfcfcfcecf0e0f0e000000000fffff0e0fffff0e00f1f0f1f0f1f0f1ffffffcecfffffcecfffff0a0ffff00000f5f0f5ffffffffffcecfcecccccccccffffccccffffcc88fcfcfcfcfcf8fcf83333333333773377faaaf0a0faaaf0a0f8a8f8a8f8a8f8a83377000033770000307030703070307033223322ffaaffaa3333333333223322ffbbffbb00000000ffbb0000ffbb0000f0b0f0b0f0b0f0b0ffffcccc33330000ffbbffaaffbbffaabbaabbaaffaaffaa3020302030203020ff22ff22ffaaffaa0f5f0f5f00000000ffff0f5fffff0f5fcfdfcfdfcfdfcfdf0f0a0f0affaaffaa0f0f0f0f0f0a0f0a0f0f0f0a0f0f0f0affaa0f0affaa0f0a0f0e0f0e0f0e0f0effaf0f0fffaf0f0fcf8acf8acf8acf8acf8fcf8fcf8fcf8fffafffafffaaffaa0f0a0f0a00000000ffff0f0affff0f0acfcecfcecfcecfce03020302030203020050f0f00050f0f0f0f5f0f5fffffffff0f0f0f000500050ffff005500550055ccddccdd00550055f0f5f0f500000000fffff0f5fffff0f5fcfdfcfdfcfdfcfdf0f5f0f500550055f0f5f0f5f0f0f0f0ffffffff00550000f0f5f0f0f0f5f0f0ccddccccccddccccffffffff00440044ffff0044ffff0044f0f4f0f4f0f4f0f4f0f1f0f1f0f1f0f10000ffaaffaaffaa0000ffff0000ffaaffaaffff00000000f0a0f0f0f0a0f0f0cc88cccccc88cccccc88ffaacc88ffaacc88ffffcc88ffffeeaaffaaeeaaffaaff88ffaaff88ffaaaaaaffaaffaaffaa0000f0a00000f0a0ff00ffaaffaaffaa00000f0a00000f0af0f0f0f5f0f0f0f5f0a0f0a0f0f0f0f0f0a0f0a0ffaaffaaf0a0f0a0fffffffffaaafaaaffaaffaaffa0ffa0ffaaffaaf0f0f0f0fffafffaffff0000ffff0055f0f0f0f0f0f5f0f5ccccccccccddccddfffff0f0ff00f000fffff0f0ccccc0c0fffff0f0aaaaa0a0fcfcfcfcfcfc0000fcfcfcfcfc00fc00fcfcfcfca8a8a8a8ffaaffaaffaa0000ffaaffaaf0a0f0a0ffaaffaacc88cc88ffaaf0a0ffaaf0a0f0f0f0f0f0f0f000cccccccccccccc00ccccccccccccc0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0cccccccccccc8888f0f0f0f0f0c0f0c00000000000550055ffff0000ffaa0000f0f0f0f0f0a0f0a0cccccccccc88cc88f0f0f0f0f0000000f0f0f0f0e0e0e0e0f0f0f0f0c0c00000f0f0f0f0c000c000f0f0f0f0a0a00000f0f0f0f0a000a000f0f0f0f080808080ffffffffffffffaaffffffaa000000000000005500000055f0f0f0a0f0f0f0a0cccccc88cccccc88000000ff00ff00ffffffffaaaaaaaaaafffffcfc00000000000003030000030300000f0f0f0f0f0f00000f0ffffffffffffffcfccccccccc0000333333333333fffffcfcfcfcfcfcffffffccff00ff00fffffcfcf0f0f0f0ffffeeeeaaaaaaaa0000555555555555ffffffaaffaaffaaffffffaaff00ff00fffff0f0fff0f0f0ffffaaaaffaaaaaafffff0f0fcfcf0f0ffffff00ffaaff00fffff0f0fafaf0f0fffffffffffafffafffafffa00000000fffffffafffffffafffa0000fffa00000005000500050005ccc8ccc8ccc8ccc8fff0f0f000000000000f0f0f000f0f0fffffffffffeeffeeffeeffee00000000ffee0000ffee00000011001100110011f0e0f0e0f0e0f0e0ffeeffeeaaaaaaaafffcfcfcfffcfcfcfffcf0f0fffcf0f0ffffffeeffffffeeffaacc88ffaacc880055005555555555f0a0f0a0a0a0a0a0ffffffaaffff000000550055fffffffffffafffaf0f0f0f0ffeeffeecccccccc0055555500555555ffffffffffaa0000ffaa0000000000000055ffff0055fffffffaf0f0fffaf0f0ffeeccccffeeccccffaaffaaffaaaaaaffaaffaafaaafaaaffaaffaaeeaaeeaaffaafaaaffaafaaafff0fcf0fff0fcf0ffaaeeaaffaaeeaafff0f0f0f0f0f0f0ffccccccccccccccffaaaaaaaaaaaaaafffefffefffefffefca8fca8fca8fca8fffffcfcffff000003030303fffffffffeaafeaafeaafeaa05550555055505550f0f0f0f0f0ffffffcfcfcfcfcfcccccfffff0f0fffff0000f0f0f0f0fff0ffffcfcfcfcfcccfcccfffff0f0ffffc0c00f0f0f0f3f3f3f3ffffff0f0ffffa0a00f0f0f0f5f5f5f5ffcfcfcfcecececec00000f0f0000fffffff0f0f0ff0000000303030333333333fffafffaffaaffaafffffcfcffffccccfffaffaafffaffaafff0ff00ff00ff00fcfcccccccccccccfafaaaaaaaaaaaaafffffffff0a0f0a0f0a0f0a000000000fffff0a0fffff0a0f0a00000f0a000000f5f0f5f0f5f0f5ffcecfcecfcecfcecfffff000ffff0000fcccfcccccccccccfaaafaaaaaaaaaaafaaaaaaafaaaaaaa1111111155555555ffeeffeeff00ff00fefef0f0fefef0f01155115511551155fcfcfcfcfcfcf0f0333333333333ffffffffccccffffcc00fcfcfcfcfcf0fcf0eeeeeeeeeeaaeeaaffffccccffffc0c0ffffccccffff8888ffccffccff88ff88fcfcfcfcf8f8f8f8030303030f0f0f0f0033003300ff00ffffeeffeeffaaffaa000033330000fffffffffcfcfffff0f0fcfcfcf0fcfcfcf0, 0xfffffcecccccccccffeefcecccccccccfffffcecffff0000fffffca8ffffcc88fffffca8ffff0000fcfcfcecccccccccfffff0e0ffffc0c0fffff0e0ffff0000fffff0a0ffffc080031303133333333300000f5f0000fffffffffcecffffccccfcfdfcfd00000000ccccfcecccccfcecffaaf0a0ffaaffaafca8fca8ffaaffaa0f5f0f5f00550055fffff0f0ffaaf0a0ffeef0e0ffeef0e0fcfcfcfcfca8fca8fcfcfca8fcfcfca8ffffccccffaacc88f0f0f0f0f0f0f0a0cccccccccccccc88ffff0000fffa0000ccccccccccc8ccc8ffff0000ffee0000f0f0f0f0f0e0f0e0f0f0f0f0f0a00000cccccccccc880000f0f0f0f0c080c080f0f0f0e0f0f0f0e0f0f0f0a0f0f00000f0e0f0e0c0c0c0c0f0e0f0a0f0e0f0a0fffef0f0fffef0f0fffafcf8fffafcf8fffaf0f0f0f0f0f0ffeeccccccccccccfffaf0f0ffaa0000fffff0a0f0a0f0a0fcecfcecf0a0f0a0fcfcfcf8fcfcfcf8fcecf0a0fcecf0a0ffffccc8ffffccc8fcf8fcf8cc88cc88ffffcc88ffff0000fcf8fcf8f0f0f0f0fcf8f0f0fcf8f0f0ffffc080ffffc080ffaafca8ffaafca8ffaaf0a0ffaa0000ffaaf0a0f0a0f0a0ffa0f0a0ffa0f0a0fffff0a00000000000000f5f00000f5ffffaf0f00000000000050f0f00050f0ffffefcfcfffefcfcffaaf0a00000000000550f5f00550f5fffeefcecffeefcecfca8fca8f0a0f0a0fca8fca8cc88cc88]
def wireAt (i : Nat) : Nat := fld (WD.getD (i / 256) 0) 64 (i % 256)
def stateIds : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => fld ids 12 0 :: stateIds n (ids >>> 12)
def INP : List Nat := [0, 1, 2, 3, 4, 5]
def selIn : List Nat → Nat → List Nat
  | [], _ => []
  | i :: is, m => if m &&& 1 == 1 then i :: selIn is (m >>> 1) else selIn is (m >>> 1)
def unpk (p : Nat) : List Nat := selIn INP ((p >>> 3) &&& 63) ++ stateIds (p &&& 7) (p >>> 9)
def P1D : List Nat := [0xfbffffc0ffef0887ffff0007c000ffe00007fffffffffe00001ffffffffffffffe00000000000000ffffffff001ffffffffffc000000001ffff80000fffffff0c01fffffffff03f80000001ff007e000ffffffffffffffffffff0000000000100f061e00ffffffc0fffffffffffff807c000000f0887ffff000001ffffffffffffff000001ffffe000000000fc0001ffffffffffffff000001ff001ffff8000003f801ffffffffffffff000001f0c01ff007e000000001ffffffffffffff000001fffff00f061e00f807c1ffffffffffffff000001c0ffef0887ffff000001ffffffffffffffffffffffffe00000000000000000000000000000fffffe00001fffffffffffffffff001ffff80000fc000000000000000000fc0001fffffffff80000000001ff00000000000003fffe00ffe00007fffffffffff0c01ff007e00003f8000000000000000003f801fffffff007e000000001f0c00000000000fff801ffc01fffffe000000001f0001ff0000000fc07fe0f3fe00ff81ffffffffffffff00f061e0000000000000000000000000001fffff00f061e00000001ffffe000000000fc0001fffffffffe1e00000001ff00100f00000003f801ffffffff07fe00000001f0c01000060000fffffe00000ff0f9e1ffffffffc0ffef0887fffff807c000000000000000f807c1ffffef0887ffff000001c0ffe000000000fc07c1fffffffffffffff80001c0000f08800000fbffc1f0fffff887ffff000001c0c00f0007e000f807c1ffffff0f87ffff000001c0ffe008061e0007f83e3f0010f7780000fffffe00000000000000000001ffffe000000000fc0001ff001ffff8000003f801f0c01ff007e000000001fffff00f061e00f807c1c0ffef0887ffff, 0x1fffff00f061e00fffffe3f001fffffffffffffffc0000f08800000f8000000000000000000f80001ffffef08800000000001c0000000000000fbf801f0c01ff887e000f80001ffffff0f861e0007fffe3ffff0f77fffffffffffc0c00f0007e00000000000000000000000000001ffffef0007e000000001c0c00000000000fc0001ffc01fffffe000000001c0000f00000000000001ffffff0f07fe00fffffe3f3ff0fff81fffffffffc0ffe008061e0000000000000000000000000001ffffe008061e00000001c0ffe000000000fc0001fffffffffe1e00000001c000000800000003f801f0fffff807fe00000001c0c00000060000fffffe3f001ff7f9e1fffffffe3f0010f778000007f83e0000000000000007f83ffffff0f77800000000003f000000000000fff83fff001ffff800000400003f0010f778000007f83fffc01ff77fe00003f800300010f000000007f83ffffff0ff7e1e000000003f001007000000fffffe00000ff0f9e1fffffffe00000000000000ffffffffffeff0f9e1ff00000000000000000000ffffffff001ffff9e1fffc000000000ff0f80000fffffff0c01ff0ffe1ff03f80000000ff001e000ffffffc0ffeff8fffffff807c000000f0081e1fffffffe0f3fe00ff81ffffc07fe00000000000000fc07ffffffe00ff81fff0000000f3fe000000000fc07ffff3ffffff81ffffc00000f00000ff80000fc07fffffff00ffe1fff0000000f3fe00f001e00fc07ffcfffef0ffffffff807c0003fe008801ffffffffe00ffe00007ffff03fffe0000000000000003ffffffffe00007ffff00000000ffe00000000003fffff0fffff007ffff03f80000c0000007e00003fffffffff00f07ffff00000000ffe000061e00, 0x4003e0f000007780000000001f0fff008061e0003f801ffffe000000000fff801ff001ffff80000fc07ffffffffffffffff03f801fffff00f061e00fbffc1c0ffef0887fffffffffff0c0000000000000000000000000000000fc0001ffc01ffff80000fffffe0f3fffffffffff000001fffff00f061e00f807c1f0ffef0887fffffffffff0001ff000000000000000000000000000000001fffffff0000000000001f0000000000000fffffe0fffe00fffffff000001ffffffff061e00f807c1f0fffff887ffffffffffffffff0f87fffff807c000000000000000f807c1ffffff0f87ffff000001ffffe000000000fc07c1fffffffffffffff80001ff001f0f800000fbffc1ffffffff87ffff000001f0c01f0007e00007f83e000000f0780000000001ffffe000000000fc0001ff001ffff8000003f801f0c01ff007e000fffffffffffffffffffff807c1c0ffef0887ffffffffffffffe00000000000000000000000000000fc0001fffffffff8000003f801fffffff007e000fffffe00001ffffffffff807c1ffffef0887ffffffffffff00100f00000000000000000000000000000001fffff00f000000000001ff00000000000003f801ffc01fff07e000fffffe00ffeff0fffffff807c1ffffff0f87fffffffffff0c0100006000000000000000000000000000001fffff000060000000001f0c00000000000fc0001ffc01ffffe0000000001f0001000000000fffffe0f3feffff9fffff807c1f0ffff0887fffff807c1ffffe000000000fc07c1ff001ffff80000fbffc1f0c01ff007e000f807c1fffff00f061e0007f83fffffffffffffffffffffc0ffe00000000000000000000000000000fc0001fffffffff8000003f801f0fffff007e000, 0x1c0ffef0007e000fffffffffff00f061e0000000000000000000000fffffe00000ff0f9e1ff000001ff00100f000000000001f0c01000060000000001c0ffe008061e00ffffffffffef0887fffff807c00000000000000007f83e000010f7780000f80001ff000f08800000000001f0c00f0007e000000001ffffe008061e00fffffffffffffffffffffc0001ff001ffff8000003f801f0c01ff007e000000001fffff00f061e00f807c1c0ffef0887ffffffffffffc01fffffe000fff80000000000000000fff801ffffffffffe000000001ffc000000000000007fe003fe000001fff000001ffc0100f060000f80001c0c00f0887e000fffffffffffffffe1e00fc000000000000000000fc0001fffffffffe1e00000001ffffe00000000003fffe0000000001e1ff000001f0c01ff0060000f80001c0ffef08861e00fffffffffffffffffffffc07c000000000000000fc07c1ffffffffffffff000001ffffe00000000003f83e00000000000000000001f0c01ff007e000000001fffff00f061e00fc0001ffffe00000000003fffffffffffffffffffff801f0c01ff007e000fc0001fffff00f061e00fc07c1c0ffef0887ffffffffffff00000000000000000000000000000000fffffe00ffffffffffff03f801ffc01ff007e000000001fffff00f061e00f807c1ffffef0887ffffffffffffffffff07fe0003f8000000000000000003f801ffffffff07fe00000001ffffe000000000fff801fffffffffffe00000001ff001fff000000fc07fe00000000f801ff000001c0ffef0807fe00fffffff0fffff887fffffbffc000000000000000fbffc1fffffff887ffff000001f0ffe000000000ffffc1fffffffffffffff80001f0001ff8800000, 0x3f801c0c01ff007e000ffffffc0fffffffffffffc07c1c0ffffffffffff03f8000000000000000003f801ffffffff07fe0003f801f0c01fff07fe00fc07c1ff001fffffffff03f80000000ff001e000fc07fe00000000000000fc07fffffff00ffe1fff000001ffffffffffffff03f801ffffffffffffff000001ff001ffff80000000001c0ffef0887ffff03f801fffffffffffffffc07c1ffffffffffffff03f801fffffff007e00003f801ffc01fffffe000f807c1ffffffffffffff000001fffff00f061e0003f801ffffffff07fe00fc0001ffffffffffffff03f801f0fffff887ffff03f801ffc01ff77fe00003f801f0c01ff0ffe1ff03f801f0fffff007ffff03f801f0c01fffffffff000001ffffffffffffff00000000001ffffffffffc0001ff00000000000003f801f0c00000000000000001ffffe000000000f807c1c0ffe00000000000000000ffe00007ffff000001ff00000000000003f801f0001ff0000000000001ff00100f000000f807c1c0000f088000000000000f3fe00ff81fff000001f0c00000000000fc0001f0001ff0000000000001f0c01000060000f807c1c0c00f0007e00000000000000ff0f9e1ff000001ffffe000000000fc0001ff00100f00000003f801f0c01000060000f807c1c0ffe008061e000000003f0010f7780000000001c0ffe000000000fc0001c0000f0880000003f801c0c00f0007e000000001c0ffe008061e00fffffffffffffff80000fc00000000000000000003fffe0000000007ffff000001f0c01ff0000000000001fffff00f000000f80001c0ffef08800000fffffffffffff007e00003f80000000000000000fc07fe0000000ff81fff000001ff001ff0000000000001fffff000060000, 0xfc07fe0f3fe00f001e00fc07fe003fe008801ffffc07fe00000000000000fc07fe0f3fe00ff81ffffc07ffff3fe00ff81ffffc07c00f3fe00ff81ffffc07fe00000000000000fc07fffffff00ffe1ffffc07fe0f3fe00ff81ffffc07ffffffe00ff81ffffc07ffff3ff00ff81ffffc07fffffffffffffffffc07ffcfffe00ff81ffffc07ffcfffe00ffe1ffffc07ffffffe000000000fc07ffff001ffff80000fc07fffffff00f061e00fc07ffc0ffef0887fffffc07c1cfffef0fffffff000001ffffe00f001e00fc07c1ff3ffffff81ffffc07fe00000000000000fc07ffffffe000f801ff03f80000c01ff007e000f807c000ffef0887ffff0007c1c0ffef0887ffff03f80000c0000007e000f807c000ffe00007ffff0007c1c0ffe00007ffff03fffe00ffe00007ffff0007c1c0ffef0007ffff0007c1c0ffe00807ffff03fffe00ffe00007fffffbfffe00ffe00007ffff03ffffc0ffe00007ffff03ffffc0ffef0007ffff03ffffc0ffe00807ffff03f801f0fffff007e000000001ffffe000061e0003f801f0fffff007fe00fffffe0000000000000003f83e0000000000000003f83fffffe0000000000000000000000000000003f83ff0c01ff007e00003f8000000000000000003f83ffffff00f061e0000000000000000000000fc0001ff001ffff8000003f801f0c01ff007e000000001fffff00f061e00f807c1c0ffef0887ffff03f80000001ff007e000fc07c000001fffffffff03f801f0001ff007e00003f80000001fff07fe00fffffe00000000000000fc0001ff001ffff8000003f801f0c01ff007e000f807c1c0ffef0887fffffffffe00001fffffffffffffffff001ffffffffffffffff0c01fffffffffffffffffffffffffffff, 0xfc0001ff001ffff8000003f801f0c01ff007e000fc0001fffffffff8000003f801f0fffff007e000000001ffffe00800000003f801f0c01ff807e000000001ffffe000060000fc0001ffc01ffffe00000000003f000000000000fc00003f001ff7f8000003f80030001ff001e000fc00003f0010fff80000fc00003f001ffff8000003f80030001ff007e000040001ff001ffff80000fc00003f0010f778000003f800300010f0000000040001ff0010f778000007f83e3f0010f7780000fff83e3f0010f778000007f83fff0010f7780000040001ff001ff778000007f83fff001ff7780000040001ff0010ff78000007f83e3f0010f778000007f83fff0010ff78000003f801ffc01ff007e000000001fffff00700000003f801ffc01ff707e0000000000f3fe00000000000000000ffe00000000003f80000c00ff007e000f807c000ffef0087ffff03f80000001ff007e000000001ffffe000000000fc0001ff001ffff8000003f801f0c01ff007e000f807c1c0ffef0887fffffffffe000000000000000000000000000000000003f80000000ff001e00003f801f0c00ff001e000fffffe00000ff0f9e1ff000001ff00000000000003f801f0001ff001e000000001f0c0000000000003f80000000ff001e000fc07c000000ff0f9e1ff000001c0ffe000000000ffffffffffffffffffff03f801c0c00ff007e000fffffe00000000000000fc0001ff001ffff8000003f801f0c01ff007e000f807c1c0ffef0887fffffc07c1c0ffeff8ffffff03f8000000000000000003f801ffffeff001e000fc07c1ff001ffff9e1fff807c000ffe00887fffffc07fffffffffffffffffc07fffffffffffffffffc07fe0f3fe000000000fc07fe0f00000ff80000, 0x3f801fffffff807fe0003f80000000000000000fc07fe0000000ff81ffffc07c1ffffffffffffff03f801ffffe000000000fc0001ff001ffff8000003f801f0c01ff007e000f807c1c0ffef0887ffff000001fffff00f060000fffffffffff00f061e0000000000000000000000000001fffff00f061e00000001ffffe00000000003f801ffffffff07fe00fffffe00000ff0f9e1ff03f80000000000000000fc07fe003fe000f81ffffffffe00000ff0ffffff03f801ffffffff07e00003f801ff00100f000000000001ffffe00000000003f801f0c01ff007e000f807c1c0ffef0887ffff03f801ffc01ff007e000f807c1ffffef0887ffff000001fffff008061e00fc07c1ffffffffffffff000001f0c01000060000fffffe00000ffff9ffff000001ffffe000000000fc0001ff001ffff80000f807c1c0ffef0887ffff000001fffff000000000f807c1f0ffff0887fffffc07c1fffffffff80000fc07c1ffc01fffffe000fc07c1fffffffffe1e0003f83e00ffe00007ffff000001f0001ff0000000fc0001ffffffffffe000fc0001fffffffffe1e0003f801f0fffff807fe0003f80000000000000000fc07fe0f00000ff81fff03f801ffffffff07fe0003fffe0000000007ffff03f801c0ffe000000000fc0001ff001ffff8000003f801f0c01ff007e000000001fffff00f061e0003f801f0c01ff007e000fc0001fffffffffffe0003fffe003fe000001fff000001ffffe000000000fc0001ff001ffff80000000001fffff00f061e00fc0001ffc01ffff8000003f80000000000000000fc07fe0f000007f801ff03fffe0000000001e1fffffffe00001ff7f9e1ff03f801fffffff807fe0003f801c0ffe008061e00000001ffffe000000000, 0x1fffff00f061e00fc07c1ffffef0887fffffc07c1f0fffff887fffffc07c1ffffff0f87fffff807c1fffffff887ffff03f801ffc01fff07e000f807c1ffffff0f87ffff03f801f0c01ff007e000000001fffff00f061e00f807c1c0ffef0887ffffffffc1ffffffffffffff000001ffffffff07fe0003f801ffffe000000000fc07fffffffffffffffff807c1ffffffff87ffff07f83e0f000007780000fc07fe0f3fffffffffff03f801fffff00f061e0003f801fffffff0000000fc07fe0fffe00fffffff03f801ffffffff061e0003f801fffff000060000fc07fe0f3feffff9ffff03f801ffffef0007e000fc07fe3f3ff0fff81fff03f801ffffff0f07fe00fc07fe00001fffffffff03f801ff000000000000fc07fe00000ff0f9e1ffffffc1ffffffffffffff03f801fffff00f061e00fc07c1fffffffffffffffc0001ff001ffff80000000001fffff00f061e00f807c1c0ffef0887fffffffffff0c01ff007e00000000000000000000000000001fffffff007e000000001f0c00000000000fffffe0f3fe00ff81fff000001ffffffff07fe00000001ffffe000000000000001fffff00f061e00f807c1c0ffef0887fffff807c1f0ffef0887ffff07f83e3f0010f7780000fc07c1ff001ffff8000003f801fffffff007e00007f83e000000f078000003f801fffffff007e000fffffe00001fffffffff000001fffff00f00000003f801ffc01fff07e000f807c1ffffff0f87ffff000001fffff000060000000001ffffe008061e00fc0001fffffffffe1e0003f801f0fffff807fe00fc07fe0f3fe00ff81fff03fffe00ffe00007fffffc07c1fffffffffffffffffffe00001fffffffff03f801fffffff007e00003f801ffffffff07e000, 0x1ffffe00000000003f801f0c01ff007e000000001fffff00f061e0003f801f000000000000003f801f0c01f0007e00003f801f0c0000000000003f801f000100000000003f801c0c0000000000003f801c0000f0000000003f801c0c00000060000fffffffffffffffffffffc07c00000000000000003f83e00000000000000000001f0c01ff007e000000001fffff00f061e0003fffe00ffe00007fffffc07c1c0ffef0887ffff03f80000000000000000fc07fe00000000f801fffc07fe0f3fe00ff81ffffc07ffffffffffffffff03f801fffff00f061e00fffffe00000ff0f9e1ff03f801ffffffff07fe00fc0001ff001ffff8000003f801f0c01ff007e000f807c1c0ffef0887ffff07f83e3f0010f7780000fc07c1fffffffffffffffc07c1ff001ffff8000003f801ffc01ff007e000f807c1ffffef0887ffff03f801fffffff007e000fc0001fffffffff8000003f801f0fffff007e000ffffffffffffffffffffffffc000000000000000ffffc1ffffffffffffff000001ffffe00000000000003e00000000000000000001fffff00f061e0003f80000000000000000fc07fe003fe00ff81ffffffffffffffffffffffffc07c000000000000000000001ffffe00000000003f83e00000000000000000001f0c01ff007e000fc07c1c0ffef0887ffff03f801ffffffff07fe0003f801fffffff007e000fc07c1ffffffffffffff000001fffff00f061e0003f83e3f0010f7780000000001c0c00f0007e000fc07c1ffffe00000000003f83fffffffffffffffffffc1f0c01ff007e000fc07c1fffff00f061e0007f83e000010f7780000ffffffffffe00000000000000000000000000000fffffe00001fffffffff03f801fffffff007e000, 0xfc07fffffff00ffe1ffffc07fffffffffffffffffc07c000000000000000fc07c1ffffe00ff81ffffc07c1fffff00ffe1ffffc07c000000000f801ff03f80000001ff007e00003f83fffffffffffffff03f8000000000000000003f83e0000000000000003f83e0000000000000003f83e0000000000000003f83ffffffff007e00003f83fffffffff07fe0003f83e0000000000000003f83ff0c01ff007e000fffffe0000000000000003f801f0c01ff007e000000001fffff00f061e00fffffe00000000000000000001ffffe00000000003f801f0c01ff007e00003f83ff0c01ff007e000fc07c1fffffffffffffffffffe00001ffffffffffffffe0000000000000003f801f0c01ff007e000000001fffff00f061e00fc07c1fffffffffffffffffffffffffffffffffffc07c1fffffffffffffffc07c1fffffffffffffffc07c1ffffffffffffff00000000001ff007e000fc07c1fffffffffffffffc07c00000000ff81fff03f83ff0c01ff007e000000001f0c01ff007e000000001ffffffffffffff000001fffffffffffffff807c1fffffffffffffffc0001ffffffffffffff03f801ffffffffffffff000001ffffe00000000003f801f0c01ff007e000000001fffff00f061e0003f801ff001ff000000003f801fffff00006000003f801c0ffef0007e00003f801ffffe00000000003f801ff001fff00000003f801c0ffef0807fe00fc07c1ffffe000000000fc07c1f0c01ff007e000fc07c1fffff00f061e00000001fffffff007e00003f801f0c01ff0000000000001fffff00f000000000001fffff00006000003f801f0c0100006000003f801f0c00f0007e000000001ffffe008061e0003f801f0c01ff006000000000000000000000000, 0x1fffffff007e00003f80000000000000000fc07fe00000000f801ff000001ffc01fff07e00000000000000000000000fffffe00000000f801ff00000000000000000000000001ffffffff07fe00fffffe00000000f801fffc07c1ffffffffffffff03f83e00000000000000000001f0c01ff007e00003f83e00000000000000000001f0c01ff007e000fc07c1fffffffffffffffffffe00000ff0f9e1ff03f801ffffffff07fe00fffffe00001fffffffff03f801fffffff007e000000001fffff00f061e00000001f0c0000000000003f801fffffff007e000fc07fe0f3fe00ff81fff03f801ffffffff07fe00000001f0c01000060000fc07c1fffffffffffffffc07c1ffffffffffffff00000000000000000000fffffe0f3fe00ff81fff000001ffffffff07fe0000000000000000000000000001fffffff007e000fffffe0f3fe00ff81fff000001ffffffff07fe00000001ffffe000000000ffffffffffffffffffff000001fffff00f061e00000001fffff00f061e0003f801ffffffff07fe00fffffe00000ff0f9e1ff000001f0fffff007e000000001f0fffff807fe000000000000000000000003f80000000ff001e000fc07c1fffffffffffffffffffe00000ff0f9e1fffffffe00000000000000000001ffffe00000000003f801f0c01ff007e00000000000000000000000fc07c1fffffffffffffffc07c1ffffffffffffff00000000000ff001e000fc07c1fffffffffffffffffffe00000000000000ffffffffffe00ff81ffffffffffffff00ffe1ffffc07c1fffffffffffffffc07fe0f3fe00ff81ffffc07c00f3fe00ff81ffffc07c1ffffe00ff81ffffc07c00f3fe00ff81ffffc07ffffffe00ff81ffffc07c1fffff00ffe1fff, 0x1fffff00f061e00000001fffff00f061e00000001ffffe000000000000001fffff00f061e00000001ffffe000000000000001fffff00f061e00000001fffff000060000000001ffffe000000000000001fffff000060000fffffe00000ff0f9e1fffffffe00001fffffffff000001fffff00f061e0003f83e00000000000000000001ffffffff07fe00000001ffffffffffffff000001fffffffffffffffffffe0000000000000003f801fffffff007e000000001fffffff007e00003f801ffffffff07fe00000001ffffffff07fe00000001fffff00f061e0003f801f0c01ff007e000000001fffff00f061e00000001ffffe000000000000001fffff00f061e00000001ffffe00000000003f801f0c01ff007e00003f801f0c00000000000000001ffffe00000000003f801f0c01000060000000001f0c01ff007e000000001f0c00000000000000001f0c01000060000000001f0c01ff007e00003f801fffffff007e00003f801ffffffff07fe0003f801f0c01ff007e000000001fffff00f061e0003f801ffffe000000000000001f0c01ff007e000000001f0c01ff007e00003f801ffffffff07fe00000001fffffff007e000000001fffff00f061e0003f801fffff00f061e00000001ffffe00000000003f801f0c01ff007e00003f801fffffff007e000000001fffff000060000000001ffffffff07fe00000001ffffe000000000000001f0c01ff007e000000001ffc01ff007e00000000000000000000000fffffe0000000ff81fff03f80000000000000000fc07fe0000000ff81fff03f801ffffffff07fe0000000000000000000000fffffe0000000ff81fff000001ffffffff07fe00000001f0c01ff007e000000001fffff00f061e00]
def P2D : List Nat := [0xdb7ffff1fff73dbfffef082280007945000741ccffff7f88383cbd9d3fc37cf30800080c8c0518c0fcfb4fee0c3effdd3ef3748000000008880010007efb4f748b3fbd9fbecb6cea0400081ca01500827cfb6f99aabcbd9d3ec31051080008302c001c40fcfbcfe07d7fbd9f7fef582200000804080510c0830cf7fff7f373fae73f00008077c7c34262c03cf488c7ffc7fbfbfaf63f000000660402424000306eeac777cffff3ffe6bf0008047483132012800a1059efffeff37ffafe7f0000001182b020000400d82ac7f7fff77bfff7ff0000806045430002402c0008c677c7f373fae63ffff7b9ffffcfce67d9fc830431883000000001007cfb4e00083cbd9d3ec3fff739ee3c0ece4519f0f4800188000888001000f784b1fff7cbca62d13c800001ee0402424000300b7ffe11fbf535bfefcfffff3dfcbb1fac1799ca6ee20100080c80050080efeeb5ffffdfe277c1be02000174830300028008feea05fe8f1fea5790ba64800164000a800000009115fa8b74e05fe87f75fff73999babcac051dc01051298828000c0018409355b9fffff36e62dd7c00002199a28000000000f4d129ffaebaee401c70100001880000080010007efb2dfdabbfac179cca004001108a1020000000efaed666554fd3ffe3bffff7b9e87d4f8c0759ecd82201803804080511c0db26b1ffffc74a67d1fc800081e075430002412cfca281ee7d4fca4751fcd00001e0040208001020feea85f4ff5fa817d1ee48220160090700070088d873a9f9fff72c075dec1000018028000800104027dd7e1f82b8f7f8ae13fff73988380c8c0519c08304b1fff7c34262c13cf48001ee040aca4010306eea05748b1fa017808a10512999aab02c001c40d82281e07d47080751ec, 0x9051a9f9fff32c025d6c7fff7e1f8abcfffdbed3fff739e83c0e8c0519e0d0000180000008001000d304b1fff7c34a62d13c800001e0040200000020feea05f48f1fa81790aad05129f9aeb22c001c602ffffe1ffbfdf7ffefdffff739e8390f8c0719c848220100080400050080cb26b1ffffc74267c1bc00000160010300020008fca201ee0d0fca4710b840000160000200000000587329f9abb72c071cc8b7ddfe9ff6f8fff8ff77fff73988380c8c0519c0100001802800080010409304b1ffffc34a62d17c00000180200000000000f48001ee2c0aca401070100001800000080010007eea05f4ab1fa81790ca00000100080000000000effffe7fd7fff7ffefbfffff7f9fbabcfffdbfd327d53808000884000800a7ddfffff7fbf7faef3f0304301f828042608010f7dd7fff86bafff8be332480000e0008c24000106fff7f7f8bbff7ffae9b26c804148218a010800237dd7f9faab8fff8be530051281982b024000c00ffffffee7d4fdffffbffefa61000100c80050180efaef7fff7cfd3ffe3bf8304906655434262c13cffaed7ee554fdbfff3bfe4800066040ac2400030efeed776df5ff3ffe3bf6eaa0464010f8017808affaed7e67d4fdbfff3ffc82280605547000741acfff7fb8b7cecdfed7ff59115388830000c0019409315fbfff7e35feaff7d8104b08b74c042604134f595fbef74eadfe87f759000008a04004a4010309155fb9bfef07fe87f751011288920a00c001c40d937fbeb7de75fef7ffd90008080744008005164ffffff99fbfdbdbfffcf0b7738003804040509c08b7ffffffff777ffefff0304b011f3c10022c10c6fffff75fbffb5bfefcf0a6a04108b152017808a1b7fff99fbf53dbfffcf00512811aab024000c40, 0x1157a0b00a057e82e1110400190aa1028001040efe6b1ffffcfc267c1bcfee201ee0c0eca4510b0911dfefff7f37ffaff7f7ef32999aabcac051cc0fee281e07d4f880751ecfff739fcbb0f8c0799c802000100000000000000f68001fe870bca429038fdfffe8b7cfcfffd7ff7125129fdabb32c029c48da2281f4ff470807d1ecfff739ec380e8c0519c064800100000880000000e784b1fff7cbc262c13c000001640002000000009b7ffe9bfff57fffffff74d129fdaabaac001c40fca281e47d4f880751ecfff7b9f9ffffac075decd873298838040c0519c0db77b9fffff76e67ddfc8000a1f9f7c30002412cfcf3a9ffffffee475dfcd00001e8040208001020fefbadfdffffac17ddee486201708b1720070088278c56060008d3f8a2139355b9ffffc34e62d97cf4d129ee2c0ace4018707efb2dfcab1fac1798caefaed677d7fff3ffe7bfd873a9e87d470c0759ecfff73999ba8c8c0519c000002188200000000000f48021ffa68aca4010306eea25fdab9fa017808affffde665d7fffffffffd822a1f9ffc7080751ecfff73988380c8c0519c0100001880000080010009304b1fff7c34a62d13c000001880000000000007eea05fc8b1fa817908aeffffe77fffff7ffefffd82281e87d47080751ecfff73998ba1cac0519c0004001000800000000008344b1ffffd36262c13c00000110820000000000f4c001fe8e1aea40103000000100000000000000ffbffeef75efdfffffffd86281f0ff57280751ecdb26b1ffffc74a67d1fcfca201ee3c0eca4511f0feea05f4bb1fa81791cad8732999bab42c051dc027ddfe7fc7fbf7faee3ffff7b9e87d4f8c0759ec80000180300000000100f48081ee754bca42513ceeea85f4ff5fa017c1ae, 0xc82281e07d47000741acfff7b9ffffffee67ddfc9355398838000c0019406caa4600000c919d2283900001ee04024a401030024001748b1320028008900081e07d430802516cfff7b9ffffcfce67d9fcdb2631883804080511c024d94e000038b5982e03d00001ee04024a4010304a2201748b070007808810002199aa80080010407cfbce77cffffffffefff78431ee340aca401130efee35fcbb1fa017818a93553999bab02c001d40db26b1e87d47080751ecffff3dfebf1fee5799fafee20188080c88051080ffeeb5ffffdfea77d1be820001fe8703424280380115fa0170e015a86f45104001988a1028001000d82201e00d07080710a8fff739ffbebeee451df0f4d1298828088c001840f7d5b9fffffbee62dd7c800021ffa682424000300b2ed600514511bfe38f64c001748a1aa0000000d00001e02c0208001060fff7b9ee7d4fce4759fcfca20188380c880511c0ffa6b1ffffcfca67d1fc800081ee75434242413c035d7e1182b035b8ae036ca20164090f8007008810000188280008001040f784b1fff7cbca62d13c0b7ffe77fff777ffeffffeea05fc8b1fa817908af4d12999aab8ac001c40fca281e87d4f880751ecfff739ee3c0ece4519f0800001880000000000007ffffe11fbfdbdbfffcfeeea05fe8f1fe25780ba905129ffaeb26e401c70d82281ee7d474a4751fcffff3dfdbbbfac179dca7ef32988280c8c0518c0ffffbdffffffee77ddfe020021fda38300028008fefb2dffafbfee579cfa748001ec000a880010008104d202544053e86335582201e02907080710c8ffffbdfcff5fac17d9eefee20180380c880511c0ffeeb5ffffdfea77d1fe820081f4f7430002c12cfeea85feff5fea57d1fef48001e4040a88001020, 0x6cea0560091fa017008a7cfb4f80283cbd9d3ec3fca281e07d4f880751ec6ce20000080c800500807cfb2d99aabcac151cc27efb0d748b3fac179ccafca201ee0c0eca4510f06caa0400000c801500821011080000000c00184010516b99aab03d883e410000806645434242403cefeef7fffffff3ffe7bf64800166040ac2400030482281604d47000740ac7efbefffeffffffffefffcaac7fffffffbfff7ff6eea8577cfdfe277c0be6eea05768f1fe25780bad82281e67d474a4751fc8304b1fff7f36262c53c6eea05758bbfa017848af48081ee454bca42503c6eea8574cf5fa017c0ae6eea47778bbff3ffa69b6eeac776cf5ff3ffe2bf6eeac775cbffb1bfe68f6eea47748b3fb19fa68b10596f99aab03d983e4300084600003031982603f48001ee040aca4010306ee201748b0f8007808810512999aa800c001840d82281e07d47080751ec0008c611c3f131bae60f830431ee3402424001306ee20164080e800500801051298828000c001840d82201e03c06080511e00000c20344e053e86635830431fcb30300028108f48001ec000a8800100010512998aa102c001840d82201e03907080711c80008c666454353fae23f83043199b28000000100f48001880008880010006ee201108a1ca0050080d82201803804080511c00008461782b073f8a6138304b1e875430002412cf48001e8040a880010206ee20160090f800700881051298828000c001840fff7b9ffffcfce67d9fcf7843188300888001100087b4e000834359d2ec366800174830b8002800810002199a28008001000d00081e075430802512cffffbdffffdfee77d9feefe63188380c8005018010114a0000201d883e41e48001ee040ac240003000402199aa9020000000, 0x9115388930a00c001d409115b88874400c0059649315398830000c0019409315fb8b74e05fe87f759115fbef74e25fe87f759000808a74404a4051749155398838000c0019409355fbfffff37feaff7d9155fb8b7ce05fe87f759115fb9bf6e05fe87f759115fb8b74e05fe87f75fdb7fbef7defdfef7ffd9115fbeb75e35fea7f7d9115fb8b7ce05fe87f759315b9fff7c34e62d97cf59539ee340ace40197091553999bab02c001d40d937b9e87d470c0759ecd82281ea7d474a4751fc9315b9fff7e34e62dd7cf48081ee744aca405174810410001000000001008304f3fff7c353eae33d6eea04108b1da017808a582280007945080751cc082280607d47000741ec6eea05108b1da017808ad82281807945080751cc882281e07d47000741ec8b7fff99fbf535bfefcf482281607947000741cc182281807945080751cc1b7fff99fbf53dbfffcfdb7fff91fbf53dbfffcf8b7ffff1fff735bfefef4b7fff71fbf735bfefcf1b7fff91fbf53dbfffcf6feeb575fbdfa037c18e8355b9fffff36662cd7c6efb2d75abbfa4178ccaffff7f99babcbdbdbfc303553800000004000800835dfffff7f377faef3f030430118280002080006fff7f758bbfb5bfae8b02480410821020108002135d7f99aab03db8be430051281182b024000c0074800066040aca4010306cea04748b1fa017808a105108118ab02c001c40582280604d47080750ec6eea0500081ca01500827ca20000080c880510c06cea0564081ea01500827cfb0c00083cac151cc27cf32988280c8c0518c0748001880008880010006cea05108a1ca0150082582201802804080510c07cfb6f88283cbd9d3ec37cfb4f88083cbd9d3ec37cfb4f108a3cbd9d3ec3fcfbcfee7d7fffdf7fff, 0xf48001ee2c0aca4010707eea05f4ab1fa81790caf48001ee240aca4010306eea05f4ab1fa017808a9304b1fff7c34a62d13c7eea05f48b1fa817908a8304b1ffffc34262c13cf48001ee0c0aca4010308304b07fd7c34262c13ce480006e040ac24000306eea0474831fa017808ab480008e0408ca4010307480000e0008ca4010106eea04148a1ca01580822480006e040ac2400030f480018e0008ca4010106eea05148a1ca0158082a48001ee040ac2400030a7dd7f9fb2b8f7f8af13f7dd7f9f82b8fff8be13a7dd7fff86baf7f8ae336480016e000ac240001067dd7f7f82baf7f8ae133480018e0008ca40101037dd7f9faab8fff8be5337dd7f9f82b8fff8be136fee357f8b9fe277809a8355b9fff7f36662cd3c6efb2d7d8bbfa4178c8a8304b0ef75c34262c13c8304b077f7c34262c13c6eea04748b1fa017808ac82280607d47000741ec6eea0464091fa017808a83049077d7c34262c13ce4800066040ac24000306eaa0474831fa017808ac82280605547000741acefa69066554fc267c1bc8304b1ee75434262c13c6eea0564090f8017808a6eaa0574830f8017808aefaef7ee754fd3ffe3bf830491ee55434262c13c6eaa0564010f8017808a83049176d7434262c13cefae9466554fc277c1beeca28066554fc24741bc830491e675434262c13cffaed7ee7d4fdbfff3ff6eaa0564090f8017808afff7b9ee7d4fce67d9fcf78491ee554bca62d13cefee9576df5fe277c1bedb2691e67d474a67d1fcfca281e67d4fca4751fc6ea20000000c80050080efaeb5fff7cfc277c1befca281ee554fca4751bc982280807d45080751ec931dfffff7f37ffaff7f915dfffffff37ffaff7f9115b88b74c04e6059749115388a34004e401970, 0x7eea25fdab9fa81790ca6ee22188280c800500809115da0254605fe87f75fca2a1ffffcfca4751fc6ee22199aa8c80050080f48021ee240aca4010306eea25fcab1fa017808ad822a1e87d47080751ec9344b1ffffd36a62d13cfff73988380c8c0519c0100001882800080010409304b1ffffc34a62d17c000001882000000000007eea05fcab1fa81790caeffffe77d7fff7ffefbf7ee20188080c880510808115fa0374e057e86f756cfb4e00083cb59d2ec3ffeeb5ffffdfea77d1be7ee20188080c880510809304b1fff7c34a62d13c7eea05fc8b1fa817908ad82281e87d47080751ec6eea05fc8b1fa017808ad82281e87d47080751ec9344b1ffffd36a62d17cfce281feff5fea4751fc000001000800000000007cbb4e00002c9d9d3ec38344b1ffffc34262c13cf4c001ee0c0aca401030d86281e07d47080751ec8304b1fff7c34262c13cd82281e07d47080751ecfca281ee7d4fca4751fcfca201ee3d0fca4711f8fca201ee3c0eca4511f0035dfe11c3f135baee0f6ca20164080e80050080fca281ee7d4fca4751bcf48081ee7d4bca42517cfeea85f4ff5fa817d1eeeee20180380c8005018011157a0b00a05fe83e51fefbadfdffffac17ddee0b7f7e118ab435bdaec3eee281e07d4f800741acf48001ee340aca401130eeea05f4bb1fa017818a90512999bab02c001d40eeea05f48f1fa01780aafca201ee2d0fca4710f8035dfe11f2f035b8ef47cb26b1ffffc74267c1bcfca201ee0c0eca4510b058732999aab42c051cc0f48001ee050bca4210387ee20180280c880510c08115fa0b54e057e86f350b7ffe11d3f535bfef8f6cfb4e00003cb59d2e83ffeeb5ffffdfea77d1fe7ee20180280c880510c09304b1ffffc34a62d17c, 0x9051a9fffff36e425d7cfca281ee7d4fca4751fcfca281ec7d4f880751ecfca281e87d4f880751ecfca281ee7d4fca4751fcfeea05fe8f1fea5790bad82281ee7d474a4751fceeea05fc8b1fa017808a90512999aab02c001c40d82281e87d47080751ecfefbadffffffee57ddfe7ca201ec290f880710c8fff7b9ffffcfce67d9fc810cd677d7f373fae73ffca281ec7d4f880751ec035d7e1b82b077f8ae13911dfe8b74f07ff87f777ef329fdabbfac079cc8efe6b1ffffcfc267c1bc911dfe9bf7f17ffaff7f7ef329fdaabeac051cc0efe6b1ffffdfe267c1bc911dfeef75e35ffaff7fefe6b1ffffcfc267c1bc911dfe9ff6f07ff8ff777ef329f9abbfac071cc810194e0000303d983e43eee201ee0c0ec24500b0810cd666554353fae33ffee281ee7d4fca4751fcfff7b9ffffffee67ddfcfea281feff4fca47d1fcf68001ee040aca40103012512999aab02c001c40da2281e07d47080751ecfff739ec390f8c0719c86ca20100080c80050080efa6b1ffffcfc267c1bc00000164010300020008935dfe9bf6f07ff8ff777cf329fdabbfac071cc8e784b1fff7cbc262c13c74d12999aab8ac001c40fca281e07d4f880751ecd82281e47d47080751ec278c561782b8f3f8a613fcf329ee3c0ece4519f0eeeaa5fdffdfa017c1ae27dd7e1782b8f7f8ae137efb2dfdab9fac1798caefaed666557ff3ffe7bf9355b9ffffc34e62d97c7efb2dfcab1fac1798cad873a9e87d470c0759ec9355b9ffffd36e62d97c9355b9ffffc34e62d97cf4d129ee2c0ace4018707efb2dfcab1fac1798ca8104d20354e053e867350b2ed611d3f531bfe78ffcf3a9ee7d4fce4759fc6caa4600003cb19d2683ffffbdffffdfee77d9fe7eea25fdab9fa817908a, 0x8304b1ee75434242413c6ee20164090f800700881051298828000c0018406ee20164080e800500806ee201708b1fa00700886ee201108a0c800500806ee20100080c800500806ee20160090f800700886ee20160080e800500806ee20100080c80050080fff7b9ffffcfce67d9fcffa63188380c880511c000594e00003035982e036ea201748b0f8007808810002199aa8008001040087bce11cbf535bfeecfffa6b1e87d4f880751ecfff73988380c8c0519c0000042000000118822011011ca0344e05fe87e751019ce77c7f37ffafe7ffff73999babcac051dc06caac666454fd3ffe2bfffff3dfdbbbfac179dcaf7d539ee3c0ace401970ffff3dfcbb1fac1799cadb77b9e87d470c0759ec24d94e1782b8f7f8ae13ffa6b1ee7d4fca4751fcffa631ee3c0eca4511f0efee35febf1fe25781badb26b1ee7d474a4751fcefee35fdbb9fa017818af784b1ee754bca42513cefeeb5fcff5fa017c1aeffffbdfeff5fee57d9fefee20188380c880511c0ffeeb5ffffdfea77d1fe820081fef7434242c13c01157a0100a015a82e0110400198aa1028001040eee20188080c800500801115fa0170e01da87f45fff7b9ffffffee475dfcfcf32988380c8c0519c08000a1fff7c34242413c030c5600000011b8a2036ce201748b1fa0070088fcf3a9e87d4f8c0759ecfefb2dffafbfee579cfaeeea25ffaf9fe25780bafff7b9ffffffee67ddfc900081ee7d434a42517c035d7e1782b077f8ae136ca20160090f80070088ffa6b1ffffcfca67d1fc035dfe77c7f377faee3ffeea05fcbb1fa81791cafcf32999babcac051dc027dd7e1182b8b5b8ae03fff7b9ee7d4fce4759fc800001883000000001007fff7e118abcbdbdbec3eeea85feff5fe257c1be, 0x9115fb8b7ce05fe87f75fdb7b9ee7d4fce4759fc900000883000080011409304b1fff7c34a62d17c9051a99bfef06e405d74800080025440424041346eea04108a1ca01580826fffff77cffff7ffeebf6eea05108a1ca0158082835d7f99b2b035b8af03135d7f99aab03db8be436ff73900080c84050880effffffffffff7ffefbf7fff7ffdabbfbdbfbecb6fff7f118abcb5bdae836fff3d748b1fa417888afff73999ba8c8c2599c06fee35758b9fa037808a13553999aab02c209c40fff73999babcac051dc08355b9fff7f36662cd3c6efb2d758bbfa4178c8a6fee57748b1fb1bfa28b7ca280664d4fca4750fc7cf30800080c8c0518c0fcf30988380c8c0519c06cea0564091fa017008a1051098828302c001c407ca20188280c880510c07cfb4f88283cbd9d3ec3fca281e87d4f880751ecfca201ee2c0eca4510f0fca281e67d4fca4751fc6ca20000080c80050080fca281ee4d4fca4750fc100000000000080010406efb4f748b3fb59fae8b6caa05748b1fa017808a6ca281664d4fc24740bc6caac777cffff3ffe6bffca281e67d4fca4751fcfca281ee4d4fca4750bc6eea8576cf5fe257c0be830cf7fff7f373fae73f6eea47758bbfb1bfa68b10596f99aab03db8be43efe631ee3c0ec24501b0efe63199ba9ca0050180efe6b1e87d4f800741ac7ef329fdab8f8c0798c87ef329ec280e8c0518c07ef329e8290f8c0718c8fca281ee7d4fca4751fcfca201ec390f880711c8fca20188380c880511c0eca281ee7d4fc24741bc6ee201748b0f8007808810512999aa800c00184010512999aa902c0018406ee201748b1fa00780886ee201748b0f8007808810512999aa800c0018406ee201748a1ea00500800008461182b031b8a603, 0x6ca201ec290f800700887ee20188280c880510c08115fa0354e057e86f357ca201ec090f880710887cf32988280c8c0518c0830cd602544053f8e3377ca20188280c880510c0ffa6b1ffffcfca67d1fc835dfe13d6f077f8ef37fff7b9ee7d4fce4759fc00594e1182b035b8ae036ea20164090f80070088030c561182b031b8a6036ce20164090f80070088fca2a1ee7d4fca4751fc6cfb4e00003cb59d2e83ffeeb5ffffdfea77d1fe7cfb4e118abcbdbdbec3efeeb5feff5fe257c1be9355b9fffff36e425d7c6ca20164090f80070088efe6b1ffffcfc267c1bc911dfe9bf6f07ff8ff777ef329fdabbfac071cc86ca20100080c80050080fea281ee7d4fca4751fcfce281ee7d4fca4751fc6ea20100080c80050080915dfe8b74f07ff87f777ef329fdabbfac079cc86ce20100080c80050080efe6b1ffffdfe267c1bc931dfe8b74e05ff8ff77fff7b9ffffffee67ddfcefa6b1ffffcfc267c1bc935dfefff7f37ffaff7f7cf32999aabcac051cc09355b9ffffc34e62d97c7efb2dfcab1fac1798caefaed677d7fff3ffe7bfeca281e47d4f800741ac7ca201e4290f880710c88304b077d7c34262c13c6eea0474831fa017808aeca28066554fc24741bcefa69066554fc24741bcffa61188380c880511c0830491ee75434262c13c6eaa0564090f8017808a9355b9ee7d434e62d97cffa691ee7d4fca67d1fcfca281e67d4fca4751fc6ca20064010f80070088fca281ee554fca4751bc9355388830000c001940935dfffff7f37ffaff7f935dff9bfef07ff8ff77900080ee75434a42517c9115b88a74404e4059749104b08b74c04a605174900081ee75434a42517c9011a88b74e04e405d749115fbef75e35fea7f7d9000818a7c404a405174, 0xfff73999babcac051dc0fcf32999babcac051dc0fff7b9ffffcfce67d9fcffa6b1ffffcfca67d1fcffa6b1ffffcfca67d1fc7ef32999aabcac051cc0efe6b1ffffdfe267c1bcefe6b1ffffcfc267c1bcefa6b1ffffcfc267c1bc830cd666554353fae33f10594e0000303d983e43fff7b9ffffffee67ddfc7ff73988280c8c0518c07cf32999aabcac051cc0eca281ee7d4fc24741bc7ca281ee6d4fca4750fc935d7e99b2b03db8bf43efe6b1ee7d4fc24741bcece2a1ffffdfe24741bc7ef329ec290f8c0718c87ea221fdab8f880790c89355b9ee7d434e42597c6ee201748b0f8007808810512999aa800c0018408304b1fef7434242c13c10512998aa102c0018408304b1fff7c34242413c6ee201748b1fa00700886ee20164090f800700881051298828000c0018406ee20100080c800500806ee201748b1fa00780886ea201748b0f800780886ce201108a1ca00500806ca201748b0f80070088eeeaa5ffffdfe257c1befeea85feff5fea57d1feeeea05fcbb1fa017818a90512999bab02c001d40eee281ee7d4fc24741bcefa631ec390f800701887cf329ec290f8c0718c87eea25fdab9fa81790ca6ca221fdab8f800700889344b1ffffd36a62d17c7ee20188280c880510c09304b1ffffc34a62d17c7eea05fcab1fa81790ca6eea05fcab1fa017808a8304b1ffffc34262c13cfca281ee7d4fca4751fceca281ee7d4fc24741bceca201ec390f80070188eca201ee0d0fc24700b8efa63188380c8005018010594e0000303d983e43eee20188380c8005018011157a0100a01da83e41fefbadffffffee57ddfeeca20188380c80050180135d7e1182b03db8be43fcf3a9ffffffee475dfc7ca201ec290f880710c87ca20188280c880510c0]
def NW : Nat := 832
def DR : List Nat := [0x1e000801405f005017805c05d017003805c00a017000801403b00500e803803900e003803800a00e001809c09d027003c09c00b027001c09c00300501cc01407200401cc01007201c01c407000601c000801405700501580100570040158054055015002805400200500cc01403200400cc01003200c00c403000a00c0018010093024024409000b024001c090003005022c01408a022022408800b022001c088003005013c01404e004013c01004e003013c00c04e013013404c00200500ac01402a00400ac01002a00300ac00c02a00a00a402800600401fc00c07f01f01f407c00701f000c01407700501d800c07701d01d407400701d000c01406f00501b801006f00401b806c06d01b001c06c003005008c014022004008c010022003008c00c022002008c0080220080084010063003018c0080630180184060003005016c01405a003016c00805b0160164058003005014c014052004014c010052002014c050051014000c01404b005012801004b004012800c04b0030128048049012000c01003f00300fc00803f00100fc03c03d00500dc01403600300dc00803700100dc03403500500bc01402e00400bc01002e00200bc00402f00b00b40140270050098010027004009800c0270030098004027009009401401f005007801001f004007800c01f003007800801f002007801c01d005006c01401a004006c01001a003006c00c01a002006c00801a001006c00401a005011c014046004011c010046003011c00c046002011c008046000011c00004600501ac01406a00401ac01006a00301ac00c06a00101ac00406a00001ac00006a005021c014086004021c010086002021c008086001021c004086000021c000086005026c01409a003026c00c09a002026c00809a001026c00409a000026c00009a004029c0100a6003029c00c0a6002029c0080a6001029c0040a6000029c0000a600500540140130050048010011005003c01400e004003c01000e003003401400b005002801000b004002800c00b0030028008009005001c014006004001c010006003001c00c006002001c00800600100140140030050008010003004000800c003003000800800300200080040030010008000001000000000000000000000000000000000000000, 0x20f3c01426a09a09a403005b01f016c00c27300209cc2700030040e8c0143670050d980103670040d980083670d90d9401424e0930934254255095002c07c053004096c00825b096000c008253094000c0102fb00c012c03004a08e08e401023f00308fc23c00300408bc22c00300311fc00c457003110c21c21d087002800c3ff0030f9c0083e70050808200201080001c20420501f00dc00c20b002082c00420b00207ac00c31b07207240101d7003075c0041d7003073c0141a206806841a81a906c06c41b000b01f007c0101b700306dc0081b700306bc0081af004069c0081a7004067c00c19f004066800c19a002066800c1be00307e80081fa003084819400e065002818c00e027006c09001b022006c00c17e01b006c00c176018006c05001b002062c01017300205cc01022a004092800824a000092800826600409f800c27e00209f800027e028011816c01205b002816400a027011c01015e057002801015601e0118030046004053800c14f0020538014163003058c008163000058c00015b0050548010153003052c0002ba0040bbc0042ef02801a809406a01901a804006a00504f809c06b02201ac03006a00504b801012f01801ac05806b01401ac00c12700d01ac01c06b004050c00c143001050c00014300004cc01012b003048c01431e0040c7c0083460000d1800035e047002811c002045000809c0870430008104002018021c03c08700d021c024087007021c008113004040c0081030050dbc01436e0040dbc01036e0020dbc00836e0010dbc00436e0030f280083ca0010f280003ca03d002803009a03b002804c09a005037800c0de00203780dc002018026c05009b012026c00c0d7002035801c09b00003ac0140e2001038c0080db003034c0083f2005102800440b00c02980100bf00302f80bc00200202dc00c0af002032c0080c3000030c0100b300202cc00c0ab00202ac00843f002114c00847b002123c00448f02802840a000e02800280a00060280008094095025004809400a0250018094002020020408001202000380800060200008064065019004806400e01900280640020100104040012010003804000a010001801408f005023808c08d023002808c006023000801407b00501e807807901e0038078006, 0xc09a80147ca1f21f2403024e005217885c85d00523480108d3234234499c003263263498c00a203203480c00a1fa000c7d07d11f4002c9fc9fd27f002c9fc00700c12180109fb27e27e49f800700c111887c0031e1000c0149ca27227249c80070052508010943250250405c36b00421bc86c86d21b001c0109f700227dc9f49f50da00dc36801f0041f180087c600c09f837c04600518e801063a18e002806016318b000c00067300c054800c66b0052188010863001218c0302ee0df01a837406a04f00c829c06a0dc01ac03012e0d901ac03014300517a80105eb00117ac03031e002241800891f157002809c36f0180dbc01454e004153c54c00701f0dbc00855b005154c008553001154c014543004150c008543002251c0303ca0df0268014502140002850000600c037836409b146000c00c51300014fc0300e200314cc03040a002273c4c000a00c02f83680a7133000c00c4cb002135c010a03002280c004a0302501e806407a01001e80a004e025013804004e02800c808003201900c807803210a002842800610400183f800a0f800283e00060e6002837c37d0df004837c00a0df001834c00a0ab002827400a097002820c00a07d00281b800a0050ddc0143760dd0dd437400a0dd00183c43c5109000c01432e0cb0cb43c03c1103103440c0070ef0ef43bc00b0fd003c3f400b0fd000c3b83b90ee003c3dc00f11d002c474003113002c43800f10e002c0143070050c180103070040c183043050c100180143420d00d0401429f0050a7801029e0a70a7429c00a0e5000c33c00b0e3002c05c03301700c83503510d4002801037b0de0de437800b0de001c3383390050dcc0143720dc0dc437000b0dc001c488003117000c448003101000c3ec00b0fb000c34800b0d2001c34800300c013c03004e0040ccc3303310c8000c2b02b1121121448400700411cc47047111c001c010447111111401043310c10c44300070bd0bd408807f0ba0ba403007f01701fc0300770030b7c2dc0070b7000c01436b0050da801036b0040da83683690da001c0102c70b1001c2c40030af000c2782790030aac0082a30910914008483120120401046f00211bc46c003004116c01042f00310bc00842f0a00a0428428500c018c2882890a2002c00841b, 0x309001cc100070042fbc010c030042f9cb9000700431ec010b870042e7cb6cb6d2dd2dd4b740070052b28004a7b13400c80304c6299299437c07a01e0a7837c04e0dd013837c05e27500289d400625c0048970006254004895000a243002890c0061f6002893000a248002891400a1fc002894800b24b002c90800b242001c37007f0270dac368063002271c36805b004257c07c3670041f5c0087d70021f3c0107930cb00c82f40320f000c80781ca00521a88688690052408900901240001c014a222882884a2000700c0a080302ea]
def PW : Nat := 80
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
  | 4 => 72
  | 5 => 1139
  | 6 => 2390
  | 7 => 1069
  | 8 => 50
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
  | 4 => [0xa200c0ba8180000b80618940c00000080c2eb0400000065e0529200000c3320268180000019f00660800000037cb762400000002e547220000172990290980000b80609dc0c00000037cb6f0400000067a0191200001700c16f81800000000197e44000000a604d5240005320220528300026a01700c8180b80605d01481000000005ca66240000006600529200000000c33ac100000015187e48800063005c030460005ba0180521300000c13b0fc8180000b8060c8c0c000000a640a52400002e0185b7030000bd0ef00c8180016e806008c0c000000cfc033040000005320238200000c2db029418000000a39518c800005c0302ea060000000006619100001700c13681800000198814a48000000cdc032240000005ba019120000000df2fb4900000b85d06dc0c000000000a672200002e0186010300000033c00c8900000019a006448000000b7436e240000000185b7820000002630bd89000000167006488000000000cc7220005ba0185b70300000c0ba0fc8180000019d806448000000b6c36f040000005ba445120002990260290980019a00616dc0c00005c03088e0600001842e0b10300000033800c89000000006199608000000ce40322400001842e06f030000002222dbc1000000006199a48000000a6409a240324dc02e0180400000000c336c100000019986da48000000030cd6240000185b604d03]
  | 5 => [0xd500c013c180000000615fe480000000306766400002e0181751300000000c2ee99000000006186e480000000309572400001842e04d1300000000c165c900006f86d13ee0c000000030b6f4400001842e1b38300001700c0388980000000618b648000630030045460000000005bb590000df0da0268980000d06d81344c000000cb40332400059a0220b1230000000f000cc90001778fa00644c00005c030a26460000000183479201901700c01382000006097014a4c06405c0300a4480000001be4379201700c0ba01f820000000c180664800086803004706000018022323830000a200c0138980005e806014a4c0002880300a4660000004a01b79200009500c0da8980000000618ae48000000ba80332400000001803f9200001700c1028980000000614d6480780300980a428000000018609920000002a102699000000006180e4800003004c9f7060000184fa052a301e01700c1008200b80600882a41000036804436f060000004c60279200000c013026898000e500600fc4c00000098c0a5640000004420199200000c0260291980000b86c86dc8c0000000309b72400003c3e80191300000c0da0fc89800006040008e0c0000305e80a52600003c018241830000001f400c9900000000014fec40000000300bf240000000a01b79200000000c142990000000061616480000003bc36f440000003800193200000000c120d100000006806de4800000003052f2400002e0181750b00000000c128c90000000060bae480000009a80332400000054004d3200000000c1c399000000101809e4800000055c36b24000000406052b200005b01700c9180000600982a60c0000302e80a52600002e01810b2300000000c2dbe100000018d80664800005c900032260005ba01803f13000000133132c900000601c014a4c000000a98031640000000181b59200000000c30ac900000007806de480000940303312600017a018023830000a200c0119180000608e01344c0000000305df240000005a00193200000000c308c90000000060a764800000003049b2400002e0181271300000000c2c3c900f00600881341000005c0308d22600011c01803f1300000000c299c900000a80605d60c00000007c36f240000000186439200000000c149c900000b8060f944c00000098c047440000000183ab9200000c011026918000000bc0066480000304080a5260000180222f58300000c197011c180000000609be48000000acc033240000000005b7c9000000000296d880000986d81344c00003012c31f060001b604c0523300c0110540294200000016e8064680000006300316400000005e533920000002cd0589900600882c00d4100000007d036e6400002e0184fd1300000002f0dbc90000000001675a4000b7403036a26000000474019920000001200dbd100000b8060a9c4c00000086803324000000406023a200000000c191c900000605d008e0c0000006900326400000046e019a200000000c1d3c900000000014ce640000000306cb2400052c05e0529300000c2720268980000600881c60c0000000306d72400002e09e0191300000000c2f4c90000000061726480003c03bc03306000000000001f800000c013085c180005100600b48c0005b003006a2602e01803e1b30400000000c1cdc9000120006014a4c00023803036a260005bc02e0191300006c00c01a8980000b80602a44c00000036836f240000002e20199200000000c2dbc90000000060406480003bc03007f0600000001841d9200000000c2c4c900000016d0064c8000000b80033240000000005cbb10000000ba0fca5000006049814a4c000000030cb3240000180222058300000c01f0504980000611a014a4c00003026809a260000000005cdb100000000c202990000000060e7e4800004436c09a460000183e40529300000c2db01fc180c80f00b80641032c05c0300a4280000005661b79200000c0d90fc9180000018c006648000078288032260004fe0180351300001700c1d68980000606601344c0000000304bb2400003202e019230000000bd00cc90000060ca008c8c0000002880326400002e0184af2301700c0da0d98200000613f014a4c0000780309f70600001852a0529300000c0ba008c180000b8a986dc4c00000086836f240000182a60529300001700c21b8980000000615d64800000098c07b2400000001834b9200001e00c02689800000006114e4800003009852226000480018023830000000df218c900000000613ee880003bc03036b0600009e0180529300000c18a011c18000000060bfe4800000000098f6200000001804d3200c01f0260290a00000000613c648000000030c83240000000182f59200000000c2dbc50000000060cbe480000301a009a260000000183e19200001900c217c180000602a014a4c06405c3f4030480180260220b10400000c093011c180600882c0148900007d003007e26000000018537920000000800dbc900b80600d0148500000308d0047060000185b61b583, 0x8e00c02919800000006106e8800000004c36f240000001b6052b200000026327f9900000b806186c4c0000000309af2400000001854f3200000c13f0268980000b8060a8c8c0000008605eb240000000185d19200000c02613c898000000060bce48000000aac0326400001854804d2300010300c011c180600d0130148500003c005c032260000002d20199200c02f0110294200000013500bd280007d003006a260000000184e59200000c288011c180000b85d01492c00003043009a260000184a00529300000000c324c900000609000d60c00005c03007e260000000186259200001e09500c898000000060c3e480000004b0032640000182560529300000030700cc900011080b80644c000000030a73240181b40220528400001700c26d898000000f30064c805c03004c366080000002381b79201700c0d90291200000004a8064c8000000708033240183140220b10401901700c1118200000f00886de0c000000030bfb240000000183f79200001700c02f8980000000604d6480000780303f2260001de0180278300000c05002949800047006008c8c000030484483060000000184f9920000ef00c029518000001048064c8000000bbc033240000000221b7a20000d000c029498000000060c1648000000c08033240000000185ef92000000299029690000000061866480000000303f2640000000185b78200000000c2e9c900000608881344c03004406809a080000000181999200000018c0173500000b98d80644c000000af814324000000528019320000171510db918000000060ea648000000030607240000005561b73200001700c0da8980000006d09ae480000300dc3f2460000000182b59200000000c284c900000009d87e5280000782200322600003c09e019130000f000c0294980000000b8c8d2800000003068a6400001818e04d1300000000c298c9000006128008e0c000000b440316400002e0181752300000001e00cc90000000060cf648000030b649f706000000018291920000001bb00c9900000013906de48000000000aa36200002e03e1b71300000000000cd880000600f814a4c0005e005c032260001440181411300000000c27ac900000614d014a4c0000000301a32403219602e0190400000c13a026898000000e50064c803004c0980a42800000049c0199200000023800cc90000000061784c800000025436e640180220b00a90400000c011050c180000b85d00350c000bb49fc032260000000182e79200000031a00cc90000000818066480003400300470600001814004d130000000002ccd88000fa006009c4c00000026836f24000000018333a20001f400c02919800006017814a4c0000300dc0e22600002e4740191300021a01700c8980000600989060c0000304800a5460000004500199200000000c1a0c900006580601344c000000030a23240000001b61f93200000032500c9900000005e877d28000000030603240000001981b7920000000002a3d8800078006008e0c000000b7403264000000018459920001331320294980000000616be4800000080c2832400002e1b41b71300000c0da029498000000060fce4800000037c8d3240004fe0184fd1300000c18a0588980000b80604044c06405c03006a0800002e0181754300001e08e00c8980000b806138c8c00000007836f2400001803e0238300000026600cc900005100600d44c0000000304ef2400000026801992000000000299d880000600c02c48c0000002380326400002e1aa0192300000c299029498000000ca80668800000000036f620000000183c73200001f0db0294980000012e806648000000c5c0332401802602204d0400000c04b0268980000003406de480300440980a448000000018249a200000031c00cc900000610c01344c0000309f406b0600002e0182292300000000c29ec900000000617964800000098c06b2400001803404d13000000296029590000000061946880007d00300464600001805e023830000001030dbc9000000006117e480002f405c0322600005e5320529300000000c2bdc900000000015b6c400000005c2ea9400005e1b60529300000000c250c90000000060ffe480000302ec09a2600001806e28e3300021a00c0294980000000b89b528000000a2036f2403c02e0181b30400001700c27d9180000014c814a680000000304af240000004060359200000026e00cc900000601b80c48c00003048409a260000004c602f3200000c0da011c180000016e806548000000000ad76200002e0186411300001700c0d9918000000060e2e4800005c0305ea2600012a01803f1300001e0ef00cc18000000060f7e48000b40030046460000000182df920000da0db0294980000602c02a44c0000000301432400001854a04d1300000000c2d5990000000778066880000302000a5260000001a00199200001f0110dbc180000000014cf440000300dc5162600000011c1b73200000000c172c900000600f87e44c000000030a372400000002e40732, 0x580db990000000dc8064c800000028880e640000000185659200000000c20bc9000000006050648000000030b63440000000182539200000030e00c990000000ef8064c800000037c943240000000183799200009500c01a898000f100600fc4c000000030a07240000004064fba20000170ba021858000001560062c8000030b6c86f060000001960199200006c00c01f8980000001b951cc800003085c0470600000040604d3200000c18f0119180000b80613944c0000302e809a2600052e05e0529300000000c323c900000008886de4800037c368047060000220341b78300000c0260388980000600d07e44c00000003071b2400000017413dc20000000dd27dd10000000060e4688000000030a0f2400000018e1b79200000c11c0294980b8060148160900303680441620800000006e1b73200000000c2c7c9000000006149688000000000b2b6203c0180220528400001700c09a8980000601308144c0009fc03007e26000000532052920000170110db91800000006143e4800003004c047060000000180979200000c0110295180000011110de480000000308632400000001843da200024801e00c8980600882a01341000000003006b240000261b60529300001700c0589180000011500664800000003049f240001be0181989300001700c0cc898000001268066480001b003036a260000005641b79200000000c28cc900000017c00664800000028036f240000000185639200001700c2848980000610b80b60c00000003064f240000000186539200000000c0bbc90c600600882c0900008042880322600003c02e019130000002ac0db5900000006586de48000000030b17240000001b45019200000000c2add1000000006108648000000030caf240000184e40529300000000c121c900000000b8064c8000000030b3f2402e01803e0521400000000c17ec900012000601344c00036c0980e22600002e0180d11300000c01f0588980000608e008e0c00003051c098660000005d80193200012c00c0291980013f80606d44c00029c0302eb0600002e0183212300000c18d011c1800000006152e4800005c0300de4600012a0180271300000c196011c180000000b89dd2800003024c09a2600012a0180523300000031900cd100008180b80644c0000308d009a2602e01805e0521400000c09a0294980000607e09c44c0000307c809a260000260221b78300000004b0dbc900000886d814a8c00000003085f240000004301b79200000000c18f9900000b80614444c00023803006a26000000018645a200000c0130fc8986580b80606cc100000303f00a4660000000185a5a20000000df0dac900000000d06de480000000309a74400001828a04d1300000017d00cc900001400606624c0000303300a5260000181740318300000c27e27dc180000600f81bc4c000000ac436f240000184fc04d1300000000c2b7c900000000617e6480000000305db2402e0181b4052140000da029135498000000060e0e4800005c0302ea0600002e0183e3230000000bb0dbc90000060a981344c000030368162260000184e40238300000c2980294980000f00b86dc4c05c03007c046080000000184019200026601700c8980000f006014a4c00085803007e26000000018271920000000002a1d880000015e006648000000ab436f440000000183d59200004f00c0268980000009086de480000003748d32400000002e1b73200000c011187c180000016080664800000003004f240000000185ad9200000000c02959000006034014a4c00000005c5be940000000182873200000c0540268980004a806008c8c0000000306fb2400000001864da20000000a7234c90000000f58064c805c03036406a080000000183759200000000c1ee9900000604d008e0c00000037c86b2400000000057db100000000c1419900000000616fe480000a040c031260002060180529300001e00c038898000c600602c0cc000000000a8362000000018607920000190a200c9180000b80612844c000000a5c0bf240001de0180358300000c0110fc9180000606d01bc4c00000085c36f240000000185453200000c0cc011c1800000116806648000030a200a52600000001860d9200026e01700c8980000016e806448000000030c2f240000000005e3b100000c01f1c8c180b80606d008c10000000c9c0326400000001824b9200000000c11cc900000b80601648c000000030747240000181760a09300000000c2dcc900000000618fe48000000adc36f240005a2018022a300001e00c011c18000000060c6e480000009580332400000060a019920001530db026898000000060cb64800005c0301422600002e1de01923000000299029c900000610d81344c000000000a672200002e1a00191300000029000cc9000000006008e8800007836c0a52601803e0220528400000000c2e2c900018700606d44c0004d00300a52600001843c03f8300027f00c27d91800047006009c4c0000301a004706000000532052b2, 0xc0da0110268200b8060098148500000a03bc032460000000185719200000000c225c900000017680664800054c04436f060000180260b11300000000c093c900000017280fe480000301600a4660003da12a0191300000c21b011c180000015a06de4800005c030282260000000184699200000c12f0294980000602801344c000000b9807f240000004c61dfa20000ef00c0269180000800606624c000000000bcf620000001b6205920000d000c026898000000060f96480009fc0300464600000001842ba20000cb01700c898000001060064c800004415036f0600000001828b9200000c0de2dbc180000007885ec680000304440a52603202e01803f0400c01101a0294200000610709060c00028803007e260000002b20193200000000c27ec90000001318786480003c003009a260003840d80191300000000c1fdc900000000614ae48000000030c77240000000182d1920000002a1037990000000060ece48000000abc0316400017a04e0191300000000c153c9000006086008e0c00003031c0a5260001ba02e1b32300000c0130378980000015806de480000300dc0a46600048a0180278300000000c314c900000b80605d60c0000304c40a52600001803e4fb8300000019800c99000000027806648000000aa836f240000004c603f9200000c01f0268980f00600882c41000000090036f240000003da0199201700c0130118200000b806025c4c00005c29c3664602e018022052240000002de00cc900000006f929ac800005c0308622600049802e1b32300000000c054c900010d00606e44c000030044162460001440182412300000000c2f9c900000c80607e48c00005c03006a260000000185739200000029100cc900000014b814ac8000000a800de640000001261b79200000c1920119180000011a06de480000302800a52600001805e04d1301901700c0da8200000010180fe480000781b0032260000001be4e59200000032a00c9900000c93700b92c0000304a40a52600002e0181771300000c120026918000000f906de480000006180332400001829604d1300000016c00c990000000f10064c800028803036a26000018222023830000002cd011d100006580b86dc4c00000054c36b240000000d80193200000022400cc9000065806014a4c0000000306bf240000000005ebb100001700c1218980003600603444c00000003075b240000181b44fb8300000000c1b799000006008863e0c0000000307b3240000005ba0199200c0260380290a00000013186d648000a98030098660000181b404d1300000027e0dbc900000601b808c8c0000009a00332400000055e1b6b20000001530dbc900000000610de480007d805c032460000000184939200001e27f00c8980000002786de4800007c36c09a2600001829204d1300000027f00c9900000000615764805c0307c83660800002e01842f1300000000c13fc9006009808814a1000003012c0a52600000001851d9200000c0112cbc180000010186d64800000015036f24000018430052930000110580db918000000060d0cc80000000304f3240001be02e1b51300001701a0db898000000061526880000300680a5260000181400238300000030900cc900001410d00644c0000000308cb240000000185f59200000000c26cc900000000017b6c400000003073b440000000185c39200000000c22ec9000065806008e0c0000000304332400043401804d1300000c0bb0294980000015f00d64807805c0300a4280005ba0184371300001700c1388980000003606dcc8000000c4c0326400003c0180b1130000002632f4c900600881301c41000005c03004e260000182420529300001700c029198000000be006648000000030162640001b41b604d1300000000c293c9000000006097e48000b680309f64600001810004d1300000000c1929900000010d86de4800003085407f06000018096023830000000df288c900000600890c60c00000003089b240000000184479200000027f0db9900000015706de480000000304472400000000059bb100000c01101ac18000000060bde480000002f43baa40000001441754a00000c21702949800000006143688000000030b532400003c01806f1300000000c276c900006f86d014a4c00006836c0a5260001b003c019130001f400c1f289800000006187e4800003064c0470600000001818f920000000002d3d880000b80608e44c0000300442ef060000000185fb9200000000c16ac900000000601bcc80002f403009a2603202e0181bc2400000000c131c900f00b806008c10000288030366460000000184f79200000010c0dbc900000000616ce4800032c0303f2260000182420238300001700c01191800006167808e0c000000858032640000184fa04d2300001900c0cc4980600f80882c4100009a03bc033060000004c604d320000170130db8980000000609d64800005c36c0a46600000000052fb100000c01302949800000006165e480000305e809a2600000001827d32, 0x600f89060c00000007880f2400017a01c0191300000000c2c6c900000602c00d44c00008c2f4032260000001421758a0000001f700c9900000000610364800040c03009a260000183e4023830000002f60179900000601780fa4c00000003089f240000000185ff920000dd0bd00c89800000000101ec400000005c88e9401805e04c052140cb01700c0118200000b80608644c000000a3c033240000000181759200000000c2e7c900000000615de48000000cb80332400000001826d9200000000c14dd100000614401344c0003bc030372460000006220193200000000c038c9000036006009c4c0001b00300a466000000018581920000df27f0da8980016e80606f44c0000000308af24000000018505a200000c27e011c180000000618f64800006405c36e4600000054604d3200000c153011c180000005e86de4800000028836e640000000185699200c0da0260290a00000006d0bd64800013c03040a260000004441b59200000000c205c90000000060ac648000660030046460002a61b60529300004f00c011c180000f06d81344c00000003040b240000184360529300000000c310c900600f8088134100000300dc06a2600001827604d1300000000c1fec90000fa00606d44c00000037c85f240000005900199200000027d0dbd100004a806049c4c000030368483060000000185c7920000000db0269900000600882a60c0000000309e7240004fe0180271300001700c1118980b80600880d4100000005e836f240004fe0180523300000000c1e8c900000601314f44c0000008cc033240000001ba5119200000020800c99000000006164e4800000003066f2400002e01818f1300000000c1949900000602d02c48c000618030047060000000185619200001724500c9180000014b017e4800003004c12f060000184a004d1300000000c2a9c900000005d06de48000000000a77620000d80180232300001e00c285c18000000061556480000304300a5260000000184ef9200000000c2ebc9000000120006648000000984033240000001b6071920000002032f2c9000000006180648000000030a17440000000183159200000025f00cc90000000060a3ac8000000030bef2400000040201992]
  | 6 => [0x170daad00000608e6680000dc3f2d40000002b5d9000000284ec80600d0bd64c00040c033a403e00c023c300001e088ad00000f027d680003c00a5b403c01802d930d000c022c980600580d64c00000068af200002607f9a0000c7026ad00f006008e2c000868033240000e8019b200003f0295d006017814b4c00099c05e7400011c00d7200c0dc0269980000b85d5a800000007bb20000184a1b200000c0f5d90000408134e837c0309f74600000033dd900c02902c59800007040ec807803002326000000291d900000c07fd900000600b6c8000560087340000003777900009e021d90ba00600d64c05c0300366600000040fb900000c011d500000614474837c03009a660000422059a0000a100cd900f006003e4c01818006b26000000001f800000c108d900000f814b68000350927a400003e07dd200006a01fcd0000060046c837c030379660002f002f5a0000a20a0ad000006039ec80000009ebb2000462027d201700c0de9980300d01354c0300d409a660000261b79a000000068ec80000886dec80bc4cc0a53600001813fb201700c0fa9980006d814ae8044150087160181b4023a300000019af8800006003ec800036836f2403219602f4b02500c11cc980b806009e4c0004e809ab402e018052b30000001cabc80981301496c0301a001f260181b4052d300000024eec80000011c764000030203240000c2027d200000c04dd900b806005ccc078030027260000c2052f200000c058d90000080396c8044160152960000220a1ca01e00c006c98060050134cc0000302b3640000002e7d900000c055d90000000d46e400003014364000000207d90000d0011e500000f06df4800028009ab40180220a5a300c01f011e180601100fe4c000000667d20001a0019b200000c009d900600980968c0940300474600005e052da000037038ad0000470065c803004436f4600003c1439a00000c006d900000b91d56800004c4839402e00c0c1330001200297500000006dfc40000008a3b2000000341d90eb01e00cc98000061396680004740336401804c06d330000cb026ad00000014476405c03007e360000181d3b20000dd0dcd900e0060134cc06403006346000000143b90e401700c998000758066c800003019b64000000301d900c01a026a980006f86eec80003c00479403202e0192300000022cec800067010ec8000030947640001a8043b200c093014c980001f808ea800036c54b6400000c0a1d20000f000cd900007780378800003041b6400017a019920000a200c9900004380fe680003680a5b400012a0193a0000001f9ec800068003748000628162b403c01803f9300000c190d900000b84056800003020b640002ae019b2000093021cd00c80b80d52c00007823ab40001be14fb200000c250e900013a0066c80000300df6401803e1639300000c0c8d900000604d66800007c0479403c01804d130000d800cd90000001337640000302b76401805205cb30000a201aad00000009df640003b809ae400002c1b7b200000c08fd900000009a76400003007f640000002cff100000c27dd100000c02c5a800000023af20000221b7aa00c01300dc981000600fe4c0a003009a6601801a052b30000170d5b50000000cafa40300980a6660000004c7b10000001e3bc80f00601264c00003009a640000004bbd900c02603c9980000607e4e805403007f2600008a019b201700c011d180000406dec804c04409a960500181bcb30cb0170218d800025813568030368047860181bc0279300000c086d90088130149ac03004806b26000000249e900000c041d90000060bd6480303780a5660180441b5930000f0006e900b80606cd8c000184047c404001803eb300006001acd00000b88a5a803004c09a6600000e1b7b200c00f01ac980001f8036c80000303333400014013dd200000c024d90000d180374800006809ab40000e404d3a0000ac01fe900b80606d46c0000bc0479401802601793, 0xc01a0dbc9800050809e680009b805eb4000142052ba00000c0ccd900004a8035c80000006cf72000000425f100001f1c8e500007800664800007821f3400000024bd900024600cd900000008e76405c03036a6600002e0596a0000001d1ec80001b8a34e80000f403364000000389b900009a006e90000000c5ee4000030247640001dc03fd20000bb0506d000000043ee40002000873400003c023ca00000018dec80000604cec800003030b6403c01803b33000000256ec80004d8066c80a003007f2600000032dd900c016011d180000b8285680000780336400007e0359a0000170efb500600f814e4c0800780332600001803f9200000c272e900600506d64c0000183f2e400047e019b20000170d0ad000006058ec803006c09a66000000521d900c0130c8c9800000008fa405c03007ea605004e019330000f10269d00f808814b2c000398033640004b6019b201e01500cc9806004008e8c0000dc512e404a02e0193300c01301fc980009a014b6800003035f6400019800dd200021e01fe5000047009d680001a00479401803e052b301700c0db998000100066c80002380a4f400001842f9a00c01f026c98000060a86c8000000837d201804204d3300c007011d180003900fe68000030123640000180d1b200c013026898000718066c80300980a46600002a019b200000012adc80000608cec80000009afb20004c604fb202700c0269980006f86d66800006836f3400027e04d5a00001e0ace900e00606d64c0001940336403c2060199300c011058d180610b86d64c000254032e40180480279300002613cad0000000bcf6405c03006b26018048052b300000c04ad900602a808e8c0007d003264000206023ca00c02f029c980d01301496c06405c086560180e41b59300001e006e900007800bd680000300bf24000000159f100006101ae901400609068c00008c33b640000180dbb200000012df88000000b4f6400005c0fe74000206019b200000c09ae9006004808e8c0000304834400003c3b19a0000bd021cd017808814b2c0002880867403201804d3300c006011d180007e8066c8078030a232601805e052b30000110dbf10000000037c4000000877e200002e4737201f0060296980001106dec806403037966000018131b2000000272ec80f006008e4c00043009ab40000003b1b9000068006e900f006014a6c0000303f2e403c04204d1b00c01402699800050808ea800048006b9400002e03f5a00000c288d90000360066c800005c36e74000018199d200000c013cd000006008ec8000204203340500181b59300000c0295d00000601f6c8000078256b400004204d3a000000187ec82880600d64c0303680a7260000002597900000c0f4d9000095814b6800003036b2401814a02793000161021d900b80606d54c00007c247a400044202f5a0001a8006d900000b936d6800040c01ba40000003cd79000017061b90000060656c803004c36b2600000012b790000001c2ec8c500882c52c030044643460181b4052b3019017111a5800006016ec803036809b2605e00c052d300c09a016c9800000109fc40001c836b3400001820fb200001e00ce90000000fdf640003240336400002e05f5a00000009aec80000f06dec803007c0474600003c1f95a0000ef013e5000028014b68000238046d400003e1b792000121120e50000000e4ee40000009f3b20001de052ea000000209bc8000508036c8000000033e20001a0052da00c011026918000000c176403007c0a5a6000264052f202500c013c980005d010e6803003406b260000001f97900000024af8812806014acc00008036f640180261b79300000c068e900800608664c00036c543640181b6052b300027f00cd9006012008e8c00005436f6400022204d5a01101a026a580606f00d64c000000333b200000043fb9000021038cd0000000ea76400000057b7200001811bb200c01a026998000060a96c80000004cf72000000303d9, 0x13006e900000608bec8000030a232400001842fd20000060297900000e06dec805c03005a660000d400db200001f021cd00600480d64c00007c783a4000156019b201700c0119580007c0066c8000000843b201800c03593000000121ec8000000edee403036806f2600000002f790000df0dae900000d06df480000301e76402e03e0525b00c0da219c98000000bf76405c030022660000002dbf100001e091e900000602bec803803009a6600002e0d15a00001f058ad006009808e4c00029c36764000238023ca0000a101acd0000670135c803004c0a536018022052b30130210268d8000a38131e808c03009a660181b40439301700c0079980006a0135c80840980a47604207c04d3300018b011d50000960149e800003047364000440019b2000061021d90000000c27c40303680a5261ba01804d3302700c0dac9800043808ea8000000247e200031a023ca000017037b500000605066803004c32b2600012a0275a000196011e500f006008e8c00024c09ab400012a0527a00001e0dbc900600f808e0c03037886f2601805a052b300000c112d9000017810e6800003013b6400020602f5a00c01f075c98000060316c80780300a5a6000240043aa00008e00c99064806009e4c0000a036f6400021c019b201700c0099980b81781496c0002680a5b40001b6053b20a700c0269980000006dec406403036b2602e01800d330000cb00ccd010006008e8c0003f04e2b414e0181b3a30000001d2dc80000b86ddc800094c03364000018027d2000000217ec800006014bc80540300474600000031f7900000c06ad90000060266c803007c06b260000261b7b200000c10fd900004700d56800004c3f2b400002e1433a0000db026d900606d00a64c0003f00a4f400023800dd2000000269f480600d01344c0005c01433401804c0711b000145026ad0000001057c4288030062660000002fbd90000280cc6d00000601d6c800021c01b6403c00c023c30000cc0296d00005d00c7280002b0047c40001b40439a00c0dc01fc980000f81bd6803009006b2600010203f9a0001330295d00600f85de4c0000005dbb2000000383d902700c0dc9980605c80fe4c000018047c400002e1754a00000c250c906f80600fe4c0003b80336402e03e0234b000000200ec80013300bd6800037c37b6401803004d3300000c272d900000f014b680007d80336400003c07dd200021601fad00000009c7640000781ab340180301b3a300c013016c980b80600fccc0000007abb20000002bfb900c0160295980002781356803004c0471600001826bb200000c04bcd006008814aac04408409a560000184319a000011187e5000000009f6403036804706000000052f900000003ef88000000356e405c030366460180260119300c008029598000c70066c800003006b340000004c1f100c1f20d9c9800034014b6800000050ef20000a804d5a00000c11ce900600500fe4c0000300d3640001de1dde200006a068cd00004a808da803004c01f2602e0180493300c0da218c9806003814acc0000006d37200000037dd900000c087d900f006008f0c0000007aef2000000375d900000c050c900000011f7c4000000993e20000180b5b20000ef00cd100f00601164c03036806b260000003dd7900009a011e500010180c6c800080c27b640001a001992000000141bc80000604d6c80000302ef34000050206da01701f006a98608060134cc000030047c4000206052da00001e038ad000131878ec8000630160f403801803f9300000c0a4d90000060116c800006428ad40180260139301e01700c8d80000012f6e40005b806ba40000003bbb90000ef01ae5006004814acc0000443f2d4000000313f100c0dc0dac980600980364c0300180a56600c04204d330000130dbe9000006018ec800036c0a5e419602e019930000f00eee9000006090e6809403006b26000198023ca00001700c9d00000605f6c80000008b7b21be0181b593, 0x60110297180f00b8064cc00005036f6403e0220438b01700c01f8980006587e5680004840479400002e0236a00c01202699800047010ce800001806ba40181b44379300000c035d900000010b5e40001c801b64000018243b20000600269d00000c8663680009fc032740004b8019b200c00f0269980602b808e8c29c03036b2603e0220b14b00c026038a9800134077f2808005c0326603c0180159300000c09cd900601489aacc0000004ebb2000026052da00001303ee900000607cec805c054032660000d40279a00003e0297900000009f5e40001a80a574000122023e200009500c9900600880d64c0000006e6f20180340529b00000020bec80d01081346c00003002b640001e21dfaa0000060bbe90000aa86dec803006c0272600001820bb200000c11ed9000000108ee4000000283b218201803f9301e017006a9800000094f6400003026b240000003bf79000000170dc80700606e4cc00005c2b2e400000046df101e01c00cc98000000de7640000301736400012a0355a02300c0dc9980f803010e4c00078807eb4000000503d90ef02700cd180000886de880000304333402e1fa01933000121006e900000601b6c83740303726600002e00d720000000cbec8000668066c803004c047860000d803f5a00000c04be9006008814b8c000030a2f64000038019b200024500cd900000607e4c803008804f26000018431d200018f011b5006011014acc0002e809ab400001812db200000c217d900606d00c64c00058008764000018035d200000c072d90000060666480000006e3720001d4019b200c031029598000788786680001b8033640001be1b5b200001a0dbd90000060faec80000980e2b402e0180271b01700c011998000060706c80000683f2b402e0180523b0000a209eb910e00606d64c00000071bb2000018485b201000c0269980600986664c05c03036a260000180b13a00001e0eee90000000e47a4000000623e2000000507d901901700cd180800606f2cc3c009c033260181b204d3302801e00cc980006e06dec80004700a5b4000018177d20000a10a0cd00b8148161ac03007c06f2603c018053930000a200cd900000f006648410078033260001e203f9a0000000eef8800028010e680000006c37200010e0279a01e01700ca9800077810ea800021c0a57403c022052cb000015091d900006f86dec800005c26ab4000050019b20000d0021cd00004f0135c807803004f2600046a019b200c01f021c9800006014ec80000300cb6403c018052b300000c11fd90000000066c40009d403364000214019b200000c123d90000820066c807803009b2600004c2055a0000d300cd900000601e6c803007c0a52600012a1237200000c121e900000f0396680000303cb6400000050fd9000013011e500000b8065c830403036b2600000037fb900000004bec81380600fe4c0000440a5d400002207de2000000218ec8000060346480001a80475401802c0359300000c013d900600e8134cc0000304473431c018023a300c01101ac580000010f7a40003f8033640000184e7b202000c013c98000060136c804415009a960000180cfb202000c0295980000000d764000594087340000d4011b2000000072dc8000000b5ee400005c162d4000000455d9000000127ec80a806009e4c03002006b2600002e1995a01500c029598000060556c80004a80a57400000049bd900000c1f3d900000014676400003024b640180220b5a301900c01fc980000506dec800000093fe201800e035930000f0021cd00008180664800003031f3400002e5095a00000c030d90000000c9f6400085007fa400001806f3a00024300cd900f003014b4c00004c2b3a4000000177d90000001f8f88000000e5ee40300bc0a5263180220b06b00c04d01ac9800056014bc80300880474601803e0299300012d029790000000d5fc4000624047c40000180f9b20002010a2ad00000f00bd68030068143260001ba1b3b2, 0xdf00c011d180000608674807803008726000018037b2000000249ec80000c06dec80000007a7e20000001e3b900000c219d900f006014a4c0003b804fa40001340439a0000ee0297900f01380664c0000307cb3400022200dd200c00d0269980300880d70c03007c0772600028c04d3a0000d00cee9014006009e4c00052409ab446a0180279302800c02959800006010ec803004c0a72600002e1b7321f400c0d99986580b80646c00003004f24018052064b30000001a6f880000013fde400030436b64000018052b200000c28ad900606f0134cc05c03004ea600004e019b20000210fc9d00000009ff6404c0440a59602e0180527300004700cd9000025814b6800003039f6400000051dd900c0130295980000602c5c800001831fa403203c019930000001a1bc80000009e76403004c09b26018014023a30000cc021cd006013014acc0001c804f34000034052da000037006b900000d01f748000280047940003f8019b20000720295d000006125ec80001a806b3400028804d72000081006d90000678066c803002c09a660000002c9f100000c27ecd00000011976400003028364000032019b200015a021cd00f00600a64c04003036b260000004d9d90cb01e00cc98000fa0066c800030436f640000182a79a0000001cef4800000137fc40000008bbb2000000429f100c0290305980000612bec805c018046c6000196023ca00000010cec80606d06ce4c0300ec09a660000184b1b201c00c011d180000f010e6800003005364000176052da006060026998000658066c800003011b64000018057b200004f00ccd000006057ec80007940336403c02e0525b00000c111e900600f81346c00005c4e2b4018022035c300e00c01fc9809803014b4c03008806b2600019c03fd2000000021dc8000000f07c408c03007f2600003c0b15a011026038a580006a00ff4807c0840a53603e04207d9300000c0a3d90000000d3fc400005c04eb4000242052da0000250d4d900601301c4cc000030113641ba01803f9300000c054cd000034010e6800005c0a4f400002e07d7200c01f0b7c980601c8134cc0300441625600002e0d53a0000a0006e90000c4008f88000030437640000182399200000017cec8000000a7ee403007436b2602e0180351b000000058bc800006063f480000006c7720002aa019b2000000163f8800000097f640000300dee4000018501b201e00c011c18000060746c803054c36f2601803e437930000ee011f1000006040ec80000303db6400000047bf1000080026ad000009848f480000301eb64000122052f20a700c01fc98000000c95e400032c01ba4050018023a3000103021cd00000d86dec800003017f64018022053a300000c011d100004380d6680000301d76400042a03fca02f0210294d80b806008d8c00012c0479400000035db901700c0229980f00600d64c00000089bb2000000461f10000210dbd9006009808e8c00003012f6400c04c071530000130dbc9000000111f640002a403364000018431b214000c026998000360064e803004409b460001b6052b2000000265f8800000088f6400004406b940000002f7d90000270dbd9000039008ea800046003364018026052d3000000286f480000600d6c808003006b2603c0181b99300001e037ad00000013b764030068123260001b003d5a00001e081cd00a80600d64c000030283a40181b404d1b000193011e500700606d64c0006c001b6400000018fd900001711cad06f80f00664c00006436f64000022177ca00000c0dcd901180606d64c0000702b3640000002d5d9000000037bc80005e81356800054c36f3401803e0319300000c0b3d9000000098f6400000020772000018177b20000b200cd900000b843ce803006812b260000184379a01e017011a586e80606d64c0001640336417801803f9300000027bec80000605cec804c01804786000158035d200004b006e90000658067480000309cb240001be019b2, 0xc0b7d900606d0134cc00036436f6400000044bd900008300cd900000982c56807829c03326000000127d900000c153e900002c0149e80007b4256b402e0180153300000c100d90000a986dec800003090764018036023a30000170a0ad00000011a76400003086f6400025e052da0000f1011d500606d005e4c00014009ab40000003bdf10000ef026b506180f00664c000040331b400014e019b200006c006b9000027806748000030127640000181e7b20000d0026ad0000d78037480000007cbb20000002b7b900024c00cd900600f81354c03004408746000000407b90000001e7f8806009808e0c0003b806ba40000180979200000c0bacd006008814a8c09403009a6600001843192000000215f48000470066c800032c05eb400003a1b7b202700c011d180606d8134cc00030c0336402e0380193300000020cbc81400600d64c000030153a40180340539302500c0de5980000600d648030044162c60000180719a000000145ec80002d8066c80000302a36402e018035530001110296d00c80b80fd2c00003021764022034052cb00020e120e50000c482c5c8968078033260180260359300c01a0295980005100fd6803006809b26032018023a3000000159bc80000013f7640001c806b340001e004d5a00016b01acd0000060216c8078030063260003840d95a0000001fdec80008e010e680000005a3b200000033ff10000100dae90000000ecf640003c401b640004b4019b20000bd027ad00001f8134e80000302ef240000002a7d900000c0bfd9000086008f2800031c0a5b40181b80279301e011021c580600a008e8c0303700a56600002606f5a01e01700c8980000600c6c803007c04b2600001813db20000370293d0000060866c800020404f3400002e1dd720000170bae5000098814b680002040a57400003e0c19a00000c102cd00005e0066c8000000662f201803e01f9300018b0589d014006090e4c00000013fb2000018109b200006c00cb906f806009e4c0a005c03266000438019b200001f026ad06f806014acc000044087540000182439201700c0299980f00882c52c0000006db7200002e019320000001edec80b809808d2c00005c12eb40001b604d3a00c011054c580000706dec805c0440a4d600c034052d300c02614a9980000002a76405c03004e660000461b7b20fe01700c9980000882c5a8000288482d401810001b9301700c0269980000c87e5a800005c06ab40181b404d530000170729d00006e86dec805c0303674603c18201993000061026b9000000148f640005b406ba40002a61b7d200000c053d90000c9008da80002400336400021800dd200c01300ac980000610df480300280a56603c00c043930000ac021d90000608066c800003045b640003c203f9a0000a00296d0000788066c80000bc09ab4000122035d200001e06cad00005386dec80004a40a5b400002e1775a000120026b50000848066c800000061bb200029604d5a00000016cbc800003010ec800000078af200001842f9200c01a04ec980000602f6c80009fc032e4000222023ca017013006a9866806009e4c0000001b2f202e00c05273000000224ec800065814b680000006bfb20380180279301701f0218d80012000666800003044764018022035a301c00c0295980800600fe4c00037c36b240000341b792000006058b900000b890d680001b01a2b400027a04d720000001d6ec80000607dec800003033b640181b40259300025900cd9036006003ccc00003035364018034052d309500c0149980600f86ce4c030068133260181b401f930000001b7bc800008863f280000007b3b204c0700525b0000da026ad00606e008e8c07803006f2600006e0236a000000268ec800006063ec80002c0033640001e203d9a0a700c250c980600882c4cc000204047540000181279a0001390269d00004a810ce800005c246e40b2018023a300001f09ee900000611a66800000086fb200035c00db2, 0x68026ad06e806008e8c030020367460181b41b7930000001f0ec80000602c4c800018436f640000340439a00c007026998000000b37c40001500a5b403202e1fa6b013011058a580000608a6c800024c047940220b00526b01701a0292d800006049ec805c03092e6600012a019b200001f120e500005e807568000030387640000182adb200005801aad000051050ce80000308d36414e018023a301901700c9980001185ed680000007def200000040dd9000103026ad0000060817480000bc07db4000018115b200021a00ccd000000113f6430403004f260001760439a00000015cdc8000000f0ee43040300a5660000183e5b20002030a1d90060048134cc0000007737205e04c0525b0cb017011a580000b886568000000a3fb2000000175d900c006026998000000aeee407805c0863602e0180293301001e00cc980006d8135c832c05c03266000018245b200c011054e1809803010e4c00003044724018022035830060210295980000009b76486803036b2600000029be900000c071d902d806008e8c0000303f364000000071d900006c013ad0000508134e800021c767340002420439a189011058b180f00606ce4c0001b00a4f400002e0433a00006c06a9d00000613eec803012c06b26000020019b20dd00c272c980004980374800009436b34000000457d9000000282f480006d06de682f403007f2600001818f9200000c0d9d900000613f6c800007827ba40000181019a01700c0dac980000601bcc8000244087640000182a7b200000c0a6d9006009863e4c03007c03726018030023a300004f102ad0000980066c8000000817b20000002b1d900000009ef880f00600ee4c000660046d419602e00d5318b01105895800027808f2823803004a6601806e04d3300c0dc01ac98000000817640000302276403e02204d4b00003701aad00600980de4c03037807f2600027604d5a0000120dbd90000000ff76405c030046460001020359a00c01b029598000440066c800013c033640001e20279a0000f10295d00012000674803007c09a6600012a1275a00000f0dbd900000600eec800098c033641be0180359300c0da1e4c980000882a72800003031b640000004f3d900c013021c985480b8064cc88803007f26018042052b3000265017b9006009814a4c00005c446b40000180a9b201701101aa580600f805e4c000000533e2000000399b902802700c59813806009e4c0000007a3b204e018052b301700c01a998060120134cc0000008cfb20180a6023a300000c040d9000006049f4806405c03256000018141920000001d7dc8000001045e430403004746000018469d200000c078d90000198066c80002f403334000000337d90000a200c9d00006d8ab6c8000030a276403e00c0c1930000170c7ad0000000ca5e4000168162d40180140359301700c0dc9980c806009e4c00013c01ba400030c023ca01900c029598000060f974807c01809aa600c022043a30000170819d00605d00fe4c00080c03364000196019920000a109ed9000009825f2807803009a360002e00359a01e00e00cc986580b80654c0000006f7720000d80236a0df01700c9980000f142f280003140336400003c19dd200010c0296d00000013bf6403004c0532604603c0199300000c0c4d900000613eea8000078353a400000c0a9d201e0210294d80f01081f64c000000913e2018028052b30cb00c013c980300882c58c000000903b2018056052b3000000261ec86e80f00664c05c01806aa60181b401b93000000263dc8000060134e80000380336401804c0711301c00c01ac9800000142fa400000062bb200000019df100000025fec800009810e6800000051df2000046019b20000100dbd900000006a7c40000305eb34000042052ba00002103ed9000006068ec8000000807b20181bc1b59301e00c100c980600c00b68c000374033640180220a99300000c27ee900b80981496c0000a03bed402e0181f333, 0x93091e900600c00d64c000394033640000181f5b200c0da009c980f006005e4c0000006b3e200032e023ca000000137ec80000602a64803036801b2601802603b9300c02401fc98100060134cc06405c01ac600000030bb90000170dbd900600e814acc030044162460002220439a00000c0e2d900004e8066c8044068087160000182f5b20000da0dbe900600986364c00012c31f940220a8052cb01700c01a898000b70287480000006a7e20000fa019b200022200cd900a8060134cc0000304436400017a00dd20000a2006b90000000a27c400003002f6402a0181b3a30001cc013cd000006040748000000631f20001e00199a0001510dbd900f00303064c04416006a9600035400db20001a5006e900f00301354c00031c087340002e8019b20000ac026b900000601dec80000008ebb200006e0433a00000021aec819806014acc00001818364000000323d90000ba011e50000000d25e40000008dfd2000046123b2000006026b900b80600c4cc00000074fb21820180359300000c01fcd00000605d6c80000006cbb200003c477d200006c00c990000720066c80000440e39400000036bd900001704fad000078077f2805c0440865600002610bca0000a2016b50000b600d56801806808726020018023a300000c038d900f00607fe4c0000300e764000000477f100c01f0dac980006d8aa6c8000000737b201802604d1b00c0110269980003600d56803803004f2603202e0196300c0260291d807006014acc00005c152b40181b2023a30000ce013e9000006030ec803036809a26046018027930000ce0297900006a009f4804c0840a53602604207d9302300c029598000000b8f640003500a5e404207c052b300000c0ffd900005e806748000288032e40001e21ddb2000000080ec86e806009e4c0003bc07f940002a61b7920dd00c0295980f00608164c00000083bb20003e80193a00000c21bc900004f008f8803009036b260001da019b200000c02fcd000050010e6800024c0a5b400017400dd2000011102e500f00601354c0000304835404a01803f9300001f0506d00b8608064cc00003436f6401803e1b79300009a026ad0000060816c80000309f7c40000180c1b2000000202bc80600e808e8c29c03004f2600000039fd9000006038e9053806014acc000500033640180360359300027f00c9900b803010ccc00037836f640000004c7f100000c026b9000065810e68000230033640001e20359a00c011054d180c80f00bd2c0000305eba400012e019b20cb0170292d800006021ec80000009c3720180340439300001e0a2ad000000107fc40300680a52600002e3ad5a01700c0fb9980006601356800002c36f6404204c0711b00001f03fcd00000606d66809c03006b2600000025dd9000019017b50000178997480000002f7b20003280236a0000000a2bc8000060576c800001840ba403c0180259300025200cd900000011e7c4000030177640000e4015b200000c02ad900000f0306680002e8023940000182199201e00c00fc98000000d56e400000080fe20001dc043b201900c01ac980000605d748000000697b200003c04d5a00000c06fd90000060696c805c03006e660000184e3b2006011054e1800000114f640a00300616600003e1b79a00000c012d900600980c64c0003c405e74018030052b3000026148ad00000605a6c803005809a660000004fbe9000000060dc800006085ec800003003f6401802204d2b00e00c011d180000601c7480009000336402e01803f9300004f0296d00600a00d64c000628047940000002ffd90000ce011f100006b0066c800000009af200001822bb2013011021c580b806010ccc00012c08734046018023a301f0260292d80006a008f8800035403364022042052ab01700c0138980881081f68c0000009e3b2000018181b201700c0291980003080ff4803002009a660000002c3f102500c0dac98000000bd76400000065fb202e04e01933, 0xc052d900000600ff4800000098b7201805e0529b000000132f880001b8a2d680000301fb6400003e1b7b20000001fadc80606f008e8c000094033640001581b5d2000000172ec80000f87e56800003036f6400000051bd900009e01ae900006a809f28000000676f20001b604d320000170baad00600882a60c000030a233400030a023aa000000255ec8000000ce6e400036801ba400043e03f9a00c013026a98000000b2f640001b00867409e0180359300c0260293980b80607e4cc0000780ff34018016023a3000017038ad00600e80d64c00009036f640000003a1b90df00c27ec98000c6008ba804005c0326600001816bb20000000f0ec8000fa0065c80300980ea66000018129b200000003fdc80606d008e4c0000300bfa4000000347d9019017013a580606d014a6c0009200336400025c052da0190170293580b80606cccc0bc4c80a5a602e17403f4b000000183ec8000060907880000300b36400c0c0023a3000011191e5000051009d680002f40a5b4000000473f10000a20293d00600f80b64c0008680336400003c1b79a006011026b180000608dec803007c047160004c61ddb2000010087d90060148152cc00005c27ae400000003fd90000ef00cd900f00b80664c0002380327400002e2055a00c01f008c9800000118fc40009000332403c04c0525b00002f133cd00000006dee403004c04b2600003c0c3d200c012029598000060a56c800004c1833401803e00f9301700c01d99806009807e4c0001800a57403c02e2014b00c00f0295980000b8066c80002e00336402e0220a94b000013026ad00000606d74800072807eb4000000443d90000260293d00001f0135c80000009b7b20000d404d3a000000061f880605000c64c0000381ab640001b41b7b200c01a0268d800040008f280000301c36400007e1b7b200e00c01ac98000060326c80300980d2660000181279200001e120e500006700d74800003046b640000182a3b202300c01ac98000060406c800035006ba40340420529b01a02103ec98000000fa5e40000308d32400002e3af3a0001a4006b90000000ed6e4000590087640000180efb200000002fec86e80600d64c03007c027260000002857901900c0185980012a0066c8000000702f201803e00d93000000120f48000060f26c800000052fb200003e1b7d200c013234c98000060f964800003094334000000251d9000000175ec8000001357640780304072600004a1b7b200c011026b18000001026e40004300873419602e0191300c022026998000898066c800028407f340000003877900005100cd905380600d64c00016c05ed40000260a9ca00c04901ac980005d014b680000004f7e200002e10b6a00000c101d900606d00b64c0002d8033640000182a9b200c0da011c580b8070064cc00000071f7200010000dd2000000162dc80001c014b6805c0303665600002e19d720170130218d80000006d76408c05c0326600002e1a9720170210291d80b81081f4cc04003004f2600004a198da00000c27ec900003d8066c80400300a56600017a023ca00c0da008c9800051008da80000004e7721ba02e0193300000c06bd900002c010ce80780300372600023804d5a000000177ec80005e8066c800003054f240000004cfb900000014eec80600986ce4c0f403009a660181b400f9300c0d9029598000060176c800000049bb20002c6043b2000017093ad00010d00674800003014334032018223930000ef00cd50000438134e807804409a9601803e11f9301e00c0dec980006800666800023807eb400001801bb200c012011d180007b8066c80000542eb9403c01804d3313000c029598000000a36e400013c033240000c0023aa00001309ee90000000a4f6400003015b641be4fe019330170a700c99806007808e8c03007c09a2600013c052f200c0ac0dac992600b8064cc000000757b200002204d6a000000178ec800081014b68000030483640000181bdb2, 0x30143a4018016052b30000250acd90000778067880005640867400001805fb200000022fec8000680067480002f405eb400003e00dd224000c0dcc980010e80ff4800002436f640000004a1d900001e00ccd000006045ec80000007ffb2000000407b10000bb026ad00000306dec80000302eb240000183e3b20000371473d00980303064c0181800a5660000180d3b2013006026a980b8060094cc000000583e2000000019b900004f021cd00600f808e4c0180980a4e601803e0529b00000c038c900f00606d64c00005c1827403e04204d1b00000012bec80000013776405c03003e6600006e0316a00000c0a5d90000908135680000301a3340001b4023ca00006300cd900000b86cda80003c0033a400000038bd9000054021cd00000606d6c80300980e32600012a03f5a0110580219580000f077f280000bc01ba400001807fb202000c0dac98000000f7f640000006b7e202e0340431b0000ec00cd90000000b7f6400048001bc40200180359301500c0dac98000488135c800055c36f6400001848fb2000058054ad01280f00664c000000143b20000002ddf10000000eff480008180666807803036f2601801a023a30000800296d0000e480fe6803036406b260000ec019b20000000d0ec80000608164803004415b4602e01802da3]
  | 7 => [0x1e014ed06580f768030047c4052060fa00c022d901d8135e803006374038023ea000014fc800065fe400011bf2000057f9016021dd000057fe403807fb402e0193a02201aed01180ff6803006be4000147f900a009f9004010ee809408f7401400df201000ff901301c5e8000113f203e16fda039026bd000086fe4000473b200e043ba00605cf900606e7c800021f7203c023ca0000e8fc800040fe40003dbf20000f5f901e00cd90608066e803007f241be019f2028011f500e0037c800017ff2022053ea000011f4804810ee80001d7f200c043ba017022bd00f00d76808003364026023ea00004bfc800054fe404409bd402a019b2000118fc80000d7e408006bb4018015f201a048ed00a80d76807801ba4000159f10000dcfc8140037c807c063b4000167f9006029f900005dfe40002cbf200000df101a04aed00002cfe42f007fb4000173f900c01bdd00006ffe407805ef4038019f2013006f900b80fd6801809be403e043ba012026bd00001afe403008774000243f900c013cd006008ec803c09af4018052ba057011f50108134e808005ef404e019ba045021dd00606d64807802bb4000139f9041021dd00007cfe405c056f4048043ba000095bc80880d76800002bf2036013da000105fc80008f7e4078033a4032019ba00009aec80f00e768000173f2050019f20ef027f5006014fc8000033e202e1fb7a000036fc80600a6e8000337f2000039f90000fcbc811009f680880a5f400012df900c013f90060137c80001cbf2000199d90000eafc818814be80001bbf202e0237a0000e0fc8080135e804c333b402001df2019017f501f810ee83c009fb400c0c5f202801eed00f80df680780a7b4000145f900001eec88200f76809406f7401802db200c011d50000147e407804fb403e043da000029fc8000197e40780a5f400023ff9000000fc0000857e400048ff2000209f901e026ed000069fe40000f3f203e052da025021dd0000797e40300236404e03fda000068ec80b00d76800004ff203a04d7a0000fefc806003ec808004fb400004df9000067fc810014be803006b7402a027da00801aed00a814be80002abf2000125f901105af500c80ff6801c06bb4000207d9000030fc80606e6e80300276405e052da04d01aed011008fa807c053b401800db200007cfc80006dfc437c033740340a1da000117fc80b80b5e802406bb4000143b9072009dd000055fe40003e3f200c035da000079fc80b8045e800015ff201c04d7a013011ed00b810ee80440a5f404604d7a017007bd00008e7e403002b74026195da01e011f50110037c807c0479405a052fa000112fc8000277e407c1d7b40000c5f900c01fd90000475e432404fb400021df9017009bd00b8035e8080047d401804d3201c00cdd00a808fa80001abf2000099f901f01aed000087fe403006bb4014013da00c024d900d013568288062f4000075f9, 0xe1fc80c80bde807006fb4018023a200008afc8030306e802409af400c04d7a00c01df90070037c805c052f402003dda0cb017bd0000917e408c01be4000223d901101ae5000038fe416c047d40001f9f900c01ad902580d768000043f2122029f20bd01fed000063f64000367f20181b9b2000037bc800040ee400029bf202618fda01f00ded00c008fa837c0336403c03bda08e012bd01b8135e8000227f2026037da017011b500d814be8000223f200009ff900601ae900f8135e8000077f201804d7a00e00cf90000637e404c087b4046019f20a9017bd010814be80840fbe4026052da000054fc80f805f680a009df404e027da0dd00cf9013814be805c06af4018015b2024026bd029808fa8000103f2000141d9018006f900003c7e40000cff214e019f200a01aed00c809f680640a5f417403fda017006b9000065f640700336403c01dda00c012dd000062fe404c053b404603dda0000c4fc80a014be832c04fb401801fba00c01ae9015814be800003bf204c0715a01c01aed000011fe4000347f203c201da018016f500006efe4044153b402e1f37a0000b7fc800041fe405c02af403c01992000100fc8000777c406c047d4018031f200605ef900a80a7a80a00336418603dda0000a7fc806014ec8000127f20001e7f900000cd8808810fa804c0479402e0197200004bec811010ee80440a5d404a04d7a00008efc813808fa800030ff2018027b201701cbd01400d76803009b64034053da00001aec8000396e400016ff2000151f9000085fc8080066e82b006fe4026035da01a0297d00d013768064047d40181b3ba000042fc80f00c76806c01be4182019f20000bbec80005ffe4050047d403c02f5a000018fc80f80976800027bf200c043f200010cfc8098037480780877400c052f20000bcfc80f807f6807c08734050243da027006f90000427e40a005ef4000243d9017029bd00000bde403007774040043ba017013bd07f00bde8200037b402e04d7a015021dd00c8037c8000247e20000a7f9000090fc86a0127c804c02bb4014052fa014006f900600dfc8000307f200022df90000f1fc800084fe400036f62142031ba00c021f9006009f4806813bb40000bdf900c02979066809f6809c033e4038027da000111fc80880d7a80700a5f402003fda015014dd0070066e80003eff200019df9011021dd0118066e81b001ef40001a9f902103edd04a80a5e8068133b41ba019ba01900cf900f00df6800031ff2000161f905f006f900882c5e8018047c40b2023ea01e021ed00000dfe4030053e414e019ba01e0296d00f013f6803409af403e03bda00e00df9014009f680a00a5f4000043f900601af9009814f6800004fb2052064fa0000297c80001f7c40001ab7200004ff9000047fc800073fe403006b34026052fa01901eed009813768028047d404c052fa0000cffc8058135e8000283f2000033f9, 0x6064f9000031fe403001f740001b5f9026038ed00606cec80000fff20001d9f901001aed01280f768034047d400013df1000076fc80008176404415bd402e02dea000052fc806004ee80001fbf201800dba000025fc80006dfe43c409f7401803bb2011054e500b8067c813c06bb402e1f97a00b011f500e80d76804005ef400016bf902603abd00004a7e403401be4000059f901f016ed00008dfe40a40a9f4036043ba00c01fdd000077fe407805fb403e011da013012ed0060134e80480a5f401c019b201f007ed00b80ede800033be202601fda00b006f9009810e6808c0336401e052fa0000d4f8810814ae800005ff204207db20000b8fc813810ee811c087741ba019b20a0018ed0060126e80001c3f201c035da000064fc81301a5e800024fb2000235f902301aed0000407e40001dff203e013da0190187d00c810ee807c01bb401801bf20a700cd900f080f6803037be419602f5a022026bd000089fe4050087740000a3f9021046dd02480d76803006b24000203f9061006f900005b7e405c03af4018017f2023017bd0108226e803036b74020027da00007bfc808014be80001aff203c01bda0000bdfc81e8135e821c03f7400005df9006060f900c888f680300636403e11fda00000dfc809008fa80003dff201803fda01e026bd000027f6400015bf201e023ea01f026ad008810ea80940337402e0193200c0dbdd0000907e400037bf2030035da0000e5fc80007d7e407802fb40000a9d901301ded01200ff6808009af403a052fa011058b50000717e4000277f202618dda01701aad0128126e80001f7f202a04d7a000110fc80d010ee800002ff20ba00df20c100cd90090037c80000eff2066052fa00f006f9003010ec8038036f402e0317a0000bafc8000365e4000393f2020023ea000038fc80f07ff680000e7f202e019ba011026bd00606d76803804fb4020011f200e0297d000030fe408c04fb4046052fa0000fffc80f081768028087740001dbf900c01bd9000078ee409407fb4038037ba00c012f90000817e43b809fe40000c1f901d011f5006007fc803008764020013f200c013c900d80d7680300a564000119f9010006f90670117c80700877404e019b2011054f500004bfe400010ff2034043da01a0296d00b87dde809c06bb404a048fa01900cd90000577e407804bb40000bbf900002afc80008676407803fb403c0439a00c014d900e8037c806406bb401801bba00006ffc8000697e405c06ef4050030fa000012fc80980c7680600a5f4000169f9028021dd00b0135e800042ff2042053ba00000ffc800010ee4038047d40181bdba01701fed00a00d76800035bf200022bf9017021bd011808fa8000357f202e0275a01000cf90118116e8000303f202e0527a008026bd009810ee805c09ef404204dba000058bc8038135e8030367e401c00ff200c00bdd00008a7e400024ff200012bf9, 0x22fc80606dec804c027b4012052fa013006ed003008fc8080033e400c052fa000031fc80a8067c832c05fb404a035da0000befc8000667e40003c3b200007fb908100ddd00001efe4000247f213c031f2000099fc8000617e4078076f4000137f902801fed00b008fa800007bf203e053da02001eed00000ff640002c7f203604d7a0130c8ed014013de800039bf203c02bda0000dbdc804008fa809405ef40460457a01301fed00006bfe407c0a5f4000041f900c013ed006008fc807c09bb4018052fa021026bd00b8066c801c047d4000091f9000068fc80981356803036ba40001c7f90260293d00000afe4000467f20000c3f1027026bd000032fe402001fe4086043ba01e103ed00882c7a809004fb402e035da0240297d0000257e4154047d405e053da00002fec8140907a80001b7f2000207f9009011f500b0037c8000483d203204d7a006011f500007efe40bc0a5f401000df2000098fc80f008f6805009af4024043ba007006f9007810ee80001b3f2000023f900003efc82880d7680003d3f20001b5d90a5013ed0000657e402401be400005bf909a016ed000083fe4000327f201801bb200c016f900f808fa8030047d4018045ba011026b500606f6c8030023e404a027da00d01aed012814be8040433b401000fea00c007f9012008fa803002f6400011bf901a026bd008010ee807805bb41a0045da00b01aed006004fc807c01be40000e9f9006060d90060037c8078033740001ebf902902c7d0030135c8078023b401803f9a00007ffc80000b7e405c036f4000143f901e007ed0000847e409001be4000011f902000cdd000039fe40d409af403a043ba00009ffc80b87d5e80540337400000ff902511ced00b809f6805c0a5f40d000fda000080ec800026fe405c02ef403c013da000058fc8108206e807801bb401404d7a0000acfc80002afe4000143f20220a5ea02201fed0000687e4000027f2026025ea025011f500600ffc800001bf21d603dda00c026b900008efe40980daf40c600df20000e9fc80e0135e8064063d41c802f7a0000ebfc8060127c800019bf2018023ba00e021dd00606d66806405ed4046043ba093014ed0000787e400041bf200017bd90000a2bc80f00ff6800020bf204a00df201e00ced00001bfe407c2c7b4000191f901e026ad00006c7e40002b7f205205cfa00c012d9000047fe400007ff20000c1b901300ded006007ec8000033f204003fda028026bd006814be80980a6f403c049da000026bc81301e5e805407fb400008bf9017011f50000437e404806bb4000083f9025015dd01180a6e808007df402604d7a00c0daf900780d76806808734000049f901300bed005814be80000bff2042085ba00008bfc8128067c803036fe4000175d900c016dd00c010ee80001a7f202e00df2017012bd00f808f680000e3b202e01f7a00c008dd00b810ce8000297f2020019b2, 0x3c00df202401aed008007be807c2efb403e00dd20b901fed00f0066680003bbf2018045f2020006f90140066e806009af401a043ba00c029dd0000066e405401be402602dda01701fbd00b014be805c032f40ca00df200c013dd00980476803009b74010052fa00c0dad900500ff680000d3f202600fda017024bd003814be81a801f74016043ba000087fc80002876400016bf20001dfe901e022ed00f0067c8000343b201803fd200009afc8128066c807007fb4000149f9]
  | 8 => [0x3372045f901efc80ff64083f202bf9011fc80b7e4023f200ff9009fc8037e407ff2019f9026bc8127e4097f202ff900dfc805fe404bf201ff9021dc8087e4077f201df9023fc8066c406bb2031f9017bc80dfe4087f2027d90297c813fe4067f2029f9011f480d7e401be2015f900cf880e7e407bb2051f9029fc8007e004ff204df9]
  | 9 => [0x1f8]
  | _ => []
def KB : Nat → List Nat
  | 4 => [0xfb71f4e1f03ceedde752e4a4e1afd9efd996d59bc913c8e2c71cc597c12ab965b306b114b050b04ea7eba75ea58ca38da30aa2839ec59c7c95c094e690e0901f8af18a5287ce8708866c84d1818f7a47795b76cf757f749e6aac698e694861ab5ebb5e095b8b5668553c51f050ac4c85488c45af4260400d3ecb3d8b3ad0358433e921a91f46187013a410aa0f9e0b71]
  | 5 => [0x382a3810380e37ef37e4375c372f36e736e0367e365e364535e43590357b355a3549353f351034d73499348c344133b1339f335d3350334032e632df32d932723245321331f731a3311b30ec30ad30a230122fb22f8b2f302f222efa2ecd2e7f2e162dc22dbb2da42d982d752d552d502d492d342d2a2d042c592c492c252bb22ac22a602a5e2a552a402a342a1529f52970294e291f28fd289a2881285527ae271a271026d326c226b226772664262f261a25ba2586255f25272459241f241a23e8239a2398236d2351227b2270224c2248222b21ae21a2210220e5209b205f200b1ffd1fa31f961f871ee21eaf1ea71ea31ea31e871d7e1d711d6e1cef1cbd1cb71c991c531c4a1c371b761adb1a541a371a2419c3196b1960191c18d718761871183c1839181b17d217bd1791177a16c716af1691161e15f815b315b215b115ad15861571154f14f214ed14e81498140613fb13d713c3139a1322131b125f11cb11a9117910f410c3108c10711052104f10170ff50fe10f740f100eee0e9c0e700e100da40d570cc30c4c0bfa0bf00ba10b4d0af30ad20a9e0a6c0a170a0a08cd08c708b10870081007e0077a07700748073e073a06b106a9065b0651064a064505dc055905550554053904f10426041e041d040f040303af0382037a02df02da02d102b2028c021d01970183017e017101300127012300aa008e006a003b, 0x734072e572d27284726b722e71c971977184712f70b570b07040702e6ff46fd46f8d6f836f6a6ec46e446e186cfc6c326c306c276c1e6be86bac6bab6b736a30697f6964693f691d68ba68216801680067fb67c967c767b66779673d672f672b66fd661f65d465a0652f652764be64a8649a649a6488646c645a644f640763de6393635563476346633462ad627c61ab617c60f660dd60a6609e608b6044603460305ff35f4b5ef55eeb5ee75ec55ec35ec15e1d5df55df05ddf5d965d795d655d565d425c825c815c7e5c0e5bce5b935b6e5b335b2e5a745a3d59e859745971595258f858ec57b15753571056de56b556aa567c563e55fe55f455d755a3552d54f954ee54ed54c4545d545654295419540853a453985347530a530552b65297528451aa5191517d510e50d34fd94fa74f3f4f394efa4ef24e6d4e424e3c4dec4d604d534d324cf54c8c4c7a4c454c3d4c3c4bb04b804b424b204aeb4aeb4a754a324a1349fa49674951493f493e48fb48e948b748804837482547ed47e947d447c647b24773473b472346d4464a463d45fd45c2456244fe43ef43db439e439a4379430842e142a642a24275426341b9417f417f40924074400a3ff53fd73fb63f9b3f8a3f1b3ee03eba3eb63e8b3e4b3e333df33db03da33d563d223cec3c6b3c613b5e3b543b503b4e3b143aef3a4d3a4339ee398938fb38e438e1386f384d, 0xac4babfeabf0abe2abc1aafdaa6caa38aa11aa0daa0aa99aa978a907a8e8a878a859a807a7f9a7e3a7c5a7c4a7c0a742a73ea703a6e4a6b0a648a631a622a618a4d9a4b6a43fa3c9a392a333a301a2a0a1fba1c8a1c7a1c3a1a6a19ba166a0649ff99f079efd9ec59eaf9e729e719e5e9e229e179dec9d2f9cdc9cb79c779c189bdf9bd69bcc9ba19b779b489b3d9ae39adc9a5099fe99929992995c99569921989c988897579750970896e496af9671965795c1959995789554950e94d594b9949d947c93db93bd93af935592fb92ee92859275926f924291b89189915690d290d090ae9098908390028fbf8f918e758e6d8de28dd78d728d5f8d248d208ced8c9e8c628c348c348c118bd98bc28b888b828b788b628aca8a758a5d89ec89e789968927889388618851884b88478831882d881787ce87b4879e8732872786d1869c86518613860685f185c485b485a2855b85598558850a84a684558423840f840483df83d183c083838232822f8219821781dd811580e880b08077806d80537fea7fc77fa17f2d7f277ea97ea67e347e237de87de87db07dae7d737d6a7d4e7d1c7c9f7c217bfb7b457b097ad77a8f7a6c7a4779fc79ef7998798b7959794b78b57882785d776e776e776377527722771e771876a5767376337631762575e575be759f757f751e74e974dc74c67488740673ee73bb73957394738e738b7378, 0xe880e7e8e7e0e77ee760e748e70ce6dee6d1e6b7e690e68fe678e641e5cee5cae571e51be501e4e7e4dbe4abe492e442e414e411e338e2d6e2b4e229e1f2e104e0fae08fe076e070e05de028df16dec2de9ade6cde60de52de37de2ade21de06dde0dde0ddb3ddb3dd6bdcf7dce5dc8cdc56dc36dc07dbf1dbd3dbb2dba3db9edb39dae0dad2da75da69da2bd9b6d98ed942d92fd919d8f3d8f2d8c3d8bdd868d851d83cd7ead7e5d7c0d779d748d71cd69cd68fd66cd5d2d595d4cbd443d425d3e8d3e1d3a2d39ad395d383d37ed36ed337d312d30ad2e5d2aed2a1d28ed1cfd1cad1b5d170d160d147d129d11bd0cad025d00fcfcdcf16ce8dce3fce2fce2bce1fcdeccde6cde0cd9bcd61cd4eccb5cc6ccbd8cb84cb1acadac9e1c96ac94dc898c855c807c7f1c7bdc7b7c7a4c77cc770c759c752c732c6ebc685c67ac653c649c60ec5bdc59dc52fc505c4a5c413c403c3ccc347c340c2d5c283c257c200c1e2c167c096c095c073c061bfddbf8cbf80bf79bea2be9abe54bd98bd4abce2bc4ebc2bbb88bb70baf5bad9b93bb8feb8f9b88bb83cb7b0b799b756b730b72ab717b707b6d5b684b666b666b5dfb503b4f6b4c8b4beb4a2b496b45fb3f6b39fb38cb386b33cb301b2d8b2c1b293b261b25db1efb1d6b192b158b0d2b023aff4afadaf75af4faeffaecaae4fae25add6ada3ad8cad55ad49ad17acd1aca5ac7d, 0xffd6ffbeffb5ffa7ff84feeffee2febafeb9feb4feb1fe9dfe7efe34fddffdcdfd7cfd73fd6bfd54fd28fd22fd1efcf1fbdbfbd8fbbcfbadfb57fb17fb17fb13faf4faa6f9f8f9ddf996f951f943f93af936f90bf906f80bf7cef7b2f740f726f6e3f6b3f659f650f60ff5d8f5b2f580f546f541f51ef516f508f4fcf4b2f4a4f49ff488f478f43af3d2f34df315f304f2f1f2c2f22cf201f1e8f1e0f1def14ef0eaf059efeaef4eef0beee8ee70ee28ee1deda9ed34ed2eecd8ec85ec69ec3fec1fec02ec00ebd4ebd1eb9deb96eb3aeab5ea71ea14ea13e9eee992e97ee973e934e8ece8e3]
  | 6 => [0x19fe19e419d719d619d419cc195d194b1908190318f218db18da18ab188c187d1878184e18391838182f18141811180317ea17941791175517441731172d17211718170716c916a616a11699169916811681166216351633160c160015f715cc157e156c1558154f14fe14fb14f914ef14ad148714871487148414701465145e145d1447142b140213fe13fe13d913c613c413b3137b136d1365132a131b12c412a1128712661238122311f011d911cf11c811bc11a91180115a114211331132112e11251111110710a41084105610401030102c1007100110000fef0fd60fc00fb10f2e0f2c0f000ef10ee80ec80eb70eaa0e690e690e640e630e590e170def0dc90dad0daa0d970d950d610d340d0f0cbc0ca40ca20c900c7d0c460c230c220ba90b540b200aec0aad0a8a0a4c0a0a0a0509fe099c099309910989097d095e094c091d091108cd08b108a60873086d08660857079e07970792078d07820782075c0757074f0717071106ad06a6068f065f06570654064506450632060d060905fe05fe05f0059a059005880555053d05390526050d050d04f904c804b404aa047a04520442040f040e0408040303ca03c703ac03a2039e03920389034a0344033f033803290320031702fc02fb02e602e402df02d202a602a302a2028b02820261024e024b022b021601e001d501c901c601bb0150011d009f001a00110005, 0x360435b6357f356835593547353034d634ab34993482345e33ec33c8339e33953370336a334333363331330b32fb328f3281324032343231322b322b31d931bb31b8317d31533144313931383131312330f830e130a430a230a1309b308530663031302930242ffc2ff32fef2fe22fd42fa92f9a2f9a2f832f7f2f272f232efa2ee92ece2eb12eaf2ea82ea12e9e2e9b2e9b2e622e532e502e4d2e122df82dea2dca2dbb2db82d9f2d982d622d492d3d2d152cf52cdc2cda2cce2cb22ca72c972c7b2c5c2c502be32bce2bb02bad2b5a2b532b412b2c2b0c2ad32ad02ac22aa02a9d2a962a952a902a882a7d2a5e2a392a262a212a1e29ea29e229d729ba29a1299729912970296429572957293c2921290228ae28862857284d2846282527f227f127ca27b0275b2745273f2731272226f526f426eb26d026c426c226bd268626442544253e2515250024fd24d624cb24b224a72492248e2477245a2459245224312430241a23c3238c235a234423342323230e22f722dc22bd2270226122502242223e22322213221021cd21c521ae218421432133210b20ee20b3205e2042203a20331ff51fd11fbb1fad1fad1fa31f9b1f821f7f1f6d1f621f181eac1ea61ea31e681e571dfe1dbd1da81d9f1d8f1d7a1d6f1d631d5e1d5b1d561d131d101c7c1c661c3e1c091bf01bc61bb81bac1b9e1b051aff1af81af11a7c1a711a5d, 0x51da51be5191518f518c5180516a513e512d512b511d50ed50dd50d550d4509d50675058503b50214ff14fe74fd84fcc4fbd4fb04f594f544f204ef64ed04ed04ec24e914e694e674e5c4e4d4e464e434e224e0e4e0a4e014dfb4de24dd44dc94dab4d984d684d654d644d624d604ce84ce54ce04cdf4cca4c694c2c4c044be54be34bd14baa4b964b804b424b274b134af54ae94ae24ad24ac94a624a3449fb49fa49f349ef49e249c249884980497d4975493e493749344912490248f548d44893487e48544840483347f247dd47b147a44790478f478547494747472346f346e946da46d546be4675463d4637460945dd45d7459b4588457045524537452844fe44f944d944a54489443a440043cf43b743b5435a432a430a42f242e642e142a24296424641264119410440f440ed40e540d740d440cc40c740b54089404b402e4026401d401d3fdf3fb93fa03f963f8e3f523f2e3f1b3f163ee43eba3e953e8a3e473e333e1c3dcd3dae3da63d9c3d563d443d2b3d2a3d243d233d1a3d013cf63cf03cbe3c973c7c3c703c413c273b9d3b8d3b8a3b663b543b4a3b363b303b143b0b3b073afc3ada3a653a653a4d3a3a39da39cc39b8397c3961394c39473936391238fb38e438dc38c938c03885387f38693868386538613837382f3829380137f737a937843741370d36f336993686368436633658363d363c361c360e, 0x6c2c6c036bfe6bcc6b736b356b076ac06a886a856a806a686a656a626a4c6a0769ee69dd69c769c369a26996698c696269496938693368ff68fb68dc689f682a681e6814680e67dc67d06790678d677e673d6737671166ec66d466c866be66ba66a66670665f665266316619661066006559654b652765206520650c650a64fa64c164ac648d648a64466423641963fb63df63de63876380635d63486324631762f662f362e062d862cd62926280627f627e627c625d625b6250620f61f761e761d3610460f960e660b260a6606f60576053603f603f6035602b5fee5fec5fd15fce5fcb5fc95f835f7d5f785f525f105f025eed5eeb5e795e6b5e455e415e145def5d925d645d495d2f5d255d0e5d0c5ce25cdb5cc35cbd5c955c7e5c725c485c295bdf5bd75bd55bbf5b9f5b865b775b705b325b0b5aed5ad85acf5ac65aa05a895a7c5a795a775a715a3d5a3d5a3d5a3a5a305a295a1a5a145a0159e859df59c35998598c59855984597d597859765971596d5935592a58fe58ec58e758d458845871585f584e58465842583757f857f757e857ca57b557a8578a576a57635756573556f156e956df56d156c2568956835676565b565a561855ee55e655d055bf55bf55965564552454ee54ce54a5547b5469542a53f153d353ce53ce53af53ae53a753a4539b5394537f53695362532852fd52c9529e526a5262524251db, 0x86d186c78666865e862d8627861785e385e085c485be85b2856f854985408539852b8520850f84ab8497848284608434843384248410840f840883e483d183bf83b083ab839f83838358835383118308830782d082ca82c382c282b78297828f81ca81b981a8819c8198818c817c815d8130812e80ea80d080cb80c480af80aa809c808f8082806580618043803880217fc97fb87fb07f5a7f4d7f3f7f187f167ed87ea77e9c7e9b7e597e597de87dc57dc17dbf7db77d967d6a7d607d577d4e7d1f7d097cfd7cf57ce47c967c877c6e7c0f7c0b7bc57ba87b9f7b987b867b867b6e7b207b037aec7ac77ab87aa87a9e7a8c7a817a737a677a6679f579b579ad7998798c79897987798079767967795b7933791b79197918790678e178be78b578ab78a178877877785d780e780c776f7746773e77317720771e770676f876f076c976c77698769576827673764176257614760875ec758d7578755f7556751b74dc747b7464744e742f741d741173f2739a736c734e734873257324731172e372d272c272ac729f7298728f72877284727772437229721a720971f671e071867178712a709d7066701670096ff26fb56fac6f776f6c6f106f096ee66ece6eb26e996e736e5b6e4f6e246e206e0d6deb6dd46da66d9c6d8c6d756d706d6a6d4f6d3c6d126d0d6d076d026cff6cfa6cca6ca56c8d6c7a6c746c676c526c326c31, 0xa2cea293a283a273a245a1f1a1f1a1e4a1dba1a3a1a2a18fa124a11fa115a0fda0e1a0dda08ba084a083a04ea02ea00b9fed9fc09fbe9faf9f699f4f9f4b9f419f279f249f249f099efe9ed89ec49eab9e829e719e649e5e9e4d9e229def9dec9de99ddf9dc79dab9da79d909d7e9d509d3c9d289cc09cb69c7f9c779c599c429c179c029bde9bb79b899b829b7e9b6f9b3b9b369b139abe9a709a299a2299fa99d499ad99909973996f996b99689965994a993f9919991098fc98f398d998d298c698b0989c987e9870980a97f897b897a9979d976a97699750972697269725971a970a96fe96fb96c596b696b0968c96709665964b96419618960595f395eb95cf95c595bf959b957b957795679554954d953e9519950e94a19455944294349420940a940693c693b6936493559344930892fc92f792d192b9928c925b925092279223921791dd91b291af918f90dc90c690a8909c906190529047900490008fb18f9b8f8f8f5e8f568f3f8f388f198eb48eb08e918e808e4a8e3d8e1c8df88dc18dbe8db48d208d1c8d0f8d078ce28cab8c888c738c5d8c5a8c3c8c2d8c138bfe8be48be38bca8bc58ba08b828b788b538b388b228b168ae08ab98aa38a9e8a6d8a4d8a388a2c89fe89e889cb89b9899f89518942893288f388c4889f887488618852884e88258814880a880a880087da87c887b0879a876e86f986eb86e9, 0xbdc5bdc1bdacbda7bd9fbd4abd09bd02bcf1bcedbcaabc96bc91bc8bbc84bc42bba1bb84bb60bb22bae8bac8bac5ba9eba97ba96ba7dba4fba2bba02b9cdb9cbb9c7b9b0b991b981b968b947b92fb927b918b8f9b8e1b8c4b8bdb8b7b88eb87eb867b83bb834b830b829b7f7b7dab7ceb77db774b767b765b760b752b730b717b704b6ceb6c9b6c0b6b9b6a1b661b626b607b5e8b5e4b5dfb5d6b5c4b5b9b598b56bb559b54bb53bb517b4dab4a9b464b456b44ab3e5b39fb382b34db34bb2d8b2cfb2c1b256b21eb1feb1e6b1cab1c6b1c5b1a1b163b121b109b0ecb0ebb0bdb0b8b092b07fb06cb05eb054b02cb01bb00eaff2aff1afc4afc2afb7afadafa4afa4af97af93af77af29af24af1caee5aeddaeaaae9bae6bae4cae03adf2add5adb8ad7dad6cad6aad48ad17ad14ad04acfbacd6accfacc1acbfac9cac61ac4eabfbab8dab6cab66ab5fab40ab3aaafdaaceaa61aa3baa39aa06a9fea9fca9fba9e0a99fa991a983a983a93aa92fa8f8a8f5a8eea8e9a8bca8a0a880a872a85ea83ba836a808a7e3a7dba798a774a75aa74ba723a717a712a702a6e7a6d4a6c8a6b0a6a8a691a685a67ea668a65da65aa64fa644a643a643a62aa5f3a5c8a5b4a584a563a551a541a53fa533a509a4d9a4b9a4a5a491a487a486a45ca447a443a43ca41ba40ea40da402a400a3f6a369a366a362a322a311a309a2fba2f3a2e5, 0xd973d961d957d8f2d8ced8b3d8a7d884d880d851d840d83ed82bd829d814d7f7d7f3d7f0d7ead7bad7b1d7a3d7a1d792d78ad786d765d749d748d746d740d713d707d704d703d6d6d6bad69ed671d662d655d618d5eed5c9d580d55fd537d513d453d44ed429d428d400d391d388d34cd34cd344d31dd2e5d2d0d2a3d28dd276d20dd1f7d1d9d1d5d1d1d1d1d1a4d186d160d0d8d0c5d0c5d0c4d083d038d005d000cffbcff8cfdbcfc6cf7fcf55cf44cf32cf24cf19cec7cec4ceadce9ece7ace79ce4fce35ce22ce1bce08cde0cdd7cdcdcdb0cda2cd96cd89cd72cd61cd48cd3dcd3ccd20ccbdccbcccb6cc8ccc6ccc68cc36cc07cbf2cbd8cba9cba3cb9ccb8ecb88cb2acb27caf3cab4caa0ca8eca86ca6cca65ca2fca01c9f4c9a8c983c983c94ac943c923c91cc8f5c8d1c898c898c88fc88dc87fc873c86ec84ec81dc7a4c75fc74ec70ec70dc694c686c65ec606c5bec5bdc5b1c58ac57fc572c564c54ec549c542c52ac51dc4dac3e0c3dac3c4c37cc34ac303c2edc2dec2c3c2a7c29cc269c25ac257c21dc21dc1ebc1a1c194c18dc15dc158c14ac13dc12fc100c0fac0efc0dec0d2c0c1c0bbc0b4c06cc06cc066c060c04bc027c01fbfdbbfd2bfa9bf82bf68bf57bf39bf37bf31bf30bf26bf17bf16bf05befbbef5bee9bee3bec1bebbbeb7beadbea2bea2be94be5ebe54be51be4ebe14be06bdf1bde4bdd9, 0xf520f511f501f4d4f4b8f49bf492f456f44df42cf429f417f3f7f3f4f3caf381f343f33df321f304f302f2f1f2c0f296f242f23df223f211f207f1f3f1eaf1cdf1b9f132f12bf111f0f7f0e4f0c7f0b3f08ef08ef00cefc0efacef31ef19ef00eee9eedaeeceeec4eeb1ee8fee7fee70ee63ee53ee20edf9edf2ede0edd2edbded85ed58ed26ed20ed0aecffecececafecaceca1ec71ec19ec10ebe2ebdaebb5eb35eb34eb2aeb25eaedeac9eab5ea9eea93ea6dea55ea2dea07e9efe9bbe98fe97be970e96de929e921e8f2e8d6e8d5e8aae889e888e862e85ce851e83ce80ee7ece7e7e7e5e7cee76de75ce75ae747e743e6f0e6e0e6d1e6c5e6c1e6a8e67ee67de65ce656e648e63ce5d5e5cae59fe59ae59ae599e575e571e55ce556e553e54be516e508e4c8e483e46fe432e412e411e411e3d1e3ace394e368e363e32ae312e2ffe2e2e2b4e290e28de287e22de220e1e9e1c5e18ae185e176e150e142e121e077e059e023dfe9dfdadfc8dfb2dfaedf6cdf62df58df2ddf2ddf14deeddededed3ded0deabde9ade88de81de7fde65de64de13ddf3dde7ddd4dda6dd8edd83dd80dd6bdd40dd3edd17dd09dd07dcc8dcc3dcc1dcbedcb5dca8dc84dc4ddc43dc07dbf8dbf6dbcedb7ddb72db64db61db35db10daf8dae7dae5dae0dac7da9dda9ada98da8cda80da7bda69da4fda33d9cfd9bad9b6d9b6d99ad991d98c, 0xffc4ffb7ffb6ff83ff4cff11feeefebcfeb1feabfe9cfe8bfdf2fdb5fdaefda2fd88fd7cfd76fd64fd1efd03fcccfcb2fc63fbf1fba1fb92fb81fb6cfb6afb62fb53fb17fb13fb0ffaf8faf3faeafaaefaacfa9dfa2ffa2efa1bf9ccf9b7f945f908f905f8dcf8cdf8bef8b5f874f869f868f846f840f835f7eef7d3f781f77ef77af775f71af6a5f683f679f671f66af667f62ef627f61df60bf604f602f5e7f5bdf59ef560f541f538f52e]
  | 7 => [0x3a5239eb394c38d438c9386a38563832381037a9379a37813724371e3681363d361635bb359935793555351234d334c734bd349f349c3446342e33d133c833b53297329332403231321931d931ab3153313130ca30a230a030a030883068302e2fef2f7c2f772eed2ead2e7f2e622e372e242dbf2d9a2d3d2cf32c3d2baf2b2d2b052a8a2a882a39293728f7289e288828852862284e28462820280d27dd279f278d2744271526ee268d268625f125e0259a25782553251a250024fd24b524b224a9248e244624372428241a2412240d236f2327232122512250224a21d021722165214320ee2089203a1fd41fa01f5d1ef21eeb1eac1e921e5b1e2c1e061d921d8f1d701d221cfa1cf31c571bc51bb81b6a1b651b521ae11ade1a151a0019eb190218d01877186b184217d617d017a81791178416ed1699160c160015d9159c158e158b158a1584154f154f154c1543153c1527151414fb14b3149f1487148013fe13e613971384134a132a130912fb12c812bb125911e411d41196118910f910e310d2107710010f8e0f530ef10eb70ea70e7c0e750e630db10dad0d600d540cd10c7d0c3e0c220c0a0c000be80bb00aea0a6b0a0909e309a4097d0956091d090e087b07ed071706e406d206540626060805f505dc05750555050d050504f504d504460415040303af02f002b702a302a2025c021601d201c6015000ae0065, 0x75d8753e750074dc7494744d73ca733c7319731372e17290727a7278724c7243722971cb71b47173712a705e704e6f9f6ef86eb26e956e246dd46d6a6d116cf96cdc6cd96c316bff6b916b7f6b3e6b056ac06ab76aaa6aa66a806a2e69bd69a26978690568cb68b26890687d6871682a681767e967d267af67916760670e66be669f667966726610653065196511641e640b640163b36349631762f6627f625e61f061e761a4619861916156613d610b60e660c7601c5fec5fcc5f565f125e795e755e345e245df85de15d585ca15c7e5c375c295c105b965b195af05aed5ad25ac25a7c5a5e5a545a3d59d65984597d597159545935590258f158ba589158845863583b57e857c9578a5756571456f15691566b565a55d155835535550d54b2547d547b5467540a53af538352b05262523952395238522d521d51da51bc518c51775153512d5118511150fe50d15067506050214fda4eed4e684e1b4de34dcc4dc84d634cdf4bd94baf4ba54b654b164b064acd4aae4aa24a524950493e490c48934840482f482247f2479b4777472646f646dc46d846b346a1463945cc45b6458845734560454b4531451144de445143c943b243654361435f431d42e642ad41784171416c40de40d7405c403e402240143f953f463f373f333f233ee43ed13e953e8a3e473e1a3dd53da93da63cdd3caf3c8f3c703c413b563b4a3ac33a6d, 0xb4fab4cab459b3e0b3d1b382b358b294b288b17db117b109b0b1b054b04ab041b033b020afa5af92af3baedcaeaeaeaaae03ad61ace0ac45ac23abf7ab1faad3aa2baa13a96ea8e5a811a7b4a6f4a6e8a684a648a647a600a568a533a51aa509a4a2a48ea487a483a47aa45ca443a434a41ba40da405a402a3e9a392a34da322a2f9a2f5a26da256a203a1f3a1e4a1bba190a16fa088a069a05d9fe59fdb9fd49faf9e769dfb9dc79da29da09d889d339d119c989c779c349c129b6c9aed9ae09a279a1499fc99e2999b999498f998b99893981c97df97d6978d9760972697089677967496489641960b95f395ab958e957b95679558950e94f994a4949f94739469940593c693649351933e933c930392fc92c492b69299925b925692269217921691b5918490cc8f9b8eca8ea48e578de58dbe8d5f8d0a8ce38c738bea8aee8ad98a928a688a2289d789b989b089698962891b88ea889c88508749874886af865e85e385a185448530850784f48496845d844b842483d383d183ab8383836083458313830a830882b6822181a7817180d0809d80557fcc7f5a7e8f7e167dd67dae7d6a7d307d097cfd7cb37ca77c947c5d7c4f7c427bf17bd47bcd7b7f7b797b787b737b327b067aee7ac77abc7abb7a6a7a4a7a2a7a187a0879f679c979b579aa7973797179677961790f78eb7872785d780377f277da77a0779e76977635, 0xf3dcf3caf398f34af30af306f2d2f2bbf21ff1acf1abf176f14ef06befaceee9ee92ee56ee0eedf3ed3decececcdec90ec66ec4cec44ebf4ebb7ebb5eb3ceb37eb06eae7eaacea92ea6dea3aea0de9fee9fce9c4e9aee975e970e96ce960e921e8fde8f2e8dce8cbe8b1e8aae889e875e85ce850e808e7ece7e1e763e758e71ee6f5e6e1e66de63fe61fe5e6e5e2e5b0e571e534e4fde4b4e4a3e4a3e483e433e415e3c1e36ae291e26ee252e1d6e14ce133e066e057e010dfb9df6ddf44df2dded6dd82dcfadce0dc97dc1edb71db64db09db08da7bd9f8d9b6d98cd8f7d8d0d8b1d881d869d867d799d779d671d60bd603d5c6d3eed3ecd3bed360d35ed34ad31dd2d2d261d256d22bd20dd1dcd1d1d1b3d1acd148d091d07fd011cfcfcf9acf92cf83cf3ecf35ced8ced6ce6dce3dcdb4cd99cd4bccecccbccc6dcc55cc45cc41cbe9cbb7cb97cb69cb43cb1acad3ca41ca13ca04c9fac9dbc9c4c975c8a8c873c847c822c7c1c7a2c759c736c6bcc666c635c632c62dc594c549c51dc4cec4a4c45fc424c3e0c3c4c2aac295c232c21dc1b9c1a2c172c158c158c120c11cc0c1c0a3c068c027c00bbfdbbfdbbfdabfc7bfbdbf55bf1bbf16bedabeb5beb1bea5be2abe0ebdf7bdcdbda7bd94bd5dbd3cbd28bd02bcd9bb18bacaba24b9f5b8b5b898b839b830b7c9b7b1b704b6fcb6a5b675b626b5bfb5b7b598b542b53b, 0xff3bff13fef4fec8feabfe05fdaefd59fd38fc6cfc1dfc00fbeffbabfb6cfb46fb40fb39faf2faacfa5af9b3f92ff917f8e0f8cdf836f82cf7d1f7aaf783f735f6fcf6b0f667f643f627f61ef5a1f560f511f4edf429f3f7f3ef]
  | 8 => [0xfb6cf3dcec44ebb5e975e850e010d1accf9ace3dca04c975c068bfdbbf16bcd9af3ba405967791847bd47aee7ac7704e69bd601c5f565a3d578a5239502141713f373ee43e953e1a3a6d38102fef2c3d284621d01eac1d9217911600158e154f139712fb]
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
theorem z4_0 : ∀ i, 0 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 72 0 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 72 → Z 4 i = true := z4_0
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
theorem z5_1000 : ∀ i, 1000 ≤ i → i < 1139 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 139 1000 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 1139 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_250) z5_500) z5_750) z5_1000)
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
theorem z6_2250 : ∀ i, 2250 ≤ i → i < 2390 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 140 2250 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 2390 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_250) z6_500) z6_750) z6_1000) z6_1250) z6_1500) z6_1750) z6_2000) z6_2250)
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
theorem z7_1000 : ∀ i, 1000 ≤ i → i < 1069 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 69 1000 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 1069 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_250) z7_500) z7_750) z7_1000)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 50 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 50 0 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 50 → Z 8 i = true := z8_0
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740690138759253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446740690138759253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740690138759253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446740690138759253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_126304__k10

theorem PEqualNP.Outside.V_meta_126304__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740690138759253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740690138759253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_126304__k10.upper, PEqualNP.Outside.V_meta_126304__k10.lower⟩
