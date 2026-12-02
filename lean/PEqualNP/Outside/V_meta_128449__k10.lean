import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128449__k10

-- RunD engine adapted from V_meta_126460__k10 and V_meta_126403__k10 by foudress, Apache-2.0.

theorem engine_credit_foudress_V_meta_126460_k10_Apache2 : True := trivial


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

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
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

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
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

-- moveBits & lower_iso!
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

-- lower_slice!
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

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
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

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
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

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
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

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (_htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && zs.isPerm (S s i)


def probeSlot (hash displacement slotMask : Nat) : Nat :=
  let x := (hash ^^^ (displacement * 2654435769)) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  (y ^^^ (y >>> 13)) % (slotMask + 1)

def probeIndex (bucket slot : Nat → Nat) (bucketMask slotMask hash : Nat) : Nat :=
  let d := bucket (hash &&& bucketMask)
  if d = 0 then 0
  else slot (if d % 2 = 1 then d / 2 else probeSlot hash (d / 2) slotMask)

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
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
        intro hj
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

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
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
    -- Use gvN_step directly on roots=roots:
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


def rootCheck (dm T : Nat) (pairs : List (Nat × Nat)) (pool : List Nat)
    (S : Nat → Nat → List Nat) (htAt idxH : Nat → Nat → Nat)
    (count : Nat → Nat) (ori : List Nat → List Nat)
    (cutHitH : Nat → Nat → List Nat → Bool) (seed s : Nat) (ws : List Nat) : Bool :=
  decide (s + 1 < ws.length) || !(coversP pairs s ws) || scr dm T s pool ws ||
    (let zs := ori ws
     let h := hk seed zs
     cutHitH s h zs || foundH S count htAt idxH s h zs)

theorem lower_dag {dm T k : Nat} {roots : List Nat}
    {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH}
    (hd : dm &&& mask256 = dm)
    (hnc : isConstB dm T = false)
    (hnodup : (roots.map (· &&& dm)).Nodup)
    (hr1 : r1s = pairs.map Prod.fst) (hr2 : r2s = pairs.map Prod.snd)
    (hm : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (ho : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hdag : ∀ s ≤ k - 1, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true)
    (hroot : ∀ s < k, ((roots.map (· &&& dm)).sublists.all
      (rootCheck dm (T &&& dm) pairs pool S htAt idxH N ori cutHitH seed s)) = true) :
    Lower dm roots T k := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc' : ¬ IsConst dm T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs, hnd, hsub, hrun⟩ := reach_to_run hd hnc' hr ha
  let full := roots.map (· &&& dm)
  let zs := full.filter (fun x => decide (x ∈ ws))
  have hzsub : zs.Sublist full := List.filter_sublist
  have hp : ws.Perm zs := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnodup)).2 ?_
    intro x
    simp only [zs, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  have h := Run.perm hp hrun
  have hc := List.all_eq_true.1 (hroot s (by omega)) _ (List.mem_sublists.2 hzsub)
  have hl := run_len h
  simp only [rootCheck, show ¬ (s + 1 < zs.length) by omega, decide_false, Bool.false_or,
    coversP_ok hd pairs hpairs h, Bool.not_true, scr_no pool h, Bool.or_eq_true] at hc
  rcases hc with hcut' | hfound
  · exact hcut hcut' (ho h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hfound
    exact bar_all hd hr1 hr2 hm hSD hpairs ho hcut hdag s (by omega) _ hfound.1 (Run.perm hfound.2 (ho h))

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def stateWires {α : Type} (read : Nat → α) (width : Nat) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, ids => read (fld ids width 0) :: stateWires read width n (ids >>> width)

theorem stateWires_map {α β : Type} (f : α → β) (g : Nat → α)
    (h : Nat → β) (heq : ∀ i, h i = f (g i)) (width n ids : Nat) :
    stateWires h width n ids = (stateWires g width n ids).map f := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWires, heq, List.map_cons, ih]

def dom_24 : Nat := 0x110011
def goal_24 : Nat := 0x100001
def roots_24 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_24
def pairsG : List (Nat × Nat) := [(4, 20), (16, 20), (4, 0), (16, 0)]
def r1sG : List Nat := [0x4, 0x10, 0x4, 0x10]
def r2sG : List Nat := [0x14, 0x14, 0x0, 0x0]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x40404000000, 0x101010000000]
def goalM : Nat := goal_24 &&& dom_24
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x4
  | 3, 0 => 0x4
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 0
def HVM : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x4e
  | 3, 0 => 0x8d
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe234b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880004000402000200011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 21 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 4 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 4 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_24 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_24 == dom_24) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_24 goalM u ys) : RunD dom_24 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_24 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_24.map (· &&& dom_24)).sublists.all
  (rootCheck dom_24 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_24 roots_24 goal_24 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_24

theorem low_24 : Lower dom_24 roots_24 goal_24 4 := S_24.noCircuit

def dom_25 : Nat := 0x11001100110011
def goal_25 : Nat := 0x10001100100001
def roots_25 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_25 : Lower dom_25 roots_25 goal_25 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11001100000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_24

def dom_36 : Nat := 0x11001100
def goal_36 : Nat := 0x10000100
def roots_36 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_36
def pairsG : List (Nat × Nat) := [(12, 28), (24, 28), (24, 8), (12, 8)]
def r1sG : List Nat := [0xc, 0x18, 0x18, 0xc]
def r2sG : List Nat := [0x1c, 0x1c, 0x8, 0x8]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xc0c0c080808, 0x181818080808]
def goalM : Nat := goal_36 &&& dom_36
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 3
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0x6
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 0
def HVM : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0xc6
  | 3, 0 => 0x8d
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe2e4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88000004000400020002000001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 29 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 4 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 4 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_36 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_36 == dom_36) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_36 goalM u ys) : RunD dom_36 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_36 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_36.map (· &&& dom_36)).sublists.all
  (rootCheck dom_36 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_36 roots_36 goal_36 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_36

theorem low_36 : Lower dom_36 roots_36 goal_36 4 := S_36.noCircuit

def dom_37 : Nat := 0x1100110011001100
def goal_37 : Nat := 0x1000110010000100
def roots_37 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_37 : Lower dom_37 roots_37 goal_37 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110000000000, 12, 44)] (by decide +kernel) (by decide +kernel) low_36

def dom_46 : Nat := 0x11111111
def goal_46 : Nat := 0x10100101
def roots_46 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_46
def pairsG : List (Nat × Nat) := [(4, 20), (12, 28), (16, 20), (24, 28), (24, 8), (4, 0), (12, 8), (16, 0), (4, 28), (16, 28), (12, 20), (16, 8), (24, 20), (4, 8), (12, 0), (24, 0)]
def r1sG : List Nat := [0x4, 0xc, 0x10, 0x18, 0x18, 0x4, 0xc, 0x10, 0x4, 0x10, 0xc, 0x10, 0x18, 0x4, 0xc, 0x18]
def r2sG : List Nat := [0x14, 0x1c, 0x14, 0x1c, 0x8, 0x0, 0x8, 0x0, 0x1c, 0x1c, 0x14, 0x8, 0x14, 0x8, 0x0, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x40404000000, 0xc0c0c000000, 0x101010000000]
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HBW : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HVM : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x12
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880004040404020202020001111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9a9c65639a9c6563
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x170f170fe8f0e8f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 29 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 16 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 16 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x2
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 2 => 3
  | 3 => 5
  | _ => 0
def CVM : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x7
  | 3, 0 => 0x1e60
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_24 roots_24 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_46.map (· &&& dom_46)).sublists.all
  (rootCheck dom_46 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_46 roots_46 goal_46 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 4 := S_46.noCircuit

def dom_47 : Nat := 0x1111111111111111
def goal_47 : Nat := 0x1010111110100101
def roots_47 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_47 : Lower dom_47 roots_47 goal_47 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111111100000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_46

def dom_205 : Nat := 0x2222222222222222
def goal_205 : Nat := 0x2220222020200000
def roots_205 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_205
def pairsG : List (Nat × Nat) := [(49, 53), (5, 21), (9, 41), (49, 57), (25, 29), (13, 45), (17, 21), (5, 37), (25, 57), (33, 37), (33, 41), (13, 29), (13, 61), (9, 45), (1, 37), (33, 53), (1, 41), (33, 57), (5, 53), (9, 29), (17, 29), (49, 61), (25, 61), (5, 45), (9, 57), (1, 21), (17, 57), (17, 53), (5, 29), (33, 45), (25, 41), (13, 21), (49, 21), (25, 21), (13, 37), (13, 41), (49, 41), (49, 37), (5, 61), (1, 45), (1, 29), (33, 61), (9, 61), (17, 61), (1, 57), (1, 53), (25, 45), (13, 57), (9, 37), (17, 41), (17, 37), (33, 21), (13, 53), (49, 29), (5, 41), (9, 21), (25, 53), (49, 45), (1, 61), (17, 45), (5, 57), (33, 29), (9, 53), (25, 37)]
def r1sG : List Nat := [0x31, 0x5, 0x9, 0x31, 0x19, 0xd, 0x11, 0x5, 0x19, 0x21, 0x21, 0xd, 0xd, 0x9, 0x1, 0x21, 0x1, 0x21, 0x5, 0x9, 0x11, 0x31, 0x19, 0x5, 0x9, 0x1, 0x11, 0x11, 0x5, 0x21, 0x19, 0xd, 0x31, 0x19, 0xd, 0xd, 0x31, 0x31, 0x5, 0x1, 0x1, 0x21, 0x9, 0x11, 0x1, 0x1, 0x19, 0xd, 0x9, 0x11, 0x11, 0x21, 0xd, 0x31, 0x5, 0x9, 0x19, 0x31, 0x1, 0x11, 0x5, 0x21, 0x9, 0x19]
def r2sG : List Nat := [0x35, 0x15, 0x29, 0x39, 0x1d, 0x2d, 0x15, 0x25, 0x39, 0x25, 0x29, 0x1d, 0x3d, 0x2d, 0x25, 0x35, 0x29, 0x39, 0x35, 0x1d, 0x1d, 0x3d, 0x3d, 0x2d, 0x39, 0x15, 0x39, 0x35, 0x1d, 0x2d, 0x29, 0x15, 0x15, 0x15, 0x25, 0x29, 0x29, 0x25, 0x3d, 0x2d, 0x1d, 0x3d, 0x3d, 0x3d, 0x39, 0x35, 0x2d, 0x39, 0x25, 0x29, 0x25, 0x15, 0x35, 0x1d, 0x29, 0x15, 0x35, 0x2d, 0x3d, 0x2d, 0x39, 0x1d, 0x35, 0x25]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := []
def goalM : Nat := goal_205 &&& dom_205
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HBW : Nat → Nat
  | 3 => 1
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 1
  | _ => 0
def HVM : Nat → Nat
  | 3 => 1
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 12
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe44
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88888888000000022220000222200008800880088008802020202020202020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x22280231202286098b2648334c700159c191c40ec14839341050804c908418a2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdf57fefc6de7f7ad75b8bf439f7e995b3e62dfd875fb3d3cefbd6fe7bafcfaf3
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 62 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 64 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 64 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_205 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_205 goalM u ys) : RunD dom_205 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_205 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_205.map (· &&& dom_205)).sublists.all
  (rootCheck dom_205 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_205 roots_205 goal_205 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_205

theorem low_205 : Lower dom_205 roots_205 goal_205 4 := S_205.noCircuit

def dom_282 : Nat := 0x300030003000300
def goal_282 : Nat := 0x200030000000100
def roots_282 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_282
def pairsG : List (Nat × Nat) := [(9, 41), (56, 57), (25, 57), (24, 8), (56, 40), (9, 8), (24, 57), (9, 57), (24, 40), (25, 41), (56, 41), (9, 40), (56, 8), (25, 8), (24, 41), (25, 40)]
def r1sG : List Nat := [0x9, 0x38, 0x19, 0x18, 0x38, 0x9, 0x18, 0x9, 0x18, 0x19, 0x38, 0x9, 0x38, 0x19, 0x18, 0x19]
def r2sG : List Nat := [0x29, 0x39, 0x39, 0x8, 0x28, 0x8, 0x39, 0x39, 0x28, 0x29, 0x29, 0x28, 0x8, 0x8, 0x29, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909080808, 0x181818080808, 0x191919080808]
def goalM : Nat := goal_282 &&& dom_282
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HBW : Nat → Nat
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x24
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c00000000030000000300000080008000800080100010001000100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1412f75eaaa5555a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd700c646c7b938
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 58 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 16 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 16 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_282 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_282 goalM u ys) : RunD dom_282 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_282 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_282.map (· &&& dom_282)).sublists.all
  (rootCheck dom_282 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_282 roots_282 goal_282 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_282

theorem low_282 : Lower dom_282 roots_282 goal_282 4 := S_282.noCircuit

def dom_283 : Nat := 0x303030303030303
def goal_283 : Nat := 0x200030100000101
def roots_283 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_283 : Lower dom_283 roots_283 goal_283 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300, 33, 41)] (by decide +kernel) (by decide +kernel) low_282

def dom_298 : Nat := 0x303030300000000
def goal_298 : Nat := 0x200030100000000
def roots_298 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_298
def pairsG : List (Nat × Nat) := [(49, 57), (56, 57), (33, 41), (56, 40), (33, 32), (48, 32), (33, 57), (48, 57), (33, 40), (48, 40), (49, 41), (56, 41), (49, 32), (56, 32), (48, 41), (49, 40)]
def r1sG : List Nat := [0x31, 0x38, 0x21, 0x38, 0x21, 0x30, 0x21, 0x30, 0x21, 0x30, 0x31, 0x38, 0x31, 0x38, 0x30, 0x31]
def r2sG : List Nat := [0x39, 0x39, 0x29, 0x28, 0x20, 0x20, 0x39, 0x39, 0x28, 0x28, 0x29, 0x29, 0x20, 0x20, 0x29, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x212121202020, 0x303030202020, 0x313131202020]
def goalM : Nat := goal_298 &&& dom_298
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HBW : Nat → Nat
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x24
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000000030003000000000080808080000000101010100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfeab280a95556aaa
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc3cfcf4cc7b338
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 58 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 16 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 16 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_298 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_298 goalM u ys) : RunD dom_298 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_298 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_298.map (· &&& dom_298)).sublists.all
  (rootCheck dom_298 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_298 roots_298 goal_298 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_298

theorem low_298 : Lower dom_298 roots_298 goal_298 4 := S_298.noCircuit

def dom_303 : Nat := 0x33003300330033
def goal_303 : Nat := 0x30003100300001
def roots_303 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_303 : Lower dom_303 roots_303 goal_303 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200220022, 0, 1)] (by decide +kernel) (by decide +kernel) low_25

def dom_310 : Nat := 0x3300000033
def goal_310 : Nat := 0x3100000001
def roots_310 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_310
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (33, 37), (1, 0), (4, 0), (33, 32), (1, 37), (4, 37), (1, 32), (4, 32), (5, 36), (33, 36), (5, 0), (33, 0), (1, 36), (5, 32)]
def r1sG : List Nat := [0x4, 0x5, 0x21, 0x1, 0x4, 0x21, 0x1, 0x4, 0x1, 0x4, 0x5, 0x21, 0x5, 0x21, 0x1, 0x5]
def r2sG : List Nat := [0x24, 0x25, 0x25, 0x0, 0x0, 0x20, 0x25, 0x25, 0x20, 0x20, 0x24, 0x24, 0x0, 0x0, 0x24, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x10101000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_310 &&& dom_310
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HBW : Nat → Nat
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x12
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000030000000308800000089100000011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x28249693fd6e0291
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe74cc700c6ff39
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 38 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 16 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 16 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_310 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_310 goalM u ys) : RunD dom_310 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_310 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_310.map (· &&& dom_310)).sublists.all
  (rootCheck dom_310 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_310 roots_310 goal_310 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_310

theorem low_310 : Lower dom_310 roots_310 goal_310 4 := S_310.noCircuit

def dom_317 : Nat := 0x3300330033003300
def goal_317 : Nat := 0x3200330030000100
def roots_317 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_317 : Lower dom_317 roots_317 goal_317 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220022002200, 8, 9)] (by decide +kernel) (by decide +kernel) low_37

def dom_326 : Nat := 0x33003300
def goal_326 : Nat := 0x30000100
def roots_326 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_326 : Lower dom_326 roots_326 goal_326 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200, 8, 9)] (by decide +kernel) (by decide +kernel) low_36

def dom_329 : Nat := 0x3300330033003300
def goal_329 : Nat := 0x3200330030000100
def roots_329 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_329
def pairsG : List (Nat × Nat) := [(9, 41), (12, 28), (25, 29), (56, 57), (56, 60), (13, 45), (25, 57), (12, 44), (24, 28), (13, 29), (24, 8), (56, 40), (12, 8), (9, 8), (12, 29), (13, 61), (9, 45), (12, 60), (24, 57), (56, 61), (9, 29), (12, 45), (25, 61), (24, 29), (9, 57), (24, 60), (24, 40), (56, 44), (25, 41), (25, 28), (13, 44), (12, 40), (13, 28), (13, 41), (56, 41), (56, 28), (9, 40), (56, 8), (13, 8), (25, 8), (24, 61), (9, 61), (12, 61), (25, 45), (13, 57), (24, 44), (9, 28), (12, 41), (25, 60), (56, 29), (24, 41), (56, 45), (13, 60), (9, 44), (13, 40), (25, 40), (9, 60), (12, 57), (24, 45), (25, 44)]
def r1sG : List Nat := [0x9, 0xc, 0x19, 0x38, 0x38, 0xd, 0x19, 0xc, 0x18, 0xd, 0x18, 0x38, 0xc, 0x9, 0xc, 0xd, 0x9, 0xc, 0x18, 0x38, 0x9, 0xc, 0x19, 0x18, 0x9, 0x18, 0x18, 0x38, 0x19, 0x19, 0xd, 0xc, 0xd, 0xd, 0x38, 0x38, 0x9, 0x38, 0xd, 0x19, 0x18, 0x9, 0xc, 0x19, 0xd, 0x18, 0x9, 0xc, 0x19, 0x38, 0x18, 0x38, 0xd, 0x9, 0xd, 0x19, 0x9, 0xc, 0x18, 0x19]
def r2sG : List Nat := [0x29, 0x1c, 0x1d, 0x39, 0x3c, 0x2d, 0x39, 0x2c, 0x1c, 0x1d, 0x8, 0x28, 0x8, 0x8, 0x1d, 0x3d, 0x2d, 0x3c, 0x39, 0x3d, 0x1d, 0x2d, 0x3d, 0x1d, 0x39, 0x3c, 0x28, 0x2c, 0x29, 0x1c, 0x2c, 0x28, 0x1c, 0x29, 0x29, 0x1c, 0x28, 0x8, 0x8, 0x8, 0x3d, 0x3d, 0x3d, 0x2d, 0x39, 0x2c, 0x1c, 0x29, 0x3c, 0x1d, 0x29, 0x2d, 0x3c, 0x2c, 0x28, 0x28, 0x3c, 0x39, 0x2d, 0x2c]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x90909080808, 0xc0c0c080808, 0xd0d0d080808]
def goalM : Nat := goal_329 &&& dom_329
def NN : Nat → Nat
  | 3 => 1
  | 4 => 13
  | 5 => 16
  | 6 => 2
  | _ => 0
def HBW : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 6
  | 6 => 3
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | 4 => 3
  | 5 => 7
  | 6 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0x902906
  | 5, 0 => 0xb00009082186
  | 6, 0 => 0x6
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 5
  | 6 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 1
  | 4 => 15
  | 5 => 18
  | 6 => 2
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0x8b6304571ad0c209
  | 5, 0 => 0x3ca019c1000981725a45a8c8
  | 6, 0 => 0x18
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3d823
  | 4, 0 => 0x61480473163462d44473082472d01471481462c8047310244142047312847b105472c814718814
  | 5, 0 => 0x39050a39ac5a15cd620ca0731684839882a81cc2911cc4182ae620e55039060a398829140c414080731644039862239ac4155cc4142b1731055
  | 6, 0 => 0x731064731054
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00cc00cc000003300330030003000cc00cc00c0000003300330000000000cc00c000cc00c003300000033000000c800c800c800c803200320000000000c4004400c4004403000300030003000c0000000c000000220022002200220044004400440044003000300030003000c0000000c0000001000100010001000000cc000000cc00000000033003300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc8f29ac3ecc0d5c25a946fc82adaba00a002c0808081800a002c08080818edfbdeffeeedffec8f29ac3ecc0d5cbf1ded3f173f2e700000000000000060ea52c8eae5d9a2509443c022d2a20000000000000009f15ad37151a26560ea52c8eae5d9adaf6bbc3fdd2d5dc8f29ac3ecc0d5c40e212c0e8c0d18370d653c133f2a3ff5ffd3f7f7f7e7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffff1fffffcbfffffff1fffffcbfffffff1fffffcbffffdbf16df6f88f9f3b7f096bffc3fe313570923dec35ef3fff0f7bffc3fff3dbf065b6f80f99f367f9eedaff96d3b6f096afbc3b6113470922dac31660e9f0611fdc26d9f160f9ee023d922c490f695043c492001000010400480c000f084003c00ceca8f6dc213ca100240e920907706
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe102a103a102a100610361026100510351022103210221000003000200010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 62 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 60 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 60 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 18 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 18 0 = true)
def wireS (i : Nat) := if i < 18 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 18
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 5 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 5 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 4 => 8
  | 5 => 5
  | 6 => 1
  | _ => 0
def CBM : Nat → Nat
  | 4 => 7
  | 5 => 7
  | 6 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x204ce4e02020c02
  | 5, 0 => 0xba8ea10bc6
  | 6, 0 => 0x1
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 4 => 10
  | 5 => 9
  | 6 => 6
  | _ => 0
def CVM : Nat → Nat
  | 4 => 26
  | 5 => 32
  | 6 => 1
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | 4, 0 => 0x124000002abafa313613f1187f60b6c547b52b857f90080016a3c19e789f8005246c
  | 5, 0 => 0x3306219006381202120240198140008ef904eac781055335de2d1a04856247c9f500e3
  | 6, 0 => 0x24
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 16 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 1 => checkCutEntry dom_282 roots_282 4 s ws hint
  | 2 => checkCutEntry dom_317 roots_317 6 s ws hint
  | 3 => checkCutEntry dom_326 roots_326 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_329 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_282 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_317 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_326 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_329 goalM u ys) : RunD dom_329 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_329 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_329.map (· &&& dom_329)).sublists.all
  (rootCheck dom_329 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_329 roots_329 goal_329 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_329

theorem low_329 : Lower dom_329 roots_329 goal_329 7 := S_329.noCircuit

def dom_330 : Nat := 0x3333333333333333
def goal_330 : Nat := 0x3230333130300101
def roots_330 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_330 : Lower dom_330 roots_330 goal_330 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300330033003300, 33, 41)] (by decide +kernel) (by decide +kernel) low_329

def dom_334 : Nat := 0x333300003333
def goal_334 : Nat := 0x333100000101
def roots_334 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_334 : Lower dom_334 roots_334 goal_334 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x330000003300, 33, 41)] (by decide +kernel) (by decide +kernel) low_310

def dom_345 : Nat := 0x33333333
def goal_345 : Nat := 0x30300101
def roots_345 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_345 : Lower dom_345 roots_345 goal_345 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 0, 1)] (by decide +kernel) (by decide +kernel) low_46

def dom_348 : Nat := 0x3333333300000000
def goal_348 : Nat := 0x3230333100000000
def roots_348 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_348 : Lower dom_348 roots_348 goal_348 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303000000000, 33, 37)] (by decide +kernel) (by decide +kernel) low_298

def dom_349 : Nat := 0x3333333333333333
def goal_349 : Nat := 0x3230333130300101
def roots_349 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_349
def pairsG : List (Nat × Nat) := [(4, 20), (49, 53), (5, 21), (9, 41), (48, 52), (12, 28), (49, 57), (25, 29), (4, 36), (56, 57), (16, 20), (56, 60), (13, 45), (17, 21), (5, 37), (25, 57), (12, 44), (33, 37), (24, 28), (33, 41), (13, 29), (1, 0), (24, 8), (56, 40), (4, 0), (12, 8), (9, 8), (33, 32), (16, 0), (48, 32), (12, 29), (13, 61), (9, 45), (48, 53), (1, 37), (12, 60), (33, 53), (1, 41), (4, 28), (4, 37), (33, 57), (5, 53), (24, 57), (16, 21), (56, 61), (48, 57), (9, 29), (16, 52), (12, 45), (17, 29), (49, 61), (48, 60), (25, 61), (24, 29), (5, 45), (9, 57), (4, 44), (1, 21), (24, 60), (17, 57), (17, 53), (16, 28), (4, 21), (4, 52), (5, 29), (33, 45), (12, 20), (24, 40), (56, 44), (33, 40), (25, 41), (16, 8), (48, 40), (25, 28), (13, 21), (1, 32), (49, 21), (4, 32), (56, 52), (13, 44), (12, 36), (17, 20), (49, 52), (12, 40), (24, 20), (5, 36), (48, 20), (25, 21), (13, 37), (13, 28), (13, 41), (4, 8), (49, 41), (16, 32), (49, 37), (48, 36), (1, 8), (56, 41), (5, 20), (56, 28), (33, 36), (9, 40), (56, 8), (17, 0), (9, 0), (13, 8), (12, 0), (5, 0), (25, 8), (49, 32), (48, 0), (24, 0), (56, 32), (33, 0), (4, 29), (5, 61), (1, 45), (4, 60), (16, 53), (16, 57), (48, 61), (1, 29), (33, 61), (4, 45), (24, 61), (9, 61), (16, 29), (17, 61)]
def r1sG : List Nat := [0x4, 0x31, 0x5, 0x9, 0x30, 0xc, 0x31, 0x19, 0x4, 0x38, 0x10, 0x38, 0xd, 0x11, 0x5, 0x19, 0xc, 0x21, 0x18, 0x21, 0xd, 0x1, 0x18, 0x38, 0x4, 0xc, 0x9, 0x21, 0x10, 0x30, 0xc, 0xd, 0x9, 0x30, 0x1, 0xc, 0x21, 0x1, 0x4, 0x4, 0x21, 0x5, 0x18, 0x10, 0x38, 0x30, 0x9, 0x10, 0xc, 0x11, 0x31, 0x30, 0x19, 0x18, 0x5, 0x9, 0x4, 0x1, 0x18, 0x11, 0x11, 0x10, 0x4, 0x4, 0x5, 0x21, 0xc, 0x18, 0x38, 0x21, 0x19, 0x10, 0x30, 0x19, 0xd, 0x1, 0x31, 0x4, 0x38, 0xd, 0xc, 0x11, 0x31, 0xc, 0x18, 0x5, 0x30, 0x19, 0xd, 0xd, 0xd, 0x4, 0x31, 0x10, 0x31, 0x30, 0x1, 0x38, 0x5, 0x38, 0x21, 0x9, 0x38, 0x11, 0x9, 0xd, 0xc, 0x5, 0x19, 0x31, 0x30, 0x18, 0x38, 0x21, 0x4, 0x5, 0x1, 0x4, 0x10, 0x10, 0x30, 0x1, 0x21, 0x4, 0x18, 0x9, 0x10, 0x11]
def r2sG : List Nat := [0x14, 0x35, 0x15, 0x29, 0x34, 0x1c, 0x39, 0x1d, 0x24, 0x39, 0x14, 0x3c, 0x2d, 0x15, 0x25, 0x39, 0x2c, 0x25, 0x1c, 0x29, 0x1d, 0x0, 0x8, 0x28, 0x0, 0x8, 0x8, 0x20, 0x0, 0x20, 0x1d, 0x3d, 0x2d, 0x35, 0x25, 0x3c, 0x35, 0x29, 0x1c, 0x25, 0x39, 0x35, 0x39, 0x15, 0x3d, 0x39, 0x1d, 0x34, 0x2d, 0x1d, 0x3d, 0x3c, 0x3d, 0x1d, 0x2d, 0x39, 0x2c, 0x15, 0x3c, 0x39, 0x35, 0x1c, 0x15, 0x34, 0x1d, 0x2d, 0x14, 0x28, 0x2c, 0x28, 0x29, 0x8, 0x28, 0x1c, 0x15, 0x20, 0x15, 0x20, 0x34, 0x2c, 0x24, 0x14, 0x34, 0x28, 0x14, 0x24, 0x14, 0x15, 0x25, 0x1c, 0x29, 0x8, 0x29, 0x20, 0x25, 0x24, 0x8, 0x29, 0x14, 0x1c, 0x24, 0x28, 0x8, 0x0, 0x0, 0x8, 0x0, 0x0, 0x8, 0x20, 0x0, 0x0, 0x20, 0x0, 0x1d, 0x3d, 0x2d, 0x3c, 0x35, 0x39, 0x3d, 0x1d, 0x3d, 0x2d, 0x3d, 0x3d, 0x1d, 0x3d]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_349 &&& dom_349
def NN : Nat → Nat
  | 3 => 3
  | 4 => 49
  | 5 => 525
  | 6 => 641
  | 7 => 91
  | 8 => 3
  | _ => 0
def HBW : Nat → Nat
  | 3 => 3
  | 4 => 9
  | 5 => 9
  | 6 => 9
  | 7 => 7
  | 8 => 2
  | _ => 0
def HBM : Nat → Nat
  | 3 => 0
  | 4 => 15
  | 5 => 255
  | 6 => 255
  | 7 => 31
  | 8 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x4
  | 4, 0 => 0x53026020d0782222060201a040a0082c07
  | 5, 0 => 0xe08737e06106b418260663c4c04af88070002f55ea606010181410a88e0000001008400aa783010040300a9610005240804120380000040f820020d0000804a280800020501a7e06120d000060508a7b39988025e040201820060c0c252180848408008d8000103000180c007f81804fb0201004f97bb8c28086cb3c0c0a03334040c030080400628a8240200001820202040000a010097e0400020080e080017202042d4000e030000400092cc7c0201000101255818b40a02068049d010180499000092a06012340008020081820010080c0204018040200018008738818040a06184005d01000b606269243c0201018000c000188a0000008043f120107a06020306e0c020086206000b404081489404230300800060e800260e000340405
  | 6, 0 => 0x6320000e01010a1d5e5f1c300e086d4082c0610b3e0e01040a806ca820b40a20029540208028059302088040203050001a010900c0cc7890240401008144e100080404c5deece0004008140aaa80839310e1402c0c0921a523802018391d0403a2a021706004040002004048982008048880804020008014042502000080041c100a010120a2e7f8300c02010100036020f8280408009decb020082408070604406050104016628280c02020401400032ec0402040102cb7010183002020195e085580014a50328c4c04020481c0601008080001018088704008fe0a0009824023d8080077010500834399000c0202000e2610216408142b80808471a8000c02050080818010980400010100415078280c0d010104409000082406040401c0c
  | 7, 0 => 0x88b151e048c202380909420a140804741170445f0930201060e98403
  | 8, 0 => 0x2
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 10
  | 6 => 10
  | 7 => 7
  | 8 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 3
  | 4 => 57
  | 5 => 612
  | 6 => 747
  | 7 => 106
  | 8 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x63
  | 4, 0 => 0x192c4301b5a26a900dae7782bd7004b511580085633c00007e0aa66401dc52c2c126400c3a1970753428b8a
  | 5, 0 => 0x6c441151a72d8bc390003819514d1b2c85b0b4000fd281c800000a907cea001b6675a079c00288971d800389180888344c0b234280290630c0271d2d4f18d51c32709ab240cf00000144480749d2984a65c9e000595cd0d2f9750d0002945500000098cc000825156c0a800000de7580000000001550b15172460001156213b061e14e56d495d9020df5094c424752e81711c000013f340f4228004d46b000f9001a60008b000b81b1b31f594001fa0343b000105d99e73db23dc67220121cc007ec008280052c58670003b8133c46d548f219167188007790c3b45f2cd4e5f51709d906ec00001205f0007dc81000001dc00354d70016e0394d001d5000004a98e81cf00b8b7000876b4f678000000e84f800000b0601dc5adf6001697483a2ec00614000009b4e1f2158000004e62c006644c171e66b0924ccff7e11d324110018f81168598e63b1b775c5a001db26493444233496523c6115c006f89c1d0780f00078c006d4165c8851a1302f470489895412f420e11112c100d6055f37a8a340c7e3edf92c4655786a231827b47b0bc191e609090e3441ef1187c551842685242c4f6bd71769cb135317b82b469f03f543364f5628ef4006f32d63558450c5ff36dd31b8a100c860105d0e0c4690cd83421200c6251077c51e52141660d31e85e6191c688ac7953a71489375495e578659b9734c16852b351a574206211ae745a84056f0d5b0775e256ce567cfe2444b580254c9aa29d5c7f0142d5162d009711bf2602043dbc57d77801d43e8070dd9b82050565a3078dc0fa050700f329e41fd0a529053cd7b01962718293460c39caa4f557491fe499df1c4632e4ab7201b3f12e291fd2a17a604d85f83d47caf7a5873160b5a991649a9729c1590c7
  | 5, 1 => 0x1936e836000963399a7b0007317f808c84488e4d1610000048df53a5b80015d00000630eb56000301b4001707ad5a001360c1297d1448040c369370cc001a40570146000002fdc30011400521738f8760a04650e53c000e5020004910c00000005009f000ad80d532b80000104001e85d01a6f52760c6625400000c200042
  | 6, 0 => 0x8482a354cd359316698a87e64001b586dd1994000006d174003b11b02c00214886740e1dc009cc00045c45c80034c001560e000e74024f00256819df70c3f1a9d685e2b6b8da87000304443d0002289e539c04ce3906241001e41fc3a048c3001a6000590024a93400461bf689898290d1f65b0017f7c8f5170ac000ee001ff610bf3fe630024e901cd7e0166a5037854a6f400148349993d5d40047c6c33c001e4000003d0c05f62000000007cd4c03400a0400489960015d9f80012c46088608cc0800278000750026c2bd9c6523d0f0007c5829f0002cd6b3b559320d73d800002768b1cc5edc60b63592400811b383e244c00045c000009400083000a18b40000056989155565354213805fd58cc6001955d80041d23232106ecb87a0be72862248033a400704001ae2e025a404c90518272127414e3c238007d0fc2d25767c008a9c97de3b9e40011e6a000007207b209b29b51c8a13b134c29b9267a6608098029c05642773ee674d570161435163276d142746406d640f8a69fdb7694db581128212e8e177131204791d28270644106b5b61d85e7ea165012d64a264b1c22ec89748d88827a1d132310b173db42ac7c205241cc21965ed778ce19dd02a2751521926c5a2900108cc0550fe59c4107a6b9307043cb916e2528c375c5f5415688763409050739987b983051b95b65f888dc909d45850c82471424e224d067c07e678ba89c266f1084850a75d25801628e8d4244807bdea91c2f74c33714aa05e30445741bcf0830783cc63120a9325447e5ab8525e8c49f1b88b21a0b5bd994580721ce59715b2f12fa00e42896c2d898054fd4a81f9215f259a037d5a9154b7d8eb5980c614ad8dc6890d654e1af9125568e15605b1409eb3bc255f4e6
  | 6, 1 => 0x14d0c92b0000031400984b56b1e60659b068008fc207688d42c00075517b07a4dd416e0d927000968ae5e400000005200000004000d0000008d96a381527658c3a002000663a9cb7617a5cc002c8280014f9a629438390003b0ad13974381940a94461000973e6210018d00000331562640065de34d88f2c0c70c472144f1114f25080051e182692769c000d81c948fa34a1a7895713e074d0004e64612a7d00101770de0ba3e294690a4006f9b0001040d5ba9611988d8e00193440ca10a7b71e549bda84e8434a400571875a4009a00000006001589c95e5f8e15e00000057000d12dde7844956844e32de00022f469533e0e30017c12400878002f5aa4a00f940007ec2c8358f80d49754dd794007f93e100007f13c9c56e4fe4b001dd618003dd8b81400
  | 7, 0 => 0x1561049b3ac02835df180159db8a000b0052509a31eb4a805801d27921cc806801928247db033421b80003402020aa235000230596b8b8095018530079ecf78adc9b1331352007579c903ad330151121b6912d18a2c601221acc77ec4543
  | 8, 0 => 0x1b
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 52
  | 6 => 60
  | 7 => 60
  | 8 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xb9a81a3a47e683e1c8773
  | 4, 0 => 0xb9a860404cc846e604b9a5604e4604017144b9a46e2d4b9b160404cca960404b9a45a404a46860404b9a469604d3b9a91a4d3a97e144b9a47e274bb8e7b604e6b9a97e4cc84402d4756040144b96e60174e1b977404d3bb72604a46e68604b97e2d174cf847e2d4e1c860494a46e60144b9a560404b9a42d1a4e1b9af1a4a47e2d144cc8b60404cc88604048460400c4b9b1604e4b9402d174b97e752d4b9a47e214cd845f404a468604e4d3af7e684b9a47e6e4bb8e7b2d4cf7e702d4a4402d144d3b9a9794d3b97e164e1b9774e4b975402d4d3bb722d4d3c877584
  | 5, 0 => 0xb98e7e601c500d3af6e6860500d3b9a76040500dab9956040500e6b9966040500b98e7e7b2d500d3b98b6e60500d3b9722d1a500d37e2d1814500b97e2d180a500d3b96e6019500d5b98e601a500d3b98e603c500d3b991847e500b977756040500d3bb8e2d21500b9b2a46040500b98e7e7b21500d37e722d14500b97e722d0a500d38e402d14500d3b9a66040500b98e402d0a500d3b960490d500d3d0b972605d3b98e604022600e6cd84604e500d3846e6860500d3c7af6040500d3b9492d1a500c8b9a46040500dab9604e18500a4604e4014500d3b9726e60500d3b98b7e2d500d3b9826e60500b9a4604840500d3b97e2d19500d3b954402d500d3b9a95840500cf8e7b6040500b9af7b6040500d3b9a4402d500d3d0b96049500d3b9a97e4e500d3b98e603950000b9a46e60400b984604006500d3b9af7d40500d3b986402d500d3af6e6014500b9af6e600a500e6c8846040500d3b99b2d1a500d3cc8e402d500d3b9846021500d3b97e722d500d3b99c604e500d3b97e2118500b9845c402d500d3b9af2d1a500dab98e7e60500d5b98e7e60500d368604e18500d3ccac6040500d3b9b36040500d38e2d2114500d3b97c6049500b98e2d210a500d3b9a26040500d3b9775840500e1b9604e49500b98e7e2d07500d3b97e7221500b98f402d0a500c8b98e7b60500d38e6e682d50000b9a47e2d400d3b9a97e60500d3af7e2d14500d3846e60145008e7b604e14500b9af7e2d0a500b9846e600a500b98e7e7b6e500e3b98e6040500d3b97e492d500d38e6e6023500d3b9796f60500d3b9766040500d3b9842d1a500dfb9a46040500d38e601a14500b98e756040500b98e601a0a500d3b9796049500d3b98e603d500d38e7e6860500d3bb8e7e60500d3b9986040500e38e6e6860500d38e6e6011500d3b92d251a500e6b9846e60500d3b9837e2d500e1b98e6960500dab9af604e500d3b989402d500d38e605014500b97e7b2d18500d3c78e402d500d3847e2d14500b9847e2d0a5008e7e60140a500d3cf8e7e2d500b98e60401c500d3b9846e60500d37e2d2514500b97e2d250a500d3b97e2d24500d3c8604914500e2d3b9774e500c8b960490a500d3b97e6e18500ceb98e7e2d500604e49140a500b97e7b722d500d3c8605849500b98e7b402d500d3402d1814500b9402d180a500d3b96e60255008e6040370a500d38e6e2d14500b98e6e2d0a500e6b9847e2d500d6b984402d500d3b9af7e21500d3b96e6460500d3b97e726e500cdb9a47e60500c2b9a4604e500d3af68604e500da8e604014500e18e604014500d3b9847e2d500e18e604036500d3b98e601b500d3b98b402d500d3b988402d500d3b9402d195008460401413500d3b9604026500d3b984796050000cc846040400d3a9604014500b9a960400a500d3b9847e21500d3b992604e500d3b97e642d500d349402d145008e60514014500b949402d0a500d3b98e6e2d500d38468604e500b98e60420a500b98e7b2d21500d3b97e2521500d3b98e7e6d500d3c781604e500b9a46e604e500cf8e7e7b2d500d3b972402d500d3b982402d5008e6860400a500b9af7e7b2d500dab98e6040500d5b98e6040500e1b98e6040500dbb9a46040500d38d604014500dab98e4e2d500d5b98e4e2d500b98d60400a500e6b9a96040500b9a4604e36500d38e6c6014500d3b9a94e33500b98e6c600a500d3c6b96049500ccb9846040500e3b98e6e60500d38e604414500d38e696014500d377604014500b98e69600a500b97760400a500d39b402d14500d3cc604e49500d3b9af7e6e500dbcc8e6040500b99b402d0a500b98b605c40500b988605c40500b98e7b601a500d3b974604050000b9a4402d400d3b9a96040500d3af402d14500d3b9a94e2d500b9af402d0a500b9a47e6040500b98e605140500d38e604e0e500e684604e145d3b96049400b600e684604e36500b9a4604c40500b9847e7b2d500d3b97c71605008e7e7b6014500d3b9604e16500d38e684e2d500d3bb8e4e2d500d38e60400c500d3cc8e6c60500b97e7b2d25500d3b9847e6e500d0b98e7b2d500d3b9722d21500d384402d14500b984604000500b984402d0a500d3b994604e500d38e604028500dbb98e7b60500d3b9774e2d5008e6040140a500d3b98e7e2b500d3b99f60405008e4e2d140a500d3c78e7e60500b97b72604e500d3402d2514500b9402d250a500d3b9402d24500e1c88e6040500d38e604e11500e2b9a46040500b98e604038500d3cd8e5f40500d3b98e662d500b98e605940500d3b960401e500e6b984402d500d3b972601a5
  | 5, 1 => 0xb97e72600a50084605c4014500d3b96e2d18500d3b9a6604e500d3b946402d500cc8e604d40500d3b996402d500d3b0686040500d3b9402d25500d3b960491a500e6b9a46040500d3d0b9722d500d38e626040500e6cd846040500d3b9902d1a500d3b964402d500dab9604018500cc84604e40500e1b96040185008f6040140a500deb98460405008e6e68600a500d3b9a9584e500e6c88e604d500dab98e6e60500e1b98e6e60500d37e604914500b97e60490a500cc8e846040500e6c884604e500d3b980402d500d3b9a97e40500d3cc8e6040500d3b98e392d500b9846e6b60500d3b9a96e60500d3b9842d21500d3b99c6040500dab9876040500d389604014500b98960400a500c78e60400a500d38e602114500d5b98e7e2d500b98e60210a500d3b9a2604e500d3b977584e500dbb98e7c60500d368604018500b98e7e6007500b9a44e402d500d3b96c6018500e1b9604940500d38e605240500d3b98d6e60500d3b9696018500d3b99a60405008e7b604014500d3b9a97e2d50000b9604017400d3b976604e500604018140a500d3b97e702d500d3b984601a500b9a46040335008e6e60140a500b98e60402f500d3b9af6e2d500d3b9ad6040500d3b98e7e6a500d3b960251a500d7b98e6040500d38e2d1a14500b98e2d1a0a500d3b98e3d2d500d3bb8e7e2d500e1b99b6040500b9a460402d500d3847e6014500d3c78e4e2d500d3b98d7e2d500dab9af6040500e1b9af6040500d3cf8e7e60500d38b604014500b98b60400a500d388604014500b98860400a500d360401914500d37e602514500d3b97e772d500b97e60250a500d2b9a460405008e7e2d140a500ceb98e7e60500b97e7b7260500b98e7b6040500d3b9846e2d500d3b98c7e2d500b98e7b4e2d500e2d3b97740500d3b9ae6040500604940140a500d38e6e6014500b98e6e600a500e6b9847e60500d6b9846040500e1b9a36040500d3b06e6860500d3b96e2d25500e6b98b6040500e6b9886040500dab9846040500e1b9846040500d3b98e2d1a500e6b9604019500d372604014500d382604014500b97260400a500b98260400a500d38e7c6014500e1b98a6040500d3b9af5a40500b98e60410a500c2b9a46040500d3af686040500b97e7b6049500b97e7b702d500d3b9af6c60500d3b9a46e605009b6040140a500d3b97e2d1f500d3b98e211a500d38e7e2d14500b98e7e2d0a500d3b9af6960500d3cc60401850000a4604014400d3a9604e14500af6040140a500d3b9402d26500d3cc8e6e60500d3c8b9492d500d34e492d14500b94e492d0a500b9846e605c500d3b9926040500b98e79600a500b98e7b6021500b98e604002500d38e7e2114500d384686040500b98e7e210a50000d3b9a97e400cf8e7e7b60500b9604a400a500d36e686018500d3b9a36960500d3b9a47e2d5008e68604e0a500b9b4a46040500d3c7816040500b9a46e6040500dbb9a4604e500b98f6e600a500e6b9a9604e500d3b9af7e27500d3b9846960500846040140a500b9a4604014500dab98e402d500d5b98e402d500e1b98e402d500d3c8b97760500b9a4604036500d3b9a94033500b98e604007500d377604e14500b977604e0a500c2b98e7b60500b9a4605840500dbcc8e604e500d3b974604e500d3cc604940500b98e7b2d1a500d3b9a9402d500d38e666014500b98e66600a50000b9756040400d3b9a16040500d3c7604018500d38e60400e500b98f7e2d0a500d3b9896e60500e684604014500e684604036500b9604e4017500d3bd8e6040500d3b9aa6040500e6d3c86049500d385604014500d3b98e6e1a500b97e7b6025500e1cd8e6040500d3b98e7e2c500d38e604e0c5008e7e7b2d14500d3604b4014500d3b9604016500d0b98e7b60500b984605f40500d38e68402d500d38e603c14500d3bb8e402d500d3b9726021500b97b604018500d384604014500d3cc9b6040500d3844e2d14500d3b98d402d500d3b98e6c2d500b9a9a46040500b98e7b6e60500d36e601814500d38e604023500b96e60180a500d3ccaf6040500d3cf8e6040500d38e7e6e14500b98e7e6e0a500d396604014500d3b9946040500d360402514500d3b98e692d500d3b977402d500b96040250a500d34e2d2514500b94e2d250a500d3b98e601d500d3b9ac6c60500e1c88e604e5008e402d140a500d36049140d500ceb98e6040500d3b92d1a18500b97b726040500d3b98e7e29500d364604014500b96460400a500e38e686040500d38e604011500b9a9605c40500d3c2b97260500d3b9604e1e500e6b9846040500e6b9844e2d5
  | 5, 2 => 0xb98e7e2d1c500e2cc8e6040500b98e604005500d3a4604014500d3b9ab6040500cdb9a46040500d3b97e2d20500d5b98e2d1a500d3b984402d500b97775604e500cc8e60400a500b9b2a4604e500d37e7260145
  | 6, 0 => 0xd3bab98e6040600d3b98e602d1a600d3b9b59b604060000d3b97e2d18500d3b9a9846040600d3b98e6e402d600dbd3b98e4e2d600d38e604e1413600d3b9b5af604060000d3cc8e604e500d3b9604e3318600d3b972604e40600d3b982604e40600d3b98e402d14600d38e60494014600b98e6049400a600d3b98e7c604e600d3b9605c4018600d3b98e40362d600e6d3b98d6040600dfd3b9604018600d3b98e58402d600d38e60454014600d38e7e602d14600d3b98e6e605c60000d3b97e722d500b98e7e602d0a60000d3b98e402d500e4d3b98e7e60600dfd3b98e6e60600b98e604f400a600d8d3b98e6040600d3b98e60400b600e5d3b98e6040600d3d1b98e6040600d3b98e7e6040600e2d38e604014600d3b98e7e4e2d600e2b98e60400a600d3b99e846040600d3c8b9af604060000b9a4604e40500d3b98e604015600d3cbb98e604e600d3cdb984604e600d3b9af604e3b600d3af604e4014600b9af604e400a600d3b98e4e4c2d600d3b9af604840600d3b98e79604e600d3ccb98e604e600d38e6040140a600d3cd8e604014600cdb98e60400a600d3cd8e605840600d38e604d4014600b98e604d400a600dbb98e605c4e60000d3b9af6e60500e6e2b98e6040600d3beb98e604e600d3c4b98e6040600d3b98e605e40600e2d3b98e5c40600d3b9605c4940600b98e6160400a600d3c8b9846040600d384604e4014600d3b99960403b600b984604e400a600d3b98e7e7b60600d3b98e604f4060000d3c78e604e500d3b984604840600d3c88e604e14600c8b98e604e0a600e6d38e604014600e6b98e60400a600e2d3b98e6040600d3c2b9604e18600e6d38e604036600e2d3b98e4e2d600d3b9604e492d600d3c88e60584e600d3b98e40342d600d38e604e481460000d3b98e2d21500d3b98e7e782d600b98e604e480a600d38e60403b14600d3b99d8e6040600e6b98e604d40600b98e60403b0a600d3b98e7e6021600d38e84604014600b98e8460400a600d3b98e605f4060000d3b9af7e2d50000d3b9846e6050000b98e7b604e500d3b98e60400a600d3cdb98e6040600d3b98e4e2d0a600d3b98e6a6040600d3cdb98e4e2d600d3b995604036600d3b99b605c40600e6b984604e40600d3b98e60403f600d3b98e4e4d2d600d3b98e736040600d3b9b58e402d600d3b9af605c40600b98e7e7b6040600d3c7b98e604e600d3c9b98e6040600dfd3b9af6040600d3b98e604e3e60000d3b98e601a500d3b98e616040600d3c3b98e604e600d3c2b98e7e60600d3b984604e40600e6b98e846040600d3b99784604e600e6d3b98e6040600d3b96e604e18600e6d3b98e4e2d60000d3b9847e2d500d3b98e7e2d1a600d3c8b98e402d600d3b9604e4025600d3c1b98e604e600d3b98e60403b600dbd3b9604018600d3b98e4e3b2d600d38e4e402d1460000d38e7e6014500d3b9604e3618600b98e4e402d0a60000b98e7e600a500d3b98e48402d600d3b984604e33600d3b98e60402a600d3b98e4e2d2a600d3b964604e4060000d3b97e2d2550000d3c8b96049500dfd3b984604060000d3604e4914500b98e60400a0660000b9604e490a500d3b98e604030600b98e7e7b602d600d38e605c4e1460000d3b9402d18500d38e60403314600dfd38e604e14600b98e6040330a600d3b98e7e2d27600d3d0b98e7e60600d3b984604e2d60000d3b98e6e2d500d3b97e604018600e7d3b98e6040600d3c6b98e604e600e6d3cd8e604e600d3b98e7e6e60600d3b9604c4018600dab98e604036600d3cdb9af7e60600e6d3b58e6040600d38e60402d14600d3c2b9af604e600b98e60402d0a600e1b98e605840600d3b98e7e6014600e4d3b98e6040600d3b98e7e603660000dab98e604050000e1b98e6040500d3b98e7a604e600d3b98e56402d600d3b97e726040600d3b98e4e402d600d3b9604e49146d3b98e604e400b700d38e7f604014600b98e7f60400a600d3b960584e49600d4d38e604014600e2d3b98b6040600d3b98e604006600e6d3c88e6040600d3b98e6d604e60000d3b9a96040500d3b97e602d18600d3b98e7e722d600d3b98e60403360000d3b949402d500d38e604e1410600d3b98e5c402d600d3c2b984604e600e2d3b9604018600dfd3b98e402d600e2d3b98e6e60600d3b97e72602d600d3b9ac605c40600d3b9af6e604e600d3b98e60402d60000d38e686040500d3c2b98e603b600d3c28e604014600d38e63604014600c2b98e60400a600d3b98e7b604060000d384604e14500d3b96040180a60000d3b98d6040500d3cdb9604018600dbd3b9af604060000d3b98e6c60500d38e6040140d600d3b9af604e36600d3b98e604e3a600d3b98e6e600a600d3b98e696058600d3b9604d4018600d3cdb98e6e6060000d3b98e696050000d3b977604050000d3b99b402d500008e6040140a500d4d3b98e6040600d3b98e60402e600d3b98e4e2d2160000d3b9af402d500e2d3b98e7e2d600d3b9af7e604060000e6b984604e500d3b9846e604e600e6d3b9604018600b98e60400a09600d3b98e686040600d3b9af604c40600e2d3b9604940600d3b98e604031600e6d3b98e6e60600d3b960403b18600dbd3b9846040600d3b984604e14600dcd3b98e604060000b98e7e7b60500d3b984604e36600d3cab98e60406
  | 6, 1 => 0xd3bfb98e6040600d3b984604e48600e6d38e604e1460000d3b9896040500e6d38e604e3660000d3c78e6040500d3b98e7e7b2d600d3b98e6e686060000d3b98e6021500d3b98e7e7860600d3c8b98e603b600d3c88e604014600c8b98e60400a600d38e604e3b14600e6b98e604e4d600d3c2b96040186008e604e40140a600e2d3b98e402d600e6b9b58e6040600d3b96049402d600d3c88e605840600d38e60484014600b98e6048400a600d3b9af4e402d600d3b98e7f7e2d600d3b99e8e6040600d3b98e6a604e600d3b98e7e2d21600d3b98e6c605c600d3b98e604e3f600d3c2b98e6036600d3b98e605a4060000b98e7b6040500d3b98e77604060000d36040181450000b96040180a500d3b98e604000600d3b98e402d0a600d3b9b58e6040600d3cdb98e402d600d3b9b58e4e2d60000d38e6e601450000b98e6e600a500b98e7e7b604e600d3b9af604033600d3b98e4d402d600d3c7b98e6040600d3b98e60403e600d3b99b60402d60000d3b98e2d1a500d3c3b98e6040600d3c5b98e6040600d3b9844e402d60000d3b9847e60500d3b997846040600d38e60564014600d3b9af60402d600d3b98e7e601a600b98e6056400a600d3c8b98e6040600d3c8b98e4e2d600d3b96e604018600d38e604e4014600dbd3b9604e18600e6d3b98e402d600b98e604e400a60000d3b98b604050000d3b9886040500d3c1b98e604060000d3b9604019500d3b94e402d25600e2b98e605c40600d3b96040181460000d3b97e6025500d3b98e604032600d3b98e403b2d600d3b96040361860000d38e7e2d1450000b98e7e2d0a500d3b9b88e6040600d3b960584018600d3b984604033600d3b98e84402d600d3b98e6e6014600d3b98e6e6036600d3b98e402d2a600d3b98e6e6058600d38e604e3314600d3b98e7e602760000d360494014500b98e604e330a60000b96049400a50000d3b98e6e60500d38e605c4014600b98e605c400a600b98e60400a04600d3b98e402d25600dfd38e604014600dfb98e60400a600d3b9a4604e40600d3d0b98e7e2d600d3b98460402d600b98e605c4d40600d3c2b98e6034600d3c6b98e6040600e6d3cd8e604060000d3b972604050000d3b9826040500d38e604e2d14600b98e604e2d0a600dbd3b98e7e6060000d3b98e7c6050000dab98e604e500d3cc8e604e4060000e1b98e604e500d3b960402d25600ded3b98e6040600d3c2b9af6040600d3b97e72604e600b984605c4e40600d3b98e7e2d14600d3b98e7a604060000d39b60401450000b99b60400a50000d3b98e7e2d500d3b9604940146000000b9a4604040000d3af604014500e6d3c88e604e60000d3b9a9604e50000b9af60400a500d3b960584940600b98e84605c40600d3cc8e605c40600d3b98e6e6b60600b98f604e400a60000d3b94e492d500d3b98e6d6040600d3b98e7e604c600d3b98e605c4060000d3b98e7960500dfd3b98e6040600d3b98e40332d600dfd3b98e4e2d600d38e6040141060000d3b98e7e21500d3c2b9846040600d3b98e6e6034600d3cdb98e584060000d38e68604e500e0d3b98e6040600d3c28e604e14600c2b98e604e0a600d3b9af6e6040600dbd3b9af604e600d3b99b604014600d38e604e140d60000d38460401450000b98460400a500d3b99b605840600d3b98e786040600d3b9af604014600d3b9b5604018600d3b9af60403660000d3b977604e500d3b98e60403a600d3b989604e40600008e604e140a500d3b9af605840600d3b9b58e6e60600d3b98e7f402d600e2d3b98e7e60600d3b98e402d2160000d3b98e6660500d3b98e605d40600d3b98e604010600e2d3b9604e49600d3c8b960401860000e6b9846040500d3b9846e6040600b98e7b604e40600d3b9604e3b18600b98e60400a08600d3b993604033600d3604e401814600b9604e40180a600d3b98e7e600a600d3c8b98e6e60600dfd3b9896040600d3cdb98e7e60600d3b9a3605840600d3b960484018600d38e6e604e14600b98e6e604e0a600d3b984604014600d3b984604036600d3bcb98e6040600bab98e60400a600d3b98e7e604d60000b98e7e7b2d500d3b98e676040600d3b98e605540600d3b98e604e0d600d3b984605840600d3b9b58e7e2d600dbd3b98e603b600dbd38e604014600d3b9604e490a600dbb98e60400a600b98e604e140a600d3b98e6e6560600d3c2b98e402d600d3cdb9604e49600b98e604e360a60000d3b984604050000d3b9844e2d500d3b98e60401a600d3c8b9826040600d38e604e140f600d3b98e4e2d1a600b98e60584e0a60000d3b96e6018500d3b9b5604940600d3b9847e604e60000d3b98e7e6e500e8d3b98e604060000d3b996604050000d3b960402550000d3b94e2d25500e6d3b98e7e60600d3b984604e4c60000d38e402d14500d6d3b98e604060000b98e402d0a500d3b98b604e40600d3b9604e4019600d3b98e7e603b600d38e7e60401460000d3b9646040500b98e7e60400a600dad3b98e6040600d3b98e7d6040600d3b98e605b40600d3b98e604027600e1d3b98e6040600e6d3b9604e49600e6dbb98e6040600d3b98e4e2d27600d3d0b98e604e600d3b9a08e6040600d38e604c4014600d3b98e7e602a600b98e604c400a600d3b98e6e6056600d3c0b98e6040600d3b98e6057406
  | 6, 2 => 0xd3b98e7e2d0a600d3b9b58e7e60600d3cdb98e7e2d600d3b98e6e603b600d3b98460584e600d38e6e604014600dbd38e604e14600b98e6e60400a600d3b98e636040600d3c2b98e4e2d600b98e60400a03600d3bcb98e402d600d3b98e846e60600d3b98e604e1a600d3c8b982604e600d3b98e55402d600d3b98e60400d600d3b96049400a600b98e6040140a600d3cdb9604940600d38e60403614600d3b9b5604e49600b98e6040360a60000d3b984402d500d38e6040140f600d3b98e402d1a600d38e60584014600b98e6058400a600d38e6058403660000d38e60401450000b98e60400a500d3d1b984604060000d38e4e2d14500d3b9847e6040600d38e6040141260000b98e4e2d0a500d3c8b98e7e6060000d3b9402d25500e2d3b99b6040600d3b984604c40600d38e7e604e14600e6d3b98e7e2d600b98e7e604e0a600d6d3b98e402d600d3b98e7d604e600e2d3b9af6040600d3b98e604009600b98e604e4c0a600e6d3b9604940600d3b98e402d27600d3d0b98e6040600d3b98e847e2d600d3b98e7e2d2a600d3b99b60400a600d3b94e402d18600d3cdb99b6040600d38e6053401460000d3b9a46040500d3b98e6e4e2d600d3b9af60400a600d3b98e604003600d3cdb9af6040600d9d3b98e6040600d3b98e7e2d25600d3b98e604014600dbd3b98e402d600d3b98e4e2d14600d3b9af604d40600d3b98e604036600d3b9847e602d600d38e60401413600d3b98e4e362d60000d3cc8e6040500d3b98e605840600d3b960403318600d3b9b68e6040600d3b98e60400160000d3b97e726050000b984605c40500d3b98e7c6040600d3b9b78e6040600dab98e604e40600e2d3b9846040600e1b98e604e40600d3b98e6e6033600d3b98e604e0b600e6d3b99b6040600e2d38e604e14600e4d3b98e7e2d600d38e60403414600b98e6040340a600e6d3b9af6040600d3b960402d18600d3b98e7e402d600ddd3b98e6040600d3b98e6e602d60000b98f60400a500d3cbb98e6040600d3cdb9846040600d3b9af60403b60000d38e6e6860500d3b9a9604e40600d3b98e4c402d600d3b98e604035600d38e604e140a600d3cd8e604e14600cdb98e604e0a600d3b98e60534060000d3b97e6049500d3b98e47402d600d3c8b98e604d600d3b98e796040600d3ccb98e6040600d38e604e4d14600b98e6043400a600d3b58e604014600dfd3b98e7e60600d3b98e7f6e60600b9b58e60400a600d3b98e604013600d3b9a98e6040600d3b9605c4e49600dbb98e605c40600d3b98e6b6040600d3c8b984604e600d3b98e49402d600e6d3b9846040600d3beb98e6040600d3b98d604e406
  | 7, 0 => 0xd3c2b98e604060000d3b984604e5e6d3b98e604e4070000d38e60401450000b98e60400a5d3b98e604e403b7d3b98e84604e40700d3b98e6e6040600dbd3b98e604e600d3b98e604014600d3b98e604036600d3b98e60584060000d3b98e604050000d3b98e4e2d500d3b98e7e604e600d3b98e604e4c6d3b98e604e40337d3b98e604e402d700e2d3b98e604e600d3b98e6040346d3b98e7f604e40700d3b98e604e0a600d3cdb98e604e600d3b98e604e4d600d3b9b58e6040600e6d3b98e604e600d3c8b98e6040600d3b98e604e3b600d38e604e4014600b98e604e400a600d3b98e60484060000d3b960401850000d3b98e6e605d3b98e604e40147d3b98e604e4036700d3b98e6056406d3b98e60584e40700d3b98e604e4060000d3b98e7e2d500d3b98e604e3360000d3b9604940500d3b98e605c40600dfd3b98e6040600d3b98e604e2d60000d3b99b60405d3b98e604e403470000d3b9af60405d3b9b58e604e40700d3c2b98e604e60000d3b984604050000d38e604e1450000b98e604e0a5d3c8b98e604e40700d3b9604e4018600d3b98e6e604e600dbd3b98e6040600d3b98e604e14600d3b98e604e36600d3b98e60584e6d3b98e60564e4070000d3b98e402d500d3b98e7e6040600d3b98e604c406d3b98e605c4e407dfd3b98e604e40700d3b98e604940600d3b98e7e602d600e2d3b98e6040600d3b9af604e40600d3b98e60400a600d3cdb98e6040600d3b9b58e604e600d3b98e604d40600d3b984604e40600d3c8b98e604e600e6d3b98e6040600d3b98e604e48600d3b98e60403b600d3b98e846040600d3b98e4e402d60000d3b98e7e605d3b98e7e604e4070000d3b9604e49500d3b98e605c4e600d3b98e604033600dfd3b98e604e600d3b98e60402d600d3b98e7f60406e2d3b98e604e407d3b98e604e400a7d3cdb98e604e407
  | 8, 0 => 0xd3b98e60405d3b98e604e40600d3b98e604e5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000cc000003232323232323232c8c8c8c8c0c0c0c3232323222222222c8c8c8c800000003232303032323030c8c88888c8c8888b232000032320000c8c0c8c0c8c0c8c3230323022002200c8c0c8c000000003230220032302200c888c888c888c88b200320032003200c800c80088008803200320000000000c8008800c8008803131313131313131c4c4c4c4c0c0c0c3131313111111111c4c4c4c400000003131303031313030c4c44444c4c44447131000031310000c4c0c4c0c4c0c4c3111311131113111c400c400c400c403033303330333033c0c0ccccc0c0cccf030333300003333c0c0c0c0cccccccf030303030303030c0c0c0c0c0c00003030303020202020c0c0c0c040404043030303000000000c0c08080c0c08083030101030301010c0c00000cccccccf030000030300000c0c00000000000030003000300030008c8c8c8c8c8c8c8e3002300230023008888cccc8888ccce2223333000033338888cccc0000000222232322222323288888888ccccccce22222222222222288888888000000022220000222200008800cc008800cc0220022003300330088008800880088020202020202020204c4c4c4c4c4c4c4d3001300130013004444cccc4444cccd11131311111313144444444cccccccd11111113333111144444444c4c4c4c5111111111111111444444444444000111111111010101044444444040404051111111000011114444444400000001111101011111010444404044444040511100003333333344440000cccc00011110000111100004444000000000001100110011001100404040404040404101010100000000040400000404000003033333030333330c0ccccc000000003030303333333330c0c0c0c0c0c0c0c3030303030300000c0c0c0c080808083030303000000000c0c08080c0c08083030000333300000c0c00000c0c00003010301030103010c000c000c000c003000300000000000808cccc0808cccc202030302020303080808080808080820002000200020004cc04cc04cc04cc1030103010301030404444404044444101010133333333040404044444444410101010101010100cc00cccccccccc033003300330033000c000ccccccccc0030003030303030000cccccccccccc0003333000033330000cccc000000000003300000033000000c4c40000c4c40003030000030300000888800008888000111100003333000044440000444400003030000333300000c0c00000c0c00000003333333300000000cccc000000000003300330000000000c8c8c8c8000000030303030000000008888cccc0000000222222220000000044444444000000003033333000000000c0c0c0c000000000003333
  | 1 => 0x3333333333333030cccccccccccc888b333333333330000cccccccccc000003333333332323232ccccccccc4c40003333333330303030ccccccccc0c00003333333330003000cccccccc8888888b333333322220000cccccccc88008803333333320202020cccccccc44444447333333311110000cccccccc44004403333333310101010cccccccc40400003333333303030303cccccccc04040407333333300003333cccccccc00000003333333033330000cccccc00cccc0003333323233333232ccccc8c8cccc0003333323200000000ccccc0c0ccccc0c3333303033330000ccccc0c0c0c0c0c3333303000000000ccccc000ccccc003333222233332222cccc8888cccc0003333222222222222cccc888800000003333220033332200cccc8080cccc8083333111133331111cccc4444cccc0003333111100000000cccc4400cccc4403333101033331010cccc4040cccc0003333030333330303cccc0808cccc080b333000033333333cccc0000cccc0003333000030300000cccc000088880003333000011110000cccc000000000003332333222222222ccc4ccc4c0c0c0c3331333111111111ccc4ccc044440003331330033313300ccc0ccc0ccc0ccc3330333033303030ccc0ccc0ccc00003330333033003300ccc0ccc0c8c0c8c3330333031303130ccc0ccc0c0c0c0c3330333030300000ccc0ccc088808883330333011101110ccc0ccc044400003330333000000000ccc0cc00ccc0cc03330330030300000ccc0c8c0ccc0c8c3330303033303030ccc08880ccc08883322332222222222cc888888cc88888b320332020202020cc44cc44cc44cc47311331133110000cc44cc44cc00cc03311331130103010cc44cc4444444447311331100000000cc44cc00cc44cc03311330011110000cc40cc40cc40cc43310331010101010cc0ccc0c0c0c0c0f301330133013301cc00cc00cccccccf300330033003300cc00cc00cc000003300330032003200cc00cc00c000c003300330030000000cc00cc0088008803300330011001100cc00cc0044000003300330003000300cc00cc000000cc03300330000000000cc00c800cc00c803300220033002200cc008800cc000003300030033000300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1001904a009042580430140000c48a80ae3e3fb55fafbe67dbd743fdcf3bf1ef0c2e2e145f2db427c14503d8cb1b5167a61a3bb557a69e631ad643358c3af0ce040220105004102200040110080a0042882c3e845fafb645d95702c8c311f1e7a61a3bb557a69e631ad643358c3af0ce8000308050861240181600000000a0c2282c1f240fa9a645c1d142c9c711d1ad200013200780864000904001841090880000000000000000000000000000000020001320078086400090400184109088a61a3fb557af9e671ad7433dce3bf0ee200017200789864400914009c61190a820001320078086400090400184109088000000000000000000000000000000002000132007808640009040018410908859edce4eaf79e59de569becaf3d55f35092d4e4e8f69e515c14932cae3915b3559e5c44aa859619ce529bcca73c50f310101404a804041100008300220800a1059edce4eaf79e59de569becaf3d55f3559e5c44aa859619ce529bcca73c50f3151c1c04aa05041982428bc0230c40e10182d8e4e0f39e41dc56116c8c3d55b2559e5c64aaf59e59ce529bccaf3d51f311001864a0719c41c04211408c2d51a20cffe6e95ff6fbda7fb4fabfefb3b75772e3e0f350f29ac27c3c143fdcf3b512d2e3e0f350f29ac27c3c143fdcf3b512dfafc9fa52fbbaecdfff3ceedd775f5ad082c0e040f29a405c14102c8c31151250000000000000000000000000000000000080a040720840100400200801050040824040008092004c10100c8430101210000000000000000000000000000000000080a040720840100400200801050040824040008092004c10100c843010121fafc9fa52fbbaecdfff3ceedd775f5ad0000000000000000000000000000000000000000000000000000000000000000000006000709840400010008c2111020f7dbfbfff7f6dffb3efeff37bcfefede3001936a0790c65804b0540184d49a88ae3e3fb55fafbe67dbd743fdcf3bf1ef2e3e2f355f2dbc27c3c543fdcf3b516f040220105004102200040110080a0042ae3e3fb55fafbe67dbd743fdcf3bf1effefebfb57fbfbeeffff7cffddf7ff5efa61a3bb557a69e631ad643358c3af0ce040220105004102200040110080a00428000308050861240181600000000a0c2200017200789864400914009c61190a8300097200799864c04b14409c65590a82000132007808640009040018410908800080a04072084010040020080105004fff7f5fbf8df7bfeffbffdff7fefaffb3001956a0099425c04b1540946c58aa87fffcf7faf79edbfe7e9ffffffff5f3d59edce4eaf79e59de569becaf3d55f35fbfddfefaffbefddfffbfeeff7f5ffbdd9e5d4caa8db63dcfd3bbcca73c5afb159edce4eaf79e59de569becaf3d55f3559e5c44aa859619ce529bcca73c50f3151c1c04aa05041982428bc0230c40e100925444a88496114c10930ca63810b3151c1c04aa05041982428bc0230c40e100925444a88496114c10930ca63810b310101404a804041100008300220800a1059e5c44aa859619ce529bcca73c50f3151c1c04aa05041982428bc0230c40e10fbfddfefaffbefddfffbfeeff7f5ffbdd1c1d0caa0d243d83c3abc0230c4ae9051c1c04aa05041982428bc0230c40e100101404a804041100008300220800a101001844a0019401c0421140842c50a200824040008092004c10100c8430101210000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0503605ad0445132000c3112288a0a52fffffffffffffffffffffffffffffffff7d3f1fbf0d65bfa3ebefd373ceeaedad5c3f0daf0d653fa3c3ebd1238ceaed2a71371fbd0c65b721a9e71372caaaada0503605ad0445132000c3112288a0a52f7d3f1fbf0d65bfa3ebefd373ceeaedad1c1f0caf0d653d83c3ebc0230c4aed2d1c1f0caf0d653d83c3ebc0230c4aed271c1d16aa0d043d824b8fc0334c48e983001916a0090425804b0540104c48a880001004a000040100000100000800a00ae3e3fb55fafbe67dbd743fdcf3bf1efa61231b150861a621a9641350c2aa0caa61231b150861a621a9641350c2aa0ca20001120008002400090400104008088dfffe8dff87679bbff6ebff639ee6f57d7d3e0dbf05659ba3e2ebd3638ee2e5259e5c44aa859619ce529bcca73c50f31fbfddfefaffbefddfffbfeeff7f5ffbd59e5c44aa859619ce529bcca73c50f3151c1c04aa05041982428bc0230c40e10fffeffb5ffffbfefffffefffff7ff5ffcffe6895f86639a3fb4eabf6392a6557fffeffb5ffffbfefffffefffff7ff5fff7d2f1b1f0d61bea3ebeed373c6ea4dafefe9fb52fbbaeeffff3cffddf7ff5ad2e3e0f350f29ac27c3c143fdcf3b512d040200100000002200000110080a0000200007200709840400814009c6111028082c0e040f29a405c14102c8c3115125082c0e040f29a405c14102c8c3115125261a0b3507208c2302c043358c3a500c2a3c0f250f29ac05c3c142edc731512d0824040008092004c10100c8430101212e3e0f350f29ac27c3c143fdcf3b512d2612013100000822028041350c2a0008fafc9fa52fbbaecdfff3ceedd775f5add0c09080209202c83c328c001044a480300097200799864c04b14409c65590a8aa3c1fa50fabae45dbd342edc731f1ad082c0e040f29a405c14102c8c3115125aa3c1fa50fabae45dbd342edc731f1ada2181ba507a28e411ad242258430f08c58e484002819208ce5218cc853450521fafc9fa52fbbaecdfff3ceedd775f5adf2d091a120920ac83eb2cc251464a4882a3c0f250f29ac05c3c142edc731512d
  | 1 => 0xddeffedefffff7fffd7fbfdafbdffff7f7dbfbfff7f6dffb3efeff37bcfefeded5c3f0daf0d653fa3c3ebd1238ceaed21503f05ad0d4537a043c351228ce8ad2af3f7fffdfefff77dbdf73ffefbbfbff55c3e05af05451ba242cbd1238ce0e520d2f6e5edf6df537c14d33daeb9b5b770503605ad0445132000c3112288a0a520503665ad74dd536000d311aea9b1a72a71b7bffd7e6df731ade7337acbafade850370dad0c65372181e3112288aaad22503737ad7c4d772009c7113ac9a9ada050b6a5ed764d533004c3312a89a5a565de7e45af85d71bee52dbdda7bcf0f7355c3e05af05451ba242cbd1238ce0e521503e45ad05d513e042d351a6acf0a720d27645ad84d7136c10d31da6b8b0b730503605ad0445132000c3112288a0a52f7d3f1fbf0d65bfa3ebefd373ceeaeda55c3e05af05451ba242cbd1238ce0e522f3f6f7fdf6dfd37c3cd73ffefbb5b7f0503605ad0445132000c3112288a0a52d1c1f0caf0d653d83c3ebc0230c4aed2d1c1f0caf0d653d83c3ebc0230c4aed2ffffffffffffffffffffffffffffffffd5c3f0daf0d653fa3c3ebd1238ceaed20503605ad0445132000c3112288a0a52d9edfecefffff7ddfd7fbecaf3d5fff7d1c1f0caf0d653d83c3ebc0230c4aed2092d6e4edf6df515c14d32cae3915b770101604ad0445110000c300220800a52d1c1f6caf7dfd7dc3c3fbc0af2d5bef2f7dbfbfff7f6dffb3efeff37bcfefeded5c3f0daf0d653fa3c3ebd1238ceaed2a71b7bffd7e6df731ade7337acbafade0503605ad0445132000c3112288a0a52f1c1f3eaf7d6d7d83cbefc03b4d4bedad1c9facef7f6d7d93c7ebe02b0d4fed6d9e5f4caf8df73dcfd3fbcca73c5aff3d1c1f0caf0d653d83c3ebc0230c4aed20101604ad0445110000c300220800a52d1c1f4caf0df53dc3c3fbc0a72c5aef2d9e5f4caf8df73dcfd3fbcca73c5aff3d1c1f0caf0d653d83c3ebc0230c4aed2f7d3f1fbf0d65bfa3ebefd373ceeaedaf7d3f1fbf0d65bfa3ebefd373ceeaedafbfdffefffffffddfffffeeff7f5ffffd1c1f0caf0d653d83c3ebc0230c4aed20101604ad0445110000c300220800a52810170cad0c65350181e30022080aad251c1e04af0545198242cbc0230c40e520101604ad0445110000c300220800a52a61b3bff57a6de731ad653358cbaface092d4e4e8f69e515c14932cae3915b3559e5c44aa859619ce529bcca73c50f3151c1c04aa05041982428bc0230c40e1071c1d76aa7d9c7dc24b9fc0bf6d59eb8382d9f6e0fb9e65dc5f156c9c7d5dbad182d9e4e0fb9e65dc57116c8c3d5dba51001904a009042580430140000c48a803001976a0799c65c04b15409c6d59aa8282d1f6e0fa9e655c1d152c9c791dbad182d8e4e0f39e41dc56116c8c3d55b25082d0e4e0f29e415c14112c8c3915b250001004a000040100000100000800a0020091b6e07a0c65100d052018490da8c1825844a0819601cc52114c843c50b211001804a001040180420140000c40a000001004a000040100000100000800a003001976a0799c65c04b15409c6d59aa80001004a000040100000100000800a00382d9f6e0fb9e65dc5f156c9c7d5dbad182d9e4e0fb9e65dc57116c8c3d5dba530099b6e07b0c65904f0560184d4da8ca61b3bff57a6de731ad653358cbafaceb61bbbff57b6de7b1ef657358cfeface00090a4e0720c4110040120080905a0479e5d76aafd9e7dce5b9fccbf7d59fb951c1d04aa0d043d82438bc0230c48e903101d76a87d9c75c04b9740be6d59ab80925464a8f49e514c10930cae3911b3159e5c44aa859619ce529bcca73c50f310101404a804041100008300220800a1071c1d76aa7d9c7dc24b9fc0bf6d59eb851c1c04aa05041982428bc0230c40e103825976a0f99e65cc5b154c9c7d59ba90825044a08096014c10110c843810b21f7d3f1fbf0d65bfa3ebefd373ceeaeda71c1d76aa7d9c7dc24b9fc0bf6d59eb8fafd9fef2fbbeeddfff3deedd7f5ffad3001976a0799c65c04b15409c6d59aa81001904a009042580430140000c48a802001176a0789c65400915009c6919aa80001064a0709c41400011008c2911a200001004a000040100000100000800a002001136a0780c6500090500184909a881001844a0019401c0421140842c50a201001804a001040180420140000c40a003001916a0090425804b0540104c48a882001076a0709c41400815009c6911a280001004a000040100000100000800a003001976a0799c65c04b15409c6d59aa83001936a0790c65804b0540184d49a881001904a009042580430140000c48a803001916a0090425804b0540104c48a88
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf7ac0008020002012cbe7548c0148ae0fffc001ed7f7d657ffffffffc01ffffffffc001ed7f7d657ffffffffc01ffffffffc0012d5a5d453dfffffbfc01bfbdebdf80012d525c0529dddb7bf800bdb5afffc001cc3f7d617ffffffdfc017fff7fffc000e57d65647feffffffc01efefff7ec000c02d65605febeff5ac014aef7fffc001ed7f7d657ffffffffc01ffffffffc0012d525c0539dfff7bfc01bdbdabdf80012d525c0529dddb7bf800bdb5afffc000e16d65647feffff7bc01cbefffffc000a578096537fff7fffc01ffaeeffbc000a160082532dff7569c01d9ae8ffbc0002140080530dff7529c0199ac8bdb80002140080520ddd352980099a48ffbc000a160002432cff7569c01c9ae8ff7ffffdebffffbff77fdadffff77db7ff7d203ce3ffff3ff77fdadfe8977db7bd7bfffdeb7febbeb55d92dfbfe75d33bd792030e12de93a955d929fa8835912ff7c001cc3f7d617f77fdadfc0177db7f76ffffdaaffffbdf73eda5afff52db7f76c000c02d65605f63eda5ac0142cb7ff7c127dcbffd7bff77fdadfc6d77db7ff3ffffdaa7febbfa57fd049fff51db1ff3c12690a0883bb257f5049c6d518a0ff7fed9ce3f7fe17f77fdadff9377db7ff7ffffffffffffff77fdaffffff7dbfbd7bfff3fd2de9fa955d92bfbfeb591aff7edfddcbf7d697f77fdadfd7777db7ff7c001cc3f7d617f77fdadfc0177db7ff7c001cc3f7d617f77fdadfc0177db7ff7c0010c1a5d413d77fda9fc0137996bd78001cc377c216b55d92df80075d33bd780010c125c012955d929f80035912ff7c000c43d65607f67fdadfc0167cb7f76c001c82f7d615f73eda5ac0152db7f76edfcd0ad65685f63eda5ad7742cb7f76c000c02d65605f63eda5ac0142cb7b568000000044000941c921a80000812ff3c000802008213257f5049c01518a0ffdfffe37d883deb5af77fb7fffaf2ceff9c12631c0801eb08f77521c6d892c8ffdffff3fda9bdfb5bf77fb7fffbf3cebddbfff3fd29a9fa19d537b7bfebd34abdd92032f529a97a19d537b7a88bd34affdc0012d5a194535bf77fb7c01bf3ceffdedfcf5fd216c77af77ff7d77ef6efffdc0002558014435af77fb7c01af2cebdd800025500004218d537b7800ad24af7cc0000008014015ab67f12c010a2c6ff9c12631c0881fb09f77521c6d992c8ff9c124b1e0002c328f77561c65c92e8ff9c00021400004308f77521c01892c8ff5c00004180140352775a97c012708600a3ffffbe7febfcad88a5683fed8f7900a0126b1e0883f82d88256806cd8a680833ffffff7febfea54980ed3fef5d390833fffdeb7febbea54980cd3fe75d314227fffdaaffffbde72ac8487ff52db54227fffdaaffffbde72ac8487ff52db54227fffdaaffffbde72ac8487ff52db50023fffdaa7febbca50880483fe50d310021203ca27feb3ca508804828850d310021203ca27feb3ca508804828850d310023fff1a82de9b8850880083fe109100023fff1a82de9b8850880083fe1091000212030a02de93885088008288109100020001c8277c214a508804800050d310023ffed2a5e6baca40880483fe40c314226dfcd0ad65685e62ac84857742cb54224000c02d65605e62ac84840142cb50020000c02564204a408804800040c3100200000000440008408800800000810002012690a0883b82508004806c508200020001c8277c214a508804800050d31002000108025c01085088008000109100020000c02564204a408804800040c310893fff3fd29a9fa09c125a53febd34808912032f529a97a09c125a5288bd3484287ffef3eda3fed6aa26d607ffca6ed0083ffe33c0829e8088025203fe88248008120223408296808802520288882480081202234082968088025202888824800812022340829680880252028888248008000021400004008802520000882484284000c02d216056aa26d404014a6e5008000000000000008802500000082400083ffe33c0829e8088025203fe88248008012631c0801e80880252006c88248008000221408016808802520008882480893fff3fd29a9fa09c125a53febd3480083ffe33c0829e8088025203fe8824800800002140000400880252000088248008000021400004008802520000882480043fff5e9ff7dacd2008a963fe265170003ffe1280829a8000000003fe000000003fff1a829a9b8010000003fe101004207ffed2ada3fad622248407ff424a50003ffed2a5a2bac200000403fe404210003ffe1280829a8000000003fe000004247ffddebf77e85f222cad67f7665b70043ed94e1f77c04d2008a96392265174207ffcd2ad23e85622248407f7424a50003ffc128002880000000003f6000004a17fffffffbbfff636348e57fff75ad0813fff3fd29a9fa014100a53feb510808112032f529a97a014100a5288b5108081012631c0881fa0141002106c910080813fff1e929a9ba014100853fe3510008100010c121801201410085000351000810000255000042004100a5000a50080003fff1a829a9b8010000003fe101000003fff1a829a9b8010000003fe101000003ffe33c0829e8000000203fe800080003ffe33c0829e8000000203fe800084206dfcd0ad2168562224840577424a54204000c02d2160562224840401424a5420412490a00028120224040465400a04204000c02d2160562224840401424a54204000c02d2160562224840401424a54206dfc1088014814222480057702084420400000080140142224800401020840002dfcd0a52028420000040176404210002dfc10800008000000000176000000002dfc10800008000000000176000000002dfc1080000800000000017600000
  | 1 => 0xfffd203ef7ffff7fffffffffe89ffffffffd203ef7ffff7fffffffffe89ffffffffd203ef7ffff7fffffffffe89ffffffffd203af72deb7bbdfff7ffe89fdbfafffd203ef7ffff7fffffffffe89ffffffffd203ef7ffff7fffffffffe89ffffffffd203ef7ffff7fffffffffe89ffffffffd203ef7ffff7fffffffffe89ffffffffd203af72deb7bbdfff7ffe89fdbfafffd2032f5adfd7bdfffffbfe89bfbdefffd2032f5adfd7bdfffffbfe89bfbdefffd2032f52de97b9dfff7bfe89bdbdafffd2032f5adfd7bdfffffbfe89bfbdebdfbffffff7febfebdddb7ffbfefdf7bbdf9203ef77feb7ebdddb7ffa88fdf7bbdf9327bff2debfabdddb7ffaecfdb7abdf9203ef77feb7ebdddb7ffa88fdf7bbdf9203ef77feb7ebdddb7ffa88fdf7bbdfbfff3fd2de9fa9dddb7bfbfebdb5abdfbfff3fd2de9fa9dddb7bfbfebdb5abdfbfff3fd2de9fa9dddb7bfbfebdb5abdf92032f52de97a9dddb7bfa88bdb5afffc003ed7ffd77fffffffffc09ffffffffc002e16ded77fffffff7bc09dbefffffc001ed7f7d657ffffffffc01ffffffffc001ed7f7d657ffffffffc01fffffbdf80012d525c0529dddb7bf800bdb5afffc001cc3f7d617ffffffdfc017fff7fffc001cc3f7d617ffffffdfc017fff7fffc001cc3f7d617ffffffdfc017fff7bdf80010c125c0129dddb79f8003db52fffc000c02d6d617ffffff5bc015bef7fffc000e57d65647feffffffc01efefffffc000e57d65647feffffffc01efefffffc000255845443deffffbfc01afadebdf80002550440429cddb7bf800ada5afffc000e16d65647feffff7bc01cbefffffc000c43d65607feffffdfc016fef7f7effffdaaffffbdffbeff5afff5aff7f7ed203ca2ffff3dffbeff5ae895aff7b5e92030a02de9389d9cb71aa8818b52f7ec126d0aded7bdffbeff5ac6d5aef7f7ec001c82f7d615ffbeff5ac015aff7f7ec001c82f7d615ffbeff5ac015aff7f7efffef3ede7fedfebeff7afffcaefff7ec000e16d65645febeff7ac01caefff7eedfcd0ad65685febeff5ad774aef7f7ec000c02d65605febeff5ac014aef7f7ec000c02d65605febeff5ac014aef7f7ec000000845401debeff1ac010aad6b5e8000c02564204bc9cb75a80048e73b5e80000000440009c9cb71a80008a52fffc0032d5add57bdfffffbfc09bfbdefffd203ef7ffff7fffffffffe89fffffbdfbffffff7febfebdddb7ffbfefdf7bbdf8003ed77fc37ebdddb7ff808fdf7bfffc126f1eded7ffffffff7bc6ddbefffffc127fdfffd7ffffffffffc6dffffffffc003ed7ffd77fffffffffc09ffffffffc003ed7ffd77fffffffffc09ffffffffc127bdf2dc3fbbdfff7ffc6dfdbfafffc003ed7ffd77fffffffffc09ffffffffc127fdfffd7ffffffffffc6dffffffffc003ed7ffd77fffffffffc09ffffffffc003ed7ffd77fffffffffc09ffffffffc0032d5add57bdfffffbfc09bfbdebdf8127fdf7fc3febdddb7ff86cfdf7bbdf8003ed77fc37ebdddb7ff808fdf7bbdf80032d52dc17a9dddb7bf808bdb5afffc126f1eded7ffffffff7bc6ddbefffffc002e16ded77fffffff7bc09dbefffffc001ed7f7d657ffffffffc01ffffffffc001cc3f7d617ffffffdfc017fff7fffc000e57d65647feffffffc01efefffffc00225588957b5fff7fbfc09bfacefffc000a578016437eff7fffc01efaeefffc00225588957b5fff7fbfc09bfaceffbfffffbe7febffadfff569fffd9ff9ffbd203eb67feb7fadfff569e89d9ff9ffbd327bbe2debfbadfff569eedd9bf8ffbd203eb67feb7fadfff569e89d9ff9bdbbffffbe7febfeadddb569bfed9f79bdb92032b42de97a8dddb529a8899b58ffbc126f1e5ec3ffadfff569c6dd9ef9bdb8002e165ec37eadddb569808d9e79ffbc127f9e7fc3ffadfff569c6dd9ff9bdb8003e967fc37eadddb569808d9f79bdbbffe33c08a9fa0ddd3529bfe99a48ffbfffeb3e08abfb2dff7569fffd9ae8ffbedfef1eda97ff6fff7d69d7fdbeedffbc126b1e0883fb2dff7569c6dd9ae8ffbc002a1608837b2dff7569c09d9ae8ffbc002a1608837b2dff7569c09d9ae8ffbc002a1608837b2dff7569c09d9ae8ffbc002a1608837b2dff7569c09d9ae8ffbc00221408817b0dff7529c0999ac8bdb8126b1e0883fa2ddd356986cd9a68bdb8002a1608837a2ddd3569808d9a68bdb812631c0881fa0ddd352986c99a48bdb812631c0881fa0ddd352986c99a48bdb800221408817a0ddd352980899a48ffbc000a160082532dff7569c01d9ae8ffbc000a160002432cff7569c01c9ae8ffbc000a160002432cff7569c01c9ae8f7ac126b1e0803e92cbe7568c6dc8ae8
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x122261020009113080c0048818408002440c200001202810280090008814002a92040a001540a205000aa0410280055008814002881840800144022040009a0290200049038814002480440a00058902050002c0290280015140814000a89840a0005049205000280310280012240814000909240a000480e205000240510280012020814000900a4080004802205000222610200011120810000800c40800038902050001c051020000e020814000700c40800038052040001c011028000e008810000681040a000280e20500014031020000a014810000500440a0002802204000124690180006240814000309240a00018122050000c0710280006028814000301040a00018052050000c0110280006008810000292040a00014492050000a0910280005038814000281440a00014082050000a031020000202081400001a220a00000d0105000004808280000234410000011a206000008d10000000460828000023041000000a220a0000050105000002688280000134410000009820a000004c104000002608180000130408000009220a0000049104000002408280000120410000002420a000001110500000080828000003841c000001c20a000000e104000000708180000038400000001a20e000000d1050000006882000000304140000018208000000c1000000005082800000284100000014206000000a10000000048820000002440c000001020a0000008104000000308380000018414000000c2080000006103000000288380000014414000000a2080000005103000000208280000010410000000420e000000210500000010820000000840c00000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x2302a81060b181240e3058c09203182c6049014c16302480460ad9140903056a8900298216514020c14b24800a60a1a450493050022a2610280114124814008a00a40a0035450205001aa08102800d1240814006889040800340052040012a0910280095008814004a1a240a0025051205001280890280094034814004a00c40a0025005205
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 62 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 128 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 128 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 160 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_160 : ∀ i, 160 ≤ i → i < 192 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_192 : ∀ i, 192 ≤ i → i < 224 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_224 : ∀ i, 224 ≤ i → i < 233 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 224 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 233 → wireOK i = true := (range_split (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96)) (range_split (range_split wireChecked_128 wireChecked_160) (range_split wireChecked_192 wireChecked_224)))
def wireS (i : Nat) := if i < 233 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 233 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 233
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 8 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 8 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 9
  | 6 => 9
  | 7 => 5
  | _ => 0
def CBM : Nat → Nat
  | 3 => 0
  | 4 => 31
  | 5 => 255
  | 6 => 255
  | 7 => 15
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x1
  | 4, 0 => 0x2431b8a381020220cc0440410302088c10a146d5003c019003d58c82
  | 5, 0 => 0xc6fc0c0c0901878160b0481812d9e94044001040318f010b014300901b17890361c00041a01810320b00ada020058c041e0d5840402000081014090100c0e015740400a88a0080003080000a00038740a9b8226b31034ac0c2e0148c0c280647e220600010540c778106008769e0002074958083a0337c9002010102c0c0208818066e800040a65828080e01010780e04008100402029920255800001a250400400260f828120229c0406050a8180e0603000040a27404141100820060506008064c80814910023d1a140d010080e06058240c010f0081a130200c0c0322c6085050200c0a02020fe00071e40c6933820a6510113c040a178380c0812808340205028420600008681d010083819010542411010340400000100436080580404
  | 6, 0 => 0x171c041800010ac100270479bf020100400060406404036ccd9b1540380c125c69f1e04010182004bede430040102004000a029096f17000156b0b010114b0203a861c03060181a000381c101e0027a3a1104094080106014200f008ec100401838200a02a7735040701d2d0700a52040348c350f020000c02040180c06858c20a1a09128200211018041a05000340a06020142e29048240a003d414181837c080805040180801009b6d92434d9a1a010098a0c052ec0c02598400c000101942020101820060604004080320c1010010b0140205010446d02010c600020a010180c010b657131540c1c288000c0404060003f03008040801010080402010202001010761800080000a060282c0e1789004080007c100402010040a020180812
  | 7, 0 => 0xf2084309c21180500842
  | 8, 0 => 0x0
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 14
  | 4 => 14
  | 5 => 14
  | 6 => 13
  | 7 => 10
  | _ => 0
def CVM : Nat → Nat
  | 3 => 1
  | 4 => 92
  | 5 => 791
  | 6 => 847
  | 7 => 42
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x24e3
  | 4, 0 => 0x17325000013b406b0000cbb5371841905881900000009834000322002100007400d6c0007c2037791ad0d73c480000000377094c35e0b3a38854b434b00005e7091dcc70d5c00095a00120d30373991c0397ef997e0d6c70e2ae0000253026c32bc000207a26032d5f2897a128700018620d884c50af84ef002a52d7eec0647c7882500465b71388061090c98e88d8ca70da0819746a49e74048271034a8c0dd880d
  | 5, 0 => 0x34429f00002d30001515601475300796b76269a2309c053400002e75a84f375f5838014441da0b6002a11e82d31c0c4530b540197df456400000f5049c345268d68480e80c300002a002e402c0b600230341fc414b4a177454000861000003147970af222b8fa827506bc2b48178a070a842f2023526f0000254077e31a0b2871d0224000008239c327c2410ad8000000000043842db07a008600d809900000341cb00000d7ca3543d41de1c78420153c9d62689d0320fc00026d80000a082844365d1f7f3403c0ba03490ab9de4835001804a09f2071c0521f00000284000002e82a64734000000008632a0d841ee41e97f6c27e000000315c80036c7801c54dc22407b1292000036d5c1d5e8076422a43b9d151d4c01515ac28d00017ce28d993e0d100000001e68000118e00a81df000195d43d8000000064800dc103000028e7f11d3800000000aa00007495d7a0941baa88a8a9f00102b865e80f1000008f000000061740000a84221000020f1100011000403c049c2aa1ac9846549623c74e40000000000039c4600a215b7009ccc054dde3d0d8deda00bc03f0d5003114a8f34070c00000a000010e82ea5cdc03a1e4000007bc0003d4000000002bf5af56a8042c722000c46c000002c048c0630000000000003f0da837f1d0c2c80b2149f45f000007883490ab402e14b800055b169800003390bcc03b0aed43e00842b186917dd003c2b606a89cf100c79862455310b602c7260c2e3894c1ed56e1c0e6b4e23b0b4c2a96631b672ab564d0dd42d915743604a7d528114c9cf20d401a0bec0020d555e80b0de9f0d200352d7c54757c474f02643725ac546307f036484390a7743e23402d4cb05dc578c8d05c8800047725a216981c801ae5a940291d3c0ce5f356935a2c02e0740ce8570036a001c41400c44e7001e282154136720540044349af326442aa1d640c80de82f300ed51867458660c0078f5a8444204102dd084043d742d8900b6827d11cc37c28147362678c914a8c2974320010548078914b443d0b2043d4a942900de013c54a42db00dc0ef3c50016133829589742c648c841c876076a0d242b007a436e00c875661f40b70840347650c523436c25b0a6c00a0ab801a10c813f32152d9322457f00c81ac542dd32065c42d00e8003297d5040b1c2ae4a9e00b002c03700a40df022428707e869600252b065e41dd74193283ccd61210f83760a44711003552174303794a45d1311302a844d8347
  | 5, 1 => 0xb4045300000000061a48000072314c41f200000123cf429f0a6c285113c21c00084f33d4c2ce33ac1e8079400006a820000002795ce16b00000000000006e00000002a252b340000000aa029f00002d53c742c300004128b5128c54100007d1ca390d9800007882e04a0803f32e4740000000000002d44a7c2ec004c2d9000008900142fc0b3015a0000000895000003609b632098dd4eb0473822c9c04a242f607a92b70ac607e00002f3547400000982c612240aa5da0000000035300000001158247266c0a20d5c00007cc0221c6c00003dc7b500d400009b1d1d00023525bf97771a40434749437a009402303389c34a0c00000002c80a5c00061915080a9400016e428f03c02bd5a552bc0ae401e0b8c37f0ac47bd5aa0006267c0008e203550b702be0098000082c00000000003c5c1ce000000063505e4103800c61f1c6343c828d54c16a700a803d006c2f309d429e282400000001f84ff852a14302ab634c753003c0e500a000000000005da019d00c00c9202c5040d242f800004160ae16a3097427a5a701826a1002f03262050b882d6000152f06bddac00000006f400a220701e25a4dd3211ac0000d6413b742819e0acc0005a5000074d89ac5adc0004b000a109a81840ad002a32587a500002eb7382165207c2aa08642c8082574000002a3000128b
  | 6, 0 => 0x219000000001a8000034096000000003000005b00003702d41588074000000000230833400008080000001a01100b4c35079a5078000f240ba17f0002d4a21a09a0bbc000005324000000029769280000003816cf0710010403000106c5ac03b15a040546445db4b8ab82600ed171828411457a1630b99836000004009c5fe6fb00380480002d223600f002623d00000702622ec04a0018506f9316d80705e828800000b470c02e47d0b2027254d01e286c00022250880c43b41fc0918b541c4029b4b158c3262a96ad0bdc5ca09601183388a603495902b4a9800995d00005c602714b0b345d8104000000170800009900dc1960fc0f680e40008f116f004a0221f60cb0b743d4000e82381c59c0001a68308ac678f00a000003601700000380760000cb8bfa51887f01e088543e1ee149000000014000000c45862f2087023801e6f8000153c4560000108b485be2c314c00005a00e504082f04022f7000000000a0820631e4410422d0000001b79d042ad009c0762cd37c82c800008f000002c17a357a9f80005c029f0ad11c86ee46a05395b000c759232032c0001f760f009400000052d8ba83da2fa1672e36a2c221487800015a6990fe07580000270672872a400008378b84a860006d382b85a202f51e8078f522d017c0bbc1be00d07180740542cc151040451a20c017808c5ce2d6179086c4540a77f704305fe00d16e0044256005161007c8c2097612804835600701e28dc55a1d506281005be1041540b855e2a061520b0411a08e16400d4140018176008d47e10e00e15a97082d417e8a67a1a56416d807c5e661404f1e1417e0b908580c86962ff178118404627338e000801c00f698825c5c423d089002c590019170068c5db0fc1e7118c0320ed11408444185550670b0826400917b0a1546c01e1658b700242c30190030010489e858098222200001954405c2f400e0b9046829b150ae0453212e1690bcc5f81310d900f4df067509a0bac146c1c512800c1f203809698ac17c2d507d0bb4f640af1ba0394039d1e0eb0a7000203104911e414e2d50f98ce43f203150411e402a0b5a98833c5d00c20f28a79a1003d00b87d42701220ed0460e3020a0ded45c5760207720b501902d301583fc480a3a0130b3946e2be0198be037a140
  | 6, 1 => 0xcfaf28000e9f0dd0a70064000941c304f6e2ee0000ac804bd0375d800000000016c87ac0002dd15c8046d3e5b9864956006a2903c22dc8c42d9d1701188308d291690a62d2c2fe16180a4587100003806c000239000000000045d05b00f8f7e00087480003400070cf8b5800000017b0c0057e0340001b093302f7000021c33401515280000001272a934e801efaf006000000000000e0c005e256c170000051800050082a052ef9901e11cc8f8a090000000f9a1f4166805004aa2b06a0b401020066218c004740000ea86706000000089e7c5ea0aa0ea0001170000225284407a78907f00b80402d3090000054200016307601802db01328a01f00f63c439d0ad800086900c4aa278e0000618396d3101f04482760250548b6000023d0c680ed4be0df11f954000099c0010221d7847b01880a837a0008000000550015050002c0000007d100003e92b13cf000c23c02616a0bd85b42a225c8b1825e2eb000547c5360000028e24f6c2d201d00a46ee00200500b802c19b0e78a05d080ce00c80000301f05af804800000000000001124670100a3ad7ea1800d849817a1ed00000941fc1f507e1180f7401008f824400003558380a4f6e000b588af403802417d00f00780be94d00000001970eb844c0012b0478000025cf9811a9f007701a50f08bd8b4a0000e609dc00002816080003ac2ee00011cea2c19d0d08264000bb711c74b433e00006280500003291800001be42d306894cc0000090f727650b6000
  | 7, 0 => 0x2ecbaac2b04014302bb6ac105c004112e02d5a079324350ab72d20000001d3b46c000c000492d2000144cafab453135000b280540d35
  | 8, 0 => 0x0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 41 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 5 s ws hint
  | 1 => checkCutEntry dom_205 roots_205 4 s ws hint
  | 2 => checkCutEntry dom_283 roots_283 5 s ws hint
  | 3 => checkCutEntry dom_303 roots_303 6 s ws hint
  | 4 => checkCutEntry dom_329 roots_329 7 s ws hint
  | 5 => checkCutEntry dom_330 roots_330 8 s ws hint
  | 6 => checkCutEntry dom_334 roots_334 5 s ws hint
  | 7 => checkCutEntry dom_345 roots_345 5 s ws hint
  | 8 => checkCutEntry dom_348 roots_348 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_349 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_205 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_283 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_303 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_329 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_330 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_334 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_345 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_348 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_349 goalM u ys) : RunD dom_349 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_349 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 49 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 49 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 525 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 512 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 525 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_64) (range_split z5_128 z5_192)) (range_split (range_split z5_256 z5_320) (range_split z5_384 (range_split z5_448 z5_512))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 641 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 640 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 641 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_64) (range_split z6_128 (range_split z6_192 z6_256))) (range_split (range_split z6_320 (range_split z6_384 z6_448)) (range_split z6_512 (range_split z6_576 z6_640))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 91 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 27 64 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 91 → Z 7 i = true := (range_split z7_0 z7_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 3 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) := ((roots_349.map (· &&& dom_349)).sublists.all
  (rootCheck dom_349 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_349 roots_349 goal_349 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_349

theorem low_349 : Lower dom_349 roots_349 goal_349 9 := S_349.noCircuit

def dom_350 : Nat := 0xffffffffffffffff
def goal_350 : Nat := 0xfef0fff5f0f00105
def roots_350 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_350 : Lower dom_350 roots_350 goal_350 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 8, 10)] (by decide +kernel) (by decide +kernel) low_349

def target (x : Fin 6 → Bool) : Bool := (18370464311818584325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [14, 7]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_350.testBit r.val = true →
    roots_350.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_350.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_350, Avail mask256 roots_350 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_350 hfan 0 roots_350 roots_350 rfl hsup0
  set out := (execN C.gates roots_350).getD C.output 0
  have hout : out &&& dom_350 = goal_350 &&& dom_350 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_350.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_350 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_350 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_350).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_350)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_350).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_350 &&& mask256 = dom_350 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_350 = goal_350 &&& dom_350 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_350, hd63, hout]
  have hncT : ¬ IsConst dom_350 goal_350 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_350 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_350 roots_350 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_350, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_350 roots_350 0 roots_350 from rfl) hwsD
  have hL := low_350 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_128449__k10

theorem PEqualNP.Outside.V_meta_128449__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370464311818584325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370464311818584325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128449__k10.upper, PEqualNP.Outside.V_meta_128449__k10.lower⟩
