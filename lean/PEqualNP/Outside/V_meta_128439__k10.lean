import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128439__k10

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

def dom_80 : Nat := 0x4400440044004400
def goal_80 : Nat := 0x4000440000000400
def roots_80 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_80
def pairsG : List (Nat × Nat) := [(30, 62), (14, 46), (58, 62), (26, 10), (58, 42), (14, 10), (14, 62), (26, 62), (58, 46), (26, 42), (30, 46), (14, 42), (58, 10), (30, 10), (26, 46), (30, 42)]
def r1sG : List Nat := [0x1e, 0xe, 0x3a, 0x1a, 0x3a, 0xe, 0xe, 0x1a, 0x3a, 0x1a, 0x1e, 0xe, 0x3a, 0x1e, 0x1a, 0x1e]
def r2sG : List Nat := [0x3e, 0x2e, 0x3e, 0xa, 0x2a, 0xa, 0x3e, 0x3e, 0x2e, 0x2a, 0x2e, 0x2a, 0xa, 0xa, 0x2e, 0x2a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e0a0a0a, 0x1a1a1a0a0a0a, 0x1e1e1e0a0a0a]
def goalM : Nat := goal_80 &&& dom_80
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
  | 3, 0 => 0x18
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
  | 0 => 0x880088000000000110000001100000020002000200020000400040004000400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1114f79dac63539c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd700c545c7ba38
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 63 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_80 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_80 goalM u ys) : RunD dom_80 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_80 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_80.map (· &&& dom_80)).sublists.all
  (rootCheck dom_80 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_80 roots_80 goal_80 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_80

theorem low_80 : Lower dom_80 roots_80 goal_80 4 := S_80.noCircuit

def dom_81 : Nat := 0x4444444444444444
def goal_81 : Nat := 0x4000440400000404
def roots_81 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_81 : Lower dom_81 roots_81 goal_81 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 38, 46)] (by decide +kernel) (by decide +kernel) low_80

def dom_97 : Nat := 0x5555555555555555
def goal_97 : Nat := 0x5000551500001515
def roots_97 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_97 : Lower dom_97 roots_97 goal_97 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 4, 6)] (by decide +kernel) (by decide +kernel) low_81

def dom_282 : Nat := 0x30003000000000
def goal_282 : Nat := 0x20001000000000
def roots_282 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_282
def pairsG : List (Nat × Nat) := [(52, 53), (37, 53), (52, 36), (37, 36)]
def r1sG : List Nat := [0x34, 0x25, 0x34, 0x25]
def r2sG : List Nat := [0x35, 0x35, 0x24, 0x24]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x252525242424, 0x343434242424]
def goalM : Nat := goal_282 &&& dom_282
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 4
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0xc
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
  | 2, 0 => 0x72
  | 3, 0 => 0xd2
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd242e2
  | 3, 0 => 0xd2e0ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc00000000000020002000000000400040000000000003000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 54 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_282 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_282 == dom_282) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_282 goalM u ys) : RunD dom_282 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_282 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_283 : Nat := 0x30003000300030
def goal_283 : Nat := 0x20001000000010
def roots_283 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_283 : Lower dom_283 roots_283 goal_283 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30003000000000, 21, 53)] (by decide +kernel) (by decide +kernel) low_282

def dom_284 : Nat := 0x3030303030303030
def goal_284 : Nat := 0x3020101000001010
def roots_284 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_284 : Lower dom_284 roots_284 goal_284 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000, 52, 60)] (by decide +kernel) (by decide +kernel) low_283

def dom_306 : Nat := 0x3333333333333333
def goal_306 : Nat := 0x3020111100001111
def roots_306 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_306 : Lower dom_306 roots_306 goal_306 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 49, 53)] (by decide +kernel) (by decide +kernel) low_284

def dom_322 : Nat := 0x33003300000000
def goal_322 : Nat := 0x20001100000000
def roots_322 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_322 : Lower dom_322 roots_322 goal_322 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30003000000000, 49, 53)] (by decide +kernel) (by decide +kernel) low_282

def dom_395 : Nat := 0xcc
def goal_395 : Nat := 0x84
def roots_395 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_395
def pairsG : List (Nat × Nat) := [(6, 7), (3, 7), (3, 2), (6, 2)]
def r1sG : List Nat := [0x6, 0x3, 0x3, 0x6]
def r2sG : List Nat := [0x7, 0x7, 0x2, 0x2]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x30303020202, 0x60606020202]
def goalM : Nat := goal_395 &&& dom_395
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2
  | 3, 0 => 0x2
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
  | 2, 0 => 0x39
  | 3, 0 => 0x78
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd2e242
  | 3, 0 => 0xd238b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc088440c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 8 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_395 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_395 == dom_395) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_395 goalM u ys) : RunD dom_395 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_395 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_395.map (· &&& dom_395)).sublists.all
  (rootCheck dom_395 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_395 roots_395 goal_395 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_395

theorem low_395 : Lower dom_395 roots_395 goal_395 4 := S_395.noCircuit

def dom_398 : Nat := 0xcc00000000
def goal_398 : Nat := 0x8400000000
def roots_398 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_398
def pairsG : List (Nat × Nat) := [(38, 39), (35, 39), (38, 34), (35, 34)]
def r1sG : List Nat := [0x26, 0x23, 0x26, 0x23]
def r2sG : List Nat := [0x27, 0x27, 0x22, 0x22]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x232323222222, 0x262626222222]
def goalM : Nat := goal_398 &&& dom_398
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 3
  | 3 => 4
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x4
  | 3, 0 => 0xe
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
  | 2, 0 => 0xd8
  | 3, 0 => 0x78
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe2e4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000880000000044000000000c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 40 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_398 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_398 == dom_398) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_398 goalM u ys) : RunD dom_398 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_398 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_398.map (· &&& dom_398)).sublists.all
  (rootCheck dom_398 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_398 roots_398 goal_398 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_398

theorem low_398 : Lower dom_398 roots_398 goal_398 4 := S_398.noCircuit

def dom_409 : Nat := 0xcc00cc00000000
def goal_409 : Nat := 0x80008400000000
def roots_409 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_409 : Lower dom_409 roots_409 goal_409 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000000000, 34, 50)] (by decide +kernel) (by decide +kernel) low_398

def dom_416 : Nat := 0xcc00
def goal_416 : Nat := 0x8400
def roots_416 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_416
def pairsG : List (Nat × Nat) := [(11, 15), (14, 15), (11, 10), (14, 10)]
def r1sG : List Nat := [0xb, 0xe, 0xb, 0xe]
def r2sG : List Nat := [0xf, 0xf, 0xa, 0xa]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xb0b0b0a0a0a, 0xe0e0e0a0a0a]
def goalM : Nat := goal_416 &&& dom_416
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 3
  | 3 => 2
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x4
  | 3, 0 => 0x2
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
  | 2, 0 => 0x4b
  | 3, 0 => 0xc6
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe220b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000880044000c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 16 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_416 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_416 == dom_416) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_416 goalM u ys) : RunD dom_416 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_416 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_416.map (· &&& dom_416)).sublists.all
  (rootCheck dom_416 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_416 roots_416 goal_416 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_416

theorem low_416 : Lower dom_416 roots_416 goal_416 4 := S_416.noCircuit

def dom_417 : Nat := 0xcc000000cc00
def goal_417 : Nat := 0xc40000008400
def roots_417 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_417 : Lower dom_417 roots_417 goal_417 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc0000000000, 14, 46)] (by decide +kernel) (by decide +kernel) low_416

def dom_420 : Nat := 0xcc00cc00cc00cc00
def goal_420 : Nat := 0xc000c40080008400
def roots_420 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_420 : Lower dom_420 roots_420 goal_420 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc000000, 10, 26)] (by decide +kernel) (by decide +kernel) low_417

def dom_429 : Nat := 0xcccccccccccccccc
def goal_429 : Nat := 0xc080c48480808484
def roots_429 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_429 : Lower dom_429 roots_429 goal_429 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00, 38, 46)] (by decide +kernel) (by decide +kernel) low_420

def dom_433 : Nat := 0xcccc0000cccc
def goal_433 : Nat := 0xc48400008484
def roots_433 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_433 : Lower dom_433 roots_433 goal_433 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc00, 38, 46)] (by decide +kernel) (by decide +kernel) low_417

def dom_436 : Nat := 0xcccc
def goal_436 : Nat := 0x8484
def roots_436 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_436
def pairsG : List (Nat × Nat) := [(11, 15), (6, 7), (3, 7), (14, 15), (3, 2), (11, 10), (14, 10), (6, 2), (3, 15), (6, 15), (14, 7), (3, 10), (6, 10), (11, 7), (11, 2), (14, 2)]
def r1sG : List Nat := [0xb, 0x6, 0x3, 0xe, 0x3, 0xb, 0xe, 0x6, 0x3, 0x6, 0xe, 0x3, 0x6, 0xb, 0xb, 0xe]
def r2sG : List Nat := [0xf, 0x7, 0x7, 0xf, 0x2, 0xa, 0xa, 0x2, 0xf, 0xf, 0x7, 0xa, 0xa, 0x7, 0x2, 0x2]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303020202, 0x60606020202, 0xb0b0b020202]
def goalM : Nat := goal_436 &&& dom_436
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
  | 3, 0 => 0xe4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0888844440c0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x96ca693596ca6935
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x270f270fd8f0d8f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 16 (i % 128)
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
  | 2 => 6
  | 3 => 6
  | _ => 0
def CVM : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x24
  | 3, 0 => 0x24280
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_395 roots_395 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_436 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_395 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_436 == dom_436) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_436 goalM u ys) : RunD dom_436 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_436 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_436.map (· &&& dom_436)).sublists.all
  (rootCheck dom_436 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_436 roots_436 goal_436 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_436

theorem low_436 : Lower dom_436 roots_436 goal_436 4 := S_436.noCircuit

def dom_447 : Nat := 0xcccccccc
def goal_447 : Nat := 0x80808484
def roots_447 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_447 : Lower dom_447 roots_447 goal_447 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000, 2, 18)] (by decide +kernel) (by decide +kernel) low_436

def dom_483 : Nat := 0xf000f000f000f0
def goal_483 : Nat := 0xa0009000800090
def roots_483 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_483 : Lower dom_483 roots_483 goal_483 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c0, 4, 6)] (by decide +kernel) (by decide +kernel) low_283

def dom_488 : Nat := 0xf0
def goal_488 : Nat := 0x90
def roots_488 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc]
namespace S_488
def pairsG : List (Nat × Nat) := [(5, 7), (6, 7), (6, 4), (5, 4)]
def r1sG : List Nat := [0x5, 0x6, 0x6, 0x5]
def r2sG : List Nat := [0x7, 0x7, 0x4, 0x4]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x50505040404, 0x60606040404]
def goalM : Nat := goal_488 &&& dom_488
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
  | 2, 0 => 0x6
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
  | 2, 0 => 0xe1
  | 3, 0 => 0x27
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0x393348e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0a05030
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 8 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_488 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_488 == dom_488) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_488 goalM u ys) : RunD dom_488 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_488 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_488.map (· &&& dom_488)).sublists.all
  (rootCheck dom_488 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_488 roots_488 goal_488 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_488

theorem low_488 : Lower dom_488 roots_488 goal_488 4 := S_488.noCircuit

def dom_492 : Nat := 0xf0000000f0
def goal_492 : Nat := 0x9000000090
def roots_492 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_492
def pairsG : List (Nat × Nat) := [(5, 7), (6, 7), (38, 39), (37, 39), (6, 4), (5, 4), (37, 36), (38, 36), (6, 39), (5, 39), (38, 7), (5, 36), (6, 36), (37, 7), (38, 4), (37, 4)]
def r1sG : List Nat := [0x5, 0x6, 0x26, 0x25, 0x6, 0x5, 0x25, 0x26, 0x6, 0x5, 0x26, 0x5, 0x6, 0x25, 0x26, 0x25]
def r2sG : List Nat := [0x7, 0x7, 0x27, 0x27, 0x4, 0x4, 0x24, 0x24, 0x27, 0x27, 0x7, 0x24, 0x24, 0x7, 0x4, 0x4]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x50505040404, 0x60606040404, 0x252525040404]
def goalM : Nat := goal_492 &&& dom_492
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
  | 3, 0 => 0x6
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x34b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000c0a0000000a050000000503000000030
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5596aa695596aa69
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x270f270fd8f0d8f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 40 (i % 128)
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
  | 2 => 5
  | 3 => 6
  | _ => 0
def CVM : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1f
  | 3, 0 => 0x1f02b
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 1 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_488 roots_488 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_492 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_488 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_492 == dom_492) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_492 goalM u ys) : RunD dom_492 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_492 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_492.map (· &&& dom_492)).sublists.all
  (rootCheck dom_492 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_492 roots_492 goal_492 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_492

theorem low_492 : Lower dom_492 roots_492 goal_492 4 := S_492.noCircuit

def dom_498 : Nat := 0xf000f0
def goal_498 : Nat := 0x800090
def roots_498 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_498 : Lower dom_498 roots_498 goal_498 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf00000, 4, 20)] (by decide +kernel) (by decide +kernel) low_488

def dom_501 : Nat := 0xf000f000000000
def goal_501 : Nat := 0xa0009000000000
def roots_501 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_501 : Lower dom_501 roots_501 goal_501 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_282

def dom_502 : Nat := 0xf000f000f000f0
def goal_502 : Nat := 0xa0009000800090
def roots_502 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_502
def pairsG : List (Nat × Nat) := [(5, 7), (6, 7), (38, 39), (21, 53), (52, 53), (21, 23), (22, 23), (54, 55), (37, 53), (37, 39), (52, 36), (6, 4), (5, 4), (37, 36), (20, 4), (38, 36), (6, 39), (5, 39), (37, 55), (5, 53), (20, 23), (52, 55), (5, 23), (22, 55), (20, 53), (6, 23), (38, 55), (21, 55), (21, 7), (38, 7), (22, 7), (54, 39), (54, 53), (20, 36), (54, 23), (5, 36), (6, 36), (37, 7), (22, 4), (21, 4), (38, 4), (54, 36), (37, 4), (52, 4), (20, 55), (6, 55), (5, 55), (22, 39), (21, 39), (52, 23), (38, 53), (37, 23), (22, 53), (38, 23), (20, 7), (52, 39), (54, 7), (21, 36), (22, 36), (54, 4), (6, 53), (20, 39), (52, 7)]
def r1sG : List Nat := [0x5, 0x6, 0x26, 0x15, 0x34, 0x15, 0x16, 0x36, 0x25, 0x25, 0x34, 0x6, 0x5, 0x25, 0x14, 0x26, 0x6, 0x5, 0x25, 0x5, 0x14, 0x34, 0x5, 0x16, 0x14, 0x6, 0x26, 0x15, 0x15, 0x26, 0x16, 0x36, 0x36, 0x14, 0x36, 0x5, 0x6, 0x25, 0x16, 0x15, 0x26, 0x36, 0x25, 0x34, 0x14, 0x6, 0x5, 0x16, 0x15, 0x34, 0x26, 0x25, 0x16, 0x26, 0x14, 0x34, 0x36, 0x15, 0x16, 0x36, 0x6, 0x14, 0x34]
def r2sG : List Nat := [0x7, 0x7, 0x27, 0x35, 0x35, 0x17, 0x17, 0x37, 0x35, 0x27, 0x24, 0x4, 0x4, 0x24, 0x4, 0x24, 0x27, 0x27, 0x37, 0x35, 0x17, 0x37, 0x17, 0x37, 0x35, 0x17, 0x37, 0x37, 0x7, 0x7, 0x7, 0x27, 0x35, 0x24, 0x17, 0x24, 0x24, 0x7, 0x4, 0x4, 0x4, 0x24, 0x4, 0x4, 0x37, 0x37, 0x37, 0x27, 0x27, 0x17, 0x35, 0x17, 0x35, 0x17, 0x7, 0x27, 0x7, 0x24, 0x24, 0x4, 0x35, 0x27, 0x7]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x50505040404, 0x60606040404, 0x141414040404]
def goalM : Nat := goal_502 &&& dom_502
def NN : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 33
  | 5 => 32
  | 6 => 3
  | _ => 0
def HBW : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 6
  | 5 => 6
  | 6 => 3
  | _ => 0
def HBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 15
  | 5 => 15
  | 6 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x144d84
  | 4, 0 => 0xa14132a2684080440087080
  | 5, 0 => 0x784b1954218f00220800500c
  | 6, 0 => 0x4
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 6
  | 5 => 6
  | 6 => 2
  | _ => 0
def HVM : Nat → Nat
  | 2 => 1
  | 3 => 12
  | 4 => 38
  | 5 => 37
  | 6 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x1
  | 3, 0 => 0x831065409b2a7
  | 4, 0 => 0x1908080c3c684b1007870000050147d73506d321c0d561275669104e24a
  | 5, 0 => 0x1970c08044875913403894c000a21f0197403014143c554271e69b60b
  | 6, 0 => 0xb1
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x2022
  | 3, 0 => 0x70825480cdd6c8350818dc348368d20dd2c8370c20db608375120e02013
  | 4, 0 => 0x59534c47dd348450d308454818047cd204479d40c4595348480d204481d54846d5348481d30846133484759348474d200401434837953c8454a206479d4084553206434810046d53084020748378e348474d288478d204475334847d5206401b548334a204478d2014788184454d2c845513484
  | 5, 0 => 0x15348011534c288579530819554cd308579754d2140795348479d54d215e54d248579540d314054d288479d34c215e54d204501e548191f54d30850154cd211e54d305578d308116054d308501e34c111e54d207579540d215e61534c501e74d21007d5348455234c295534c200501e3481100815348479854d215e552348579754d315e54d3085
  | 6, 0 => 0x795348479534c214079534c4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000f000c000c0f000f000500050f000f000000000f000c000f000c0f000c000d000c0f000c000c000c0f000c000500040f000c000000000f000a000f000a0f0005000f00050f0005000500050f0000000f00000f0000000500000f0000000000000e000e000e000e0e000e000c000c0d000d000d000d0d000c000d000c0c000f000c000f0c000c000c000c0a000a000a000a0a000a000800080a000a000000000a0000000a00000500050005000505000000050000030003000300030100010001000100000f0000000f000003000300030000030002000300000300000003000000000f000f0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5dbeaf75e6a5afd6fbfd7eefcf6bdfad26b83c9690929e53ffbddebffd8e67f7df6bb57e7b1ccd6bb6d56abcd4319adf7daed5f9ec7335a4d30582d210424a6fdbdeefd9fe77f9ffef77afff6399fdf7daed5f9ec7335b7e9cd63ecd8227c6dd29a47c1b044d09304140b004009207cf79ff7fb3eefbce9e53baf342d5e37df6bb57e7b1ccd6fbed76afcf6399ac74f39df79b3eef1ce9a51aaf340c463020944a8184e332900100840000846000020108000108c0010080400c0000147df6bb57e7b1ccd6dba5348f836089a18b2d72a865f9dce70610c0100982208102c6538264fbb074492a95432bce652082512a06138cca4004221400271980b651f0da5bdb586b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x77fff23fffffa7ff7d2bffb71b5fff38da57c86e36be9e738fff812ffff81fff1fff025ffff03ffe3ffe04bfffe07fec257c00636bc0e7184af800c6d781ce71fff025ffff03ff3c7cffbe1ff9fbf07851ff6c36b3f66081f380287fe00fc101470010dac01982028e0021b580331c7ffc097fffc0fff8fff812ffff81ffefebfffefef7fee7c3d7e049fdee05cfbfaffffbfbdffb9f0f5f8127f7b8173f1fff025ffff03ffe3ffe04bfffe07fec257c00636bc0e7081f380287fe00fc0e000fda0000fc00000000000000000078503f6c0423f46070007ed00007e006fc18ffaf003fe071c001fb40001f80038003f680003f00070007ed00007e00496a0de472505863
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x5123080668924032402204004608080134404009220800491010007080800304040014208000a10300050808002440c00102000006104000308080018400000420800021030001081000084040004200000000400000018000000800000020000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 56 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 63 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 63 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 33 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 1 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 33 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 33 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 33
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 6 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 6 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => 7
  | _ => 0
def CBM : Nat → Nat
  | 2 => 0
  | 3 => 3
  | 4 => 15
  | 5 => 15
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0xa
  | 3, 0 => 0x1a4408
  | 4, 0 => 0x602c004c0c1a020c1d1709189e3e2a0a
  | 5, 0 => 0x2a0940c102174c24306840c60303
  | 6, 0 => 0x0
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 2 => 11
  | 3 => 11
  | 4 => 11
  | 5 => 10
  | _ => 0
def CVM : Nat → Nat
  | 2 => 2
  | 3 => 16
  | 4 => 73
  | 5 => 51
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x2a4638
  | 3, 0 => 0x1f9ccc7a50020b3f58caa11df15c4d000000d369900062c
  | 4, 0 => 0xd4000d0529c1a00053ea62a348ec749320440b0b4a45a03fa560000004649b52496a4300014b9482ec0011295199ebe4000004517e0fe2704ae6cc9322e2b2ed800237117104001f57c3111201634fe99f06abf4092ec741c63e34a1162012783d421233
  | 5, 0 => 0x90b90e4cf318379340000000108c2000dd2fc1a52c2055019000009214a0662306e4e87c3e000175281aa00cf8dcef474f20000f102330a1570a0af3ec273e126
  | 6, 0 => 0x0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 29 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_283 roots_283 5 s ws hint
  | 1 => checkCutEntry dom_483 roots_483 6 s ws hint
  | 2 => checkCutEntry dom_492 roots_492 4 s ws hint
  | 3 => checkCutEntry dom_498 roots_498 5 s ws hint
  | 4 => checkCutEntry dom_501 roots_501 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_502 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_283 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_483 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_492 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_498 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_501 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_502 goalM u ys) : RunD dom_502 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_502 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 33 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_502.map (· &&& dom_502)).sublists.all
  (rootCheck dom_502 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_502 roots_502 goal_502 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_502

theorem low_502 : Lower dom_502 roots_502 goal_502 7 := S_502.noCircuit

def dom_503 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_503 : Nat := 0xf0a0d09080809090
def roots_503 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_503 : Lower dom_503 roots_503 goal_503 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000, 38, 46)] (by decide +kernel) (by decide +kernel) low_502

def dom_540 : Nat := 0xf0f00000f0f00000
def goal_540 : Nat := 0xf0a0000080800000
def roots_540 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_540
def pairsG : List (Nat × Nat) := [(52, 60), (29, 61), (28, 60), (54, 62), (30, 31), (21, 53), (29, 31), (30, 62), (52, 53), (21, 23), (22, 23), (54, 55), (21, 61), (20, 60), (22, 31), (22, 62), (21, 31), (20, 23), (52, 55), (52, 62), (28, 31), (29, 63), (54, 63), (22, 55), (20, 53), (30, 63), (28, 62), (21, 55), (52, 61), (28, 61), (54, 53), (29, 53), (54, 23), (29, 23), (30, 23), (54, 60), (29, 60), (30, 60), (52, 63), (20, 55), (28, 63), (20, 31), (21, 63), (20, 62), (22, 63), (20, 61), (54, 61), (30, 61), (29, 62), (52, 23), (22, 53), (54, 31), (28, 23), (30, 55), (28, 53), (29, 55), (21, 60), (22, 60), (20, 63), (22, 61), (21, 62), (28, 55), (52, 31), (30, 53)]
def r1sG : List Nat := [0x34, 0x1d, 0x1c, 0x36, 0x1e, 0x15, 0x1d, 0x1e, 0x34, 0x15, 0x16, 0x36, 0x15, 0x14, 0x16, 0x16, 0x15, 0x14, 0x34, 0x34, 0x1c, 0x1d, 0x36, 0x16, 0x14, 0x1e, 0x1c, 0x15, 0x34, 0x1c, 0x36, 0x1d, 0x36, 0x1d, 0x1e, 0x36, 0x1d, 0x1e, 0x34, 0x14, 0x1c, 0x14, 0x15, 0x14, 0x16, 0x14, 0x36, 0x1e, 0x1d, 0x34, 0x16, 0x36, 0x1c, 0x1e, 0x1c, 0x1d, 0x15, 0x16, 0x14, 0x16, 0x15, 0x1c, 0x34, 0x1e]
def r2sG : List Nat := [0x3c, 0x3d, 0x3c, 0x3e, 0x1f, 0x35, 0x1f, 0x3e, 0x35, 0x17, 0x17, 0x37, 0x3d, 0x3c, 0x1f, 0x3e, 0x1f, 0x17, 0x37, 0x3e, 0x1f, 0x3f, 0x3f, 0x37, 0x35, 0x3f, 0x3e, 0x37, 0x3d, 0x3d, 0x35, 0x35, 0x17, 0x17, 0x17, 0x3c, 0x3c, 0x3c, 0x3f, 0x37, 0x3f, 0x1f, 0x3f, 0x3e, 0x3f, 0x3d, 0x3d, 0x3d, 0x3e, 0x17, 0x35, 0x1f, 0x17, 0x37, 0x35, 0x37, 0x3c, 0x3c, 0x3f, 0x3d, 0x3e, 0x37, 0x1f, 0x35]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := []
def goalM : Nat := goal_540 &&& dom_540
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
  | 0 => 0xf0f0000000000000f0000000f0000000c0c00000c0c00000a0a00000a0a00000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x400a4049504c0909a0f18136a63000d68a2cd02d42c0cc981181041288211262
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbfe5fdf8ffecb9af5f09ff783679f0df74bb1fc70effced8ecfef7c7fbf75f72
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 64 (i % 128)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_540 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_540 goalM u ys) : RunD dom_540 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_540 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_540.map (· &&& dom_540)).sublists.all
  (rootCheck dom_540 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_540 roots_540 goal_540 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_540

theorem low_540 : Lower dom_540 roots_540 goal_540 4 := S_540.noCircuit

def dom_547 : Nat := 0xffffffffffffffff
def goal_547 : Nat := 0xf0a0d59580809595
def roots_547 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_547 : Lower dom_547 roots_547 goal_547 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 2, 6)] (by decide +kernel) (by decide +kernel) low_503

def dom_551 : Nat := 0xff00ff00ff00ff
def goal_551 : Nat := 0xa0009500800095
def roots_551 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_551 : Lower dom_551 roots_551 goal_551 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 2, 6)] (by decide +kernel) (by decide +kernel) low_502

def dom_560 : Nat := 0xff00000000
def goal_560 : Nat := 0x9500000000
def roots_560 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_560 : Lower dom_560 roots_560 goal_560 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_398

def dom_571 : Nat := 0xff00ff00000000
def goal_571 : Nat := 0xa0009500000000
def roots_571 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_571 : Lower dom_571 roots_571 goal_571 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_322

def dom_572 : Nat := 0xff00ff00000000
def goal_572 : Nat := 0xa0009500000000
def roots_572 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_572
def pairsG : List (Nat × Nat) := [(51, 55), (49, 53), (38, 39), (52, 53), (35, 39), (54, 55), (37, 53), (37, 39), (38, 34), (52, 36), (37, 36), (50, 34), (38, 36), (35, 34), (33, 32), (48, 32), (35, 55), (48, 53), (50, 55), (33, 53), (37, 55), (33, 39), (52, 55), (38, 55), (49, 55), (54, 39), (48, 34), (54, 53), (33, 34), (51, 39), (48, 36), (51, 53), (33, 36), (54, 34), (35, 32), (50, 32), (37, 32), (52, 32), (54, 36), (38, 32), (51, 34), (49, 32), (33, 55), (48, 55), (49, 39), (38, 53), (50, 39), (50, 53), (52, 39), (35, 53), (50, 36), (35, 36), (49, 34), (52, 34), (37, 34), (49, 36), (51, 32), (54, 32), (48, 39), (51, 36)]
def r1sG : List Nat := [0x33, 0x31, 0x26, 0x34, 0x23, 0x36, 0x25, 0x25, 0x26, 0x34, 0x25, 0x32, 0x26, 0x23, 0x21, 0x30, 0x23, 0x30, 0x32, 0x21, 0x25, 0x21, 0x34, 0x26, 0x31, 0x36, 0x30, 0x36, 0x21, 0x33, 0x30, 0x33, 0x21, 0x36, 0x23, 0x32, 0x25, 0x34, 0x36, 0x26, 0x33, 0x31, 0x21, 0x30, 0x31, 0x26, 0x32, 0x32, 0x34, 0x23, 0x32, 0x23, 0x31, 0x34, 0x25, 0x31, 0x33, 0x36, 0x30, 0x33]
def r2sG : List Nat := [0x37, 0x35, 0x27, 0x35, 0x27, 0x37, 0x35, 0x27, 0x22, 0x24, 0x24, 0x22, 0x24, 0x22, 0x20, 0x20, 0x37, 0x35, 0x37, 0x35, 0x37, 0x27, 0x37, 0x37, 0x37, 0x27, 0x22, 0x35, 0x22, 0x27, 0x24, 0x35, 0x24, 0x22, 0x20, 0x20, 0x20, 0x20, 0x24, 0x20, 0x22, 0x20, 0x37, 0x37, 0x27, 0x35, 0x27, 0x35, 0x27, 0x35, 0x24, 0x24, 0x22, 0x22, 0x22, 0x24, 0x20, 0x20, 0x27, 0x24]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x212121202020, 0x232323202020, 0x252525202020]
def goalM : Nat := goal_572 &&& dom_572
def NN : Nat → Nat
  | 3 => 9
  | 4 => 17
  | 5 => 22
  | 6 => 3
  | _ => 0
def HBW : Nat → Nat
  | 3 => 5
  | 4 => 5
  | 5 => 6
  | 6 => 4
  | _ => 0
def HBM : Nat → Nat
  | 3 => 3
  | 4 => 7
  | 5 => 7
  | 6 => 0
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x88849
  | 4, 0 => 0x9113620805
  | 5, 0 => 0x9c18c60c0e2
  | 6, 0 => 0xc
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 4
  | 4 => 5
  | 5 => 5
  | 6 => 2
  | _ => 0
def HVM : Nat → Nat
  | 3 => 10
  | 4 => 19
  | 5 => 25
  | 6 => 3
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x265983417
  | 4, 0 => 0x7b801190110184b640a943547
  | 5, 0 => 0x5541a470000c251e9800a39d9ae5862a
  | 6, 0 => 0x1e
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x49063924e728a0e2c31c5883718670624da601c9863
  | 4, 0 => 0x398636a8c14729274049a638b94847358649c5a649c5a845984147312649352646988149c1a949b8c24718824939a64729064
  | 5, 0 => 0x1ee6ad2ae6ad265839ab4ab56930540e59848e6a92659b9a93281cd31100e6acc8e6acc5572d2612b9a931140d59828f7356657352822b9ab4955cd5a0ca07354648b9ab32826e6991cd5a4eb1735685
  | 6, 0 => 0x39ab49940e6acc80735694
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00cc00000000ff00c000000000ff00aa00000000ff00a000000000ff005500000000ff000000000000f000f000000000f000c000000000cc00cc00000000c000c000000000aa00aa00000000a000a0000000005f005f000000005500550000000050005000000000330033000000000f003f000000000f000f000000000000ff0000000000003f00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfbffbeeefc7bb3ffb5fbeaefc69b2ffffdf7fff7feefbff5db7aef568eebfb5fbeaefc69b2ffb5db6aef468a2b26120f20ad017ec22120e20ac0132cb0ee1ceaa85393520020c20a8011249da1715b13964d30400010001004c0fbfffefffeffb3f625e8ea4ec69b2c22120e20ac0132c4f11e31557ac6caddedf1df53fecd3d9edf0df52fe81304a249510b975d404a0415103964d0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x473fd02bfff29ff403fc00abff00ff403fc00abff00ff403fc00abff00ffbfeafffdddfff6b002ac0089df006bc8ffc41ebff16ff403fc00abff00ff4715d0237f529b54015c0023f500b5403fc00abff00ff403fc00abff00ffbfc03ff5400ff00bfc03ff5400ff0088c004140001600b8ea2fdc80ad64abfc03ff5400ff0037003be1400e900ffd53ff7620ff94bfc03ff5400ff00
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xd1120812404d20449008809200220300134410004910200120410004810300038410000a1040001841000041000000841000021030000840800021010000840000000040000000c0000002000000040000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 56 (i % 128)
def p1At (i : Nat) := fld (W1 (i / 128)) 60 (i % 128)
def p2At (i : Nat) := fld (W2 (i / 128)) 60 (i % 128)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 20 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 0 = true)
def wireS (i : Nat) := if i < 20 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 20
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
  | 3 => 4
  | 4 => 7
  | 5 => 9
  | 6 => 3
  | _ => 0
def CBM : Nat → Nat
  | 3 => 3
  | 4 => 15
  | 5 => 15
  | 6 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xc846
  | 4, 0 => 0x946d7190800b860408a820818302
  | 5, 0 => 0x7201c04000100c010d814060a0503002
  | 6, 0 => 0x6
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 11
  | 4 => 11
  | 5 => 10
  | 6 => 8
  | _ => 0
def CVM : Nat → Nat
  | 3 => 11
  | 4 => 37
  | 5 => 54
  | 6 => 3
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x6fe0d0002fb2d66ad319813a1d956e
  | 4, 0 => 0x3411f2860f0800524a2d078a59d0800850000007d16ea5997cae4ca800000524ab9877f51e0aa3232d8ed4b39b830e7c51ea08
  | 5, 0 => 0x78305585f17c0010a64c00024c717da954c2d2e4b76bcd173e0508030850000008a87c04000ad0001d318005c19b7fcfd28dfb168fa7a0bb08a160343a0002d2c4c00149a
  | 6, 0 => 0x94dc0
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 30 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_322 roots_322 5 s ws hint
  | 1 => checkCutEntry dom_409 roots_409 5 s ws hint
  | 2 => checkCutEntry dom_501 roots_501 5 s ws hint
  | 3 => checkCutEntry dom_560 roots_560 5 s ws hint
  | 4 => checkCutEntry dom_571 roots_571 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_572 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_322 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_409 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_501 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_560 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_571 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_572 goalM u ys) : RunD dom_572 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_572 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 22 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_572.map (· &&& dom_572)).sublists.all
  (rootCheck dom_572 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_572 roots_572 goal_572 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_572

theorem low_572 : Lower dom_572 roots_572 goal_572 7 := S_572.noCircuit

def dom_575 : Nat := 0xff00ff00ff00ff00
def goal_575 : Nat := 0xf000d50080009500
def roots_575 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_575 : Lower dom_575 roots_575 goal_575 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00, 12, 14)] (by decide +kernel) (by decide +kernel) low_420

def dom_598 : Nat := 0xffff0000ffff
def goal_598 : Nat := 0xd59500009595
def roots_598 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_598 : Lower dom_598 roots_598 goal_598 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_433

def dom_608 : Nat := 0xffff0000ffff0000
def goal_608 : Nat := 0xf0a0000080800000
def roots_608 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_608 : Lower dom_608 roots_608 goal_608 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 19, 23)] (by decide +kernel) (by decide +kernel) low_540

def dom_615 : Nat := 0xffffffff
def goal_615 : Nat := 0x80809595
def roots_615 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_615 : Lower dom_615 roots_615 goal_615 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_447

def dom_619 : Nat := 0xffffffff00000000
def goal_619 : Nat := 0xf0a0d59500000000
def roots_619 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_619 : Lower dom_619 roots_619 goal_619 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000, 38, 46)] (by decide +kernel) (by decide +kernel) low_572

def dom_620 : Nat := 0xffffffffffffffff
def goal_620 : Nat := 0xf0a0d59580809595
def roots_620 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_620
def pairsG : List (Nat × Nat) := [(11, 15), (45, 47), (52, 60), (51, 55), (5, 7), (29, 61), (49, 53), (59, 63), (6, 7), (38, 39), (28, 60), (43, 47), (54, 62), (30, 31), (21, 53), (19, 23), (29, 31), (30, 62), (57, 61), (52, 53), (14, 46), (35, 39), (21, 23), (56, 60), (27, 31), (38, 46), (22, 23), (54, 55), (37, 53), (13, 15), (58, 62), (3, 7), (37, 39), (14, 15), (45, 61), (38, 34), (26, 10), (14, 12), (1, 0), (41, 40), (24, 8), (56, 40), (3, 2), (13, 12), (52, 36), (18, 2), (58, 42), (6, 4), (11, 10), (43, 42), (5, 4), (37, 36), (14, 10), (20, 4), (50, 34), (38, 36), (35, 34), (45, 44), (6, 2), (28, 12), (9, 8), (33, 32), (16, 0), (48, 32), (58, 63), (35, 55), (13, 61), (56, 62), (3, 15), (37, 47), (17, 23), (6, 39), (48, 53), (21, 61), (11, 47), (51, 63), (20, 60), (18, 23), (50, 55), (33, 53), (43, 63), (5, 39), (9, 15), (3, 23), (27, 63), (37, 55), (35, 47), (22, 31), (33, 39), (38, 62), (14, 31), (5, 53), (56, 61), (41, 61), (22, 62), (21, 31), (19, 55), (20, 23), (52, 55), (13, 31), (45, 63), (49, 61), (14, 62), (41, 47), (52, 62), (28, 31), (5, 23), (6, 46), (29, 63), (48, 60), (54, 63), (1, 7), (25, 61), (22, 55), (20, 53), (6, 23), (30, 63), (38, 55), (19, 31), (28, 62), (11, 31), (21, 55), (24, 60), (50, 62), (26, 31), (17, 53), (14, 47), (5, 15)]
def r1sG : List Nat := [0xb, 0x2d, 0x34, 0x33, 0x5, 0x1d, 0x31, 0x3b, 0x6, 0x26, 0x1c, 0x2b, 0x36, 0x1e, 0x15, 0x13, 0x1d, 0x1e, 0x39, 0x34, 0xe, 0x23, 0x15, 0x38, 0x1b, 0x26, 0x16, 0x36, 0x25, 0xd, 0x3a, 0x3, 0x25, 0xe, 0x2d, 0x26, 0x1a, 0xe, 0x1, 0x29, 0x18, 0x38, 0x3, 0xd, 0x34, 0x12, 0x3a, 0x6, 0xb, 0x2b, 0x5, 0x25, 0xe, 0x14, 0x32, 0x26, 0x23, 0x2d, 0x6, 0x1c, 0x9, 0x21, 0x10, 0x30, 0x3a, 0x23, 0xd, 0x38, 0x3, 0x25, 0x11, 0x6, 0x30, 0x15, 0xb, 0x33, 0x14, 0x12, 0x32, 0x21, 0x2b, 0x5, 0x9, 0x3, 0x1b, 0x25, 0x23, 0x16, 0x21, 0x26, 0xe, 0x5, 0x38, 0x29, 0x16, 0x15, 0x13, 0x14, 0x34, 0xd, 0x2d, 0x31, 0xe, 0x29, 0x34, 0x1c, 0x5, 0x6, 0x1d, 0x30, 0x36, 0x1, 0x19, 0x16, 0x14, 0x6, 0x1e, 0x26, 0x13, 0x1c, 0xb, 0x15, 0x18, 0x32, 0x1a, 0x11, 0xe, 0x5]
def r2sG : List Nat := [0xf, 0x2f, 0x3c, 0x37, 0x7, 0x3d, 0x35, 0x3f, 0x7, 0x27, 0x3c, 0x2f, 0x3e, 0x1f, 0x35, 0x17, 0x1f, 0x3e, 0x3d, 0x35, 0x2e, 0x27, 0x17, 0x3c, 0x1f, 0x2e, 0x17, 0x37, 0x35, 0xf, 0x3e, 0x7, 0x27, 0xf, 0x3d, 0x22, 0xa, 0xc, 0x0, 0x28, 0x8, 0x28, 0x2, 0xc, 0x24, 0x2, 0x2a, 0x4, 0xa, 0x2a, 0x4, 0x24, 0xa, 0x4, 0x22, 0x24, 0x22, 0x2c, 0x2, 0xc, 0x8, 0x20, 0x0, 0x20, 0x3f, 0x37, 0x3d, 0x3e, 0xf, 0x2f, 0x17, 0x27, 0x35, 0x3d, 0x2f, 0x3f, 0x3c, 0x17, 0x37, 0x35, 0x3f, 0x27, 0xf, 0x17, 0x3f, 0x37, 0x2f, 0x1f, 0x27, 0x3e, 0x1f, 0x35, 0x3d, 0x3d, 0x3e, 0x1f, 0x37, 0x17, 0x37, 0x1f, 0x3f, 0x3d, 0x3e, 0x2f, 0x3e, 0x1f, 0x17, 0x2e, 0x3f, 0x3c, 0x3f, 0x7, 0x3d, 0x37, 0x35, 0x17, 0x3f, 0x37, 0x1f, 0x3e, 0x1f, 0x37, 0x3c, 0x3e, 0x1f, 0x35, 0x2f, 0xf]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x30303000000, 0x50505000000]
def goalM : Nat := goal_620 &&& dom_620
def NN : Nat → Nat
  | 3 => 6
  | 4 => 34
  | 5 => 355
  | 6 => 1157
  | 7 => 1143
  | 8 => 212
  | 9 => 8
  | _ => 0
def HBW : Nat → Nat
  | 3 => 4
  | 4 => 6
  | 5 => 8
  | 6 => 11
  | 7 => 10
  | 8 => 9
  | 9 => 3
  | _ => 0
def HBM : Nat → Nat
  | 3 => 1
  | 4 => 15
  | 5 => 127
  | 6 => 511
  | 7 => 511
  | 8 => 63
  | 9 => 3
  | _ => 0
def HBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xa2
  | 4, 0 => 0x1c02ac0025800a614352c30e
  | 5, 0 => 0x82e00140834a0685a021c1204440008021a02fd4a301260120210220012040c32df02b7340402b5b1200e2000142e0c02169b0295189308040c002491000a0400022004023c240a0e060606028902870828710a49041a042c02392c18080c0c0a0206022d1f0804200c040202020202020202041d0202150c0f060e0d0e0206
  | 6, 0 => 0x40380000483703c040067fe01001000010fec0200600003000000014fe5fb814014008030020400280002c014000070140200200b01400401002000000001f3802010029f2808024000073e3010f14040007860200200002c0701001a018010120060140501300a00806017010010009dcbb5766011c380870ae0c0f0080000c005014040039bc80007cdc42f0066de0a004006004029b4b5b010001aa80202c0180b00c03000000026000d3c0600202c0400400a0040101600c004d04010080040519e80c00c0100402c00c0b0240020100400400408405003002018cc40203065a0119480264e0100000a008058010020041100000664a0080002c06806003000646000030000100098b838004010050020100380600e0140018a80e000008020086220080630d020050123015da01807000018028010005cab256183c0340100b00e0000200300c0040200100656e020000045420114f80652aa040000a0080013ea770040292f806030000000040000100124900c06000243018028110064828ec0200801c00001004024008000040000001b0004460680200243e020031f7074020011ed008008021e70000280c00600c78c011e1014774040043b2028060023a2714040120200680500401470c011c101c0300100200400807004004008030080040000102837e0080100c00c0180f004000008dc9b5010010d99ab3420000a00433e67401012014000010020180080100002800801002008664020020005ccb68022ba008050080000780215b29e008040020040200100c008058000040044f4020000040200913701002801131004028081011fe010010020000280000c1f63d470802018068000df18e0000900c17e0285d8060042ac0100814e0080000a0040180709b01c0300109902c0304980411e0080108900c1bc2780409211c2280207e0180400607a008080020040ec040020000280100606205401007
  | 7, 0 => 0x181c00000013cb043c3f040c01004effbdecfad000060d80ee9c1ee8c16000040482a01802e7f9b01002e0c08e0400030300481800b710236d008320200802804018000702e0236b0100811002d9c1000b6508b6303002d6c1800006003470502e008100b00c0c339cac08010000480415006c44000730d008460280200309002fdbe6f508af105804ba410000220182603002012dfb6c12b641c0002600804b5ecd00006b1c12028020080001ab70180015010038200501e030300200606012ad4020400410008a94380080ea8ea10181002a9fa440200008020040301c0028903a839fc040501a9ec0099c0c98e5f020020080a91c22038040100290c1a000008fc028ec06072310002a12a2b00004068160103004229072190082e010060200a01201008000080c02806028027f4007c41c001e900808029dd02002000020180800060020020000a00806079d90102e0081e009c76f4046cc0006802000020002c0080a038026bdad0200869408010000580467402605770300203800008045d400020000080407818009730480257557010085553302002011314bc0203026048080092d000060200000804010020000c01806444060090b41c080083040c0a00802404020100602000000fd0380203002038f70f00a0100801000008043cc003ac0201808010040200202804028c931c02008bd0500400002020b300806008a90680a0081029c0a28c04010080a895020020088b1fc06008100487d1ec041e4440200a00824008021bc000180419c000986515c5501002134020003f0080202000008020000001802040060d4020100000804018310100a018000002b0c0060280e01800080020a40200808040000781c0102507c040280c00c0802010
  | 8, 0 => 0x70700c022b06b101622030083a0c0c0361a140416810140382c0a1c0380812058d80404030780e100b03814040e04820020204810060f0100820040580402010381804040000004
  | 9, 0 => 0x8ba
  | _, _ => 0
def HBAt (s i : Nat) := fld (HBD s (i / 512)) (HBW s) (i % 512)
def HVW : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 9
  | 6 => 11
  | 7 => 11
  | 8 => 8
  | 9 => 4
  | _ => 0
def HVM : Nat → Nat
  | 3 => 7
  | 4 => 39
  | 5 => 414
  | 6 => 1349
  | 7 => 1333
  | 8 => 247
  | 9 => 9
  | _ => 0
def HVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x184a99
  | 4, 0 => 0x4c658a11969534000001b7508003d420e88079c2e105208c6095df4470c5
  | 5, 0 => 0x38000013c60ac8fa700000003180034bf00085026b3e54800000f928e00051c1c00aab100032ab2158d6f2a3ac849c2243131480045c9d653322cd5069a15000006a53c3dc2139b8ad53360049aaaeb0015d046f7f40dce5d0040848079634e98f1189a000e9792c4d8c60c37ca00059c28f4005dcad8200778004adb3737866bc00568788e5780170000e10000971cb1118326b802320900000007eb0001dc2e0008076723d9d12041a780000000014aa28446a29f94a148be8b5700002bb1a00351fe0023c6c01209f8dd74e6564040006ad92060004428000002d800895fa6a24175952b6a3e368454df4285c83402052abb4d2cc3289a711d00244bc004aa78000ca83ede6eaa30b0005fa04545a143e91936001d0498a983f9e6600038b9000ca0215001477bb709600003d09ef50010c0131a48027d54894303c0f0ed12b0dd7cd580696a1336291e994163948614b5d09f304e5cab071d050a943345e489304165ed0933a725c648b31c2a9d804e89ad530989a0b59ea8a2692402fa0d5e1ed84232f3b3821cb44cd2d96105eb8a78a81aad94c7864c2cb07364300363f883382c34a1be1b3281c48a76516941004fdae358b8779a2b646490ba1e4a2350ab8b453618f99ed1763c21b296c02a226d
  | 6, 0 => 0x6564a0a99d38f89ad758d54f49a55296a2e80d873b0e84037148a8b5c28e0f3af68fad507040823a688a42c34b682159b4a25299452a006f30b609c0b19aa660f0202b671028c305b8194eb2a75bf1d0dd1363cccb8b31708dac31410ec0027d22cc7a0aa45d1087c37c3c5bd8ce6c8aa18db905e44996295767687d56b0470217d25a668640c8dec716529f0ac3c1012a013d97d66ac2c0f9df90b210c699b3e46b1aeb5c3b63a15122d192d9523bc388cf2d370684eeb95613ae7ea19230961476af01608366cc4dcf853130fe50dc1c09e3a4db1958a2e1d04968148874559e5341181a846c030d49233a37fe7d87a95a1984e579b5e20c0fd9ca7919e0a44688c3c2adc982d804286a2d9de25ec99e7a2e258279643927bb096069cb71c57c574071dc954c825f2c42a0159695126fd42c238dcebdcd13433a8c05ba191cca6dda8575fe9c20d9b807402a1fc76162c8c4480372e9b0c7315088275ad30d51cf10f53b44305e63913a828ca0c1263176a54fe98f3f6781c992d7ae4f635b8f2084058fc637d4424ae367530dbc6042c3b4da55d32c08a0b4243bc35029888bf61e8619b43fb6aa3145f0a052e7f1f8b3c65a44a0b09c55cb2e0326076ef718785a0ac255f446580ae109c1f517a508f21ce3c4f7cbb351740c293a14f89a6b9df20376ca846a26f190be23410c6745b91f3e0100648151c826ab12110eb506eb4e02540e6de1ab2d95621411b43e8aeb986c0b54eb188fcc695ac091b617340cd115a4154ed114389c764413437c295c81b107a718486c1663a41c41ede433f1bf161368ff2202fd2d1cc856591d829e5b62640bc115e024e2f9aa04c1a46bc4c630ae0198870a468dc8c18758ac08d36b41cbbd19a5e6fa126320b040abb91a3614af1fc4ba374fe5b1678881b2f954a3e904a8fd293008a8e2e410067982b5bf8ac9011c1e32173b8f69ba3126a6615ec0ca5a1121f69a63d317461370
  | 6, 1 => 0x1c616057ab2378d6000426348c40003bd36a941532270ba00079145554465842a40345780000083e2a4f6c838ac42dd300060f0e800000000efcd8af9474000471f00040009e0fd22c63000231036001bd000000001ea87444075c000005209110a19a0000f42c80086c65dce3d00009a00022a280000b2c5e73cddc2643858200119000426348d2a45000cd008a16000c69dc00700029c00102896ff4c58313d6178bb800690d6400054000fe95f00049e5740000039e2e40289f628000001d9540e9d1e8007540008e132742000000005f6f38003951b6ecc3bbe68805fc3c800376b24c9a734790dcbd3cd6865d59f0000d6bf51600039a8300012740e7fcc400000051a0242f000cc45d0000004887e1d40005508a00074a000000da812988c38000010a0db800000000d38f800020637800286bd06305b56a000fc0002de000414035b4d34431592da5ac002bf0009f8f88bc2a4e2a3c83958cb9da3167038a3d4e800082000a81fe70088ccca1100053970151718e0d269720000010692a366d2d8b97c000c194f9630001a88510d5027cc00248050000000000f418a2ac7e00060df2466080000e28630000018c800863111a080018200062000000000ce29c384001c42e9820f84872040004840000001e001dc9dd1ca000000000e0e099c373764001669af5a7030eab09824e19f5a0a5f80011780005cf503ac418ce0000006080309d0a8001e60023aa58302aa40012400106928ae3114001670b6000a28000001f4000510384441281a20b73a000000005fc210000de28ef78c54354f08403739b05e000000000ce0019bbc5294a20d48006ec2501a8dd000e64003f0534000074776403b48fc1d3a2c157683b00078cca3fe680e34004190322e151c3b78e8a4aa80000008db6ad13eed25e922868b12997800492001e8bdb364d30e528d122002408c7762c58840726c45ec803ca6d4892292921ac93998105
  | 6, 2 => 0x1563710009843eb4700000061800044138002394ceeec47808494741dd0fe300000000001a0aee07991438894000007e8049f10006660013900d22714181c0252cbdd6b9b95aa12c062c04ac536151ef0ff0f15e8046045c4002e80000001f3944561183f3987ce3d8000006ead80003d672c0016941713689a3d89a000a4d7d1c322a00120c4e0004c500b3250efb83c21220ec840044f6fd10c000006b7084000ef5a8f247226a62232dab88512517132000000ba8c4a5955610c7094c1f60000019f85d0e5298b469cb289700023c4f9af91b000e14180d13a43c121b2a00090845c34016000f412b752001c494b7e6000002e235672423af1000fb00000038c240f64420003dc5500043c684819448f0fdda7941000170879965d912499b246e448d63bf835aea05186167a2594328c0da001fe2de64ac71e047304e704000002fc55a051200780543b14946ad99d5a7d2300015c9b48d50cdec80087a1980045a1d4050001ee8a6975d1447000f097aa024805e0b03e3498ad9e9b1d00005800125602db993aaf33c0009bbf2508d08000106c60000025c164000004003b004c50b1e000df0000427de0dc6980081c2cc0eadd0003e4cc1fa3084fc9d81e
  | 7, 0 => 0x67e148e2c110bc0f23700077e8e0000b72b241c8dbf85447ac3d3ed27cfb97e1c10003a0b9b36744e1dbdb914f0a85a7a437bc3b5303d81b46e90d8103fd07df1c2c004ed8941b806a6ede718626ce7c37af96824c85504468c971e246c8041857fa2113aa94c642d4648413814e0a8a08c29bd52b190ed2941e8c2452b7a6960d193c6d622cf5368962c10a57101e058cc91714d356bdc1581c1e25018724d074d45e9175100822171774562bda124b59b168d4263534da61207389888c1ba192bc268e140d324ecc6a8dd28c341e4914748e8c240980b2ab9c83ff522d7d5786a88c609504091d62accd37513d1c13f8e351aa2d2247184e05c499a24b0d999d2cc1fa978d3b503da8355b9ce702464d7a47268d80eb184647189671513609098103f294105f41933aaf2e0c2e75250551605b69a9a9be057048e38ad29c576d5005b1a58a790a3ae15babc13ba5d83d1158e3b88a2e4e1f8117105115e21720c6d8cd878506555c942b57c7758544d37d17540bcd846a008794861e8591b3c608ef7596a403b82fdd80c73ce385a38681be9d807199166198fb2ca01ef588807c3162b0053861a24f10207e8aed3889b2f07aa4c0c1765142a5cd3fb2ba75c669a40c69c4a11305130394286731cefa1b8956d8d5e2d957494a113d1d1253155a408436eef592b78546228d48705fb1dc48a725d8c18908fe21432df5a2924a3947b09043eca0778e76946956c8d757f1a822a966b0a64568ee2dccf16a82554e70c7b8ca2861ecc6908322605cda3e15ce59072a872e814fea1180aff4431a636b0d4c3969626e3cd1c6b84cb81743641a66d0e4a01630ac48691d01a26c063df2ce7d016c540a0b49e03a8498e54b326708c3190584a3c674cef9fc7ea3ec8fbda5cc540440050f21b5091047aa4dd1135a32a3a9548290369956c45953e4b55c32a50d0007c2391e66b1d38f9418bbd891183cac20a93711a429803422
  | 7, 1 => 0x6001908003b3149758008d27c0812d13ea5fe200492e06f01c3b76e071c74baa000f888719e8ac1300033b1624e800000000b94428002da000e4000001069473408cf0d93caf8412f643a000050230000003100001cbe00010204b8334341ac000c2000d85e3800438cc40000000000169a7d68857dfc8007c2fc85ab49064c5480a52000e148d1788240ec00000174000fc8005fc001ce8dc00073c7302228a951d63fa46e67e1da331040010192733ab6c45a98150001f520212804d564194d01003b383000b062f9157650e4000a70543fcf100025d1be1d0000002f5dc8ce474f9d6d32631ea40001ee6480003e80003e3040c80082e3d54f2f23c04d5181ef6ecbd4b59616b8fd90e87500000181899062558e043474ac752da6644a001ea0006de001c48001410e1e1bc84f81809eac646a0000045017c1fc0040c774b40ec12c0002ec6635d54c00139800708d5976c4200000438b006f20009c3f3106001e2a88738e001741075a1918f44355a9190aa6e11ea6cadc20298000001b923c2e0d5000180000f9000206000000007fc2716fba17403b0a5a2a000939b108956c65c0000000016171990028b5947a5a144002182f6556000dfbf47b898595b338971600000075e000001cb4be0020a2ea164000978b9000878c1aba1c8b250c0e2620000913cf8265b12844863ebd0be9a11f4c6cfd000216d8c98c41000c30003012d05500016f16c1a40041c0407288480066edcc0005a5d2d49c136a1f87840045e000730364757840580026c000001c64042c64000ac740000003babd0009add8c21752000003453fe45963800616e34210f23f0000000075646c9cc31900114d1222603a000862dc06c0000004d13ece10000065cd94000438888f5bf2e4580734000000ba2f19800076a7b1fe00071719827b7d000524000008ca93c9f80061a7408e0c85f4311aabbc548ad219be531276c000000004ae19353
  | 7, 2 => 0xd70000010580029735acb12c8b42f8001da000000660f4c28686001e644a06048db71f766a4cd8b8000dc829e80008d04800020f40e000471e86d6ead6f17e000dd13ac31776e79820000000000000003457000164628c15618cf450000e329d462048ce3ec6dab5dac887000001f33d1668000000006e40212b85c0be628e93e95e6a1de50a42f4001fb9d48e6c581f17975c5c482aee11a53d78a3c0007cc0041d59ec81c50006bc001ada53854ace17c3e00118e0197440c7c630ac2276f4c000a38c09a5ca00065230c00000000ac0000002720010a0004409906b00019200227a74042000ac472000360f508105e7ed1f800000fc60d8006fee98ef0003400000000000054e00b390006012897b18a91425c3c047171b43e4000b103280089279a0544e0008ecd9a13492905eb8564f6ae400124590249b3b990c49540247688e00050b2222436488a5622efc1ed8e0328ddc580004900016a2340008b46f43d817094b133e0e4bed83c06254000d89650005053f055782989f7851000000002b580e9bc138f01a903d5534c3885c917996596001138000000006d8000a6098b500009c02546126
  | 8, 0 => 0x750c76253902004f45423c19c9b4007dcd3316a3512f4667652aae44c8a2007103c1a5bd4d52d0ac9b28083f8390668200590097b0a464d230d3d46ccba10034af9f7a00b714ce60c600b8a81e06c21500000a68000092008700a93e006db9484e072cc50bcf005d810f8650b200cc3a77bb2ba057554b545679004a627c2000b5739578b14cca7b2e3222ab74618f007e5c8e5a001d845317230098b68c11940000186e2600106f21b38a72002901120d9e40272d5b0000c7bc371a1f93894300418d1b3d00c436d15838be99a7059a006a478b63c37f691370880931350000a696001c3b0000800e49bfad9c859dc0246baa04ba915f5e
  | 9, 0 => 0x347065128
  | _, _ => 0
def HVAt (s i : Nat) := fld (HVD s (i / 512)) (HVW s) (i % 512)
def HAt (s h : Nat) := probeIndex (HBAt s) (HVAt s) (HBM s) (HVM s) h
def SW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 58
  | 6 => 67
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1ecd7131bd9208037b2402c6f97b200decc6481a70e83a3
  | 4, 0 => 0x8c3d9b29147b359223d44d9d0a83a47fbd9ae2348b3ecf84d472b5d203a472b19204d477b590e4d472b655e9047da60e83a47b1fca84743f954a84d47b2f5203a47daf5203a472af4742645ea40741247fbd9328047fbd9321643f9345e1245f2712c3a47cbd9ae9943f9509a0548c3954c9147da59024d48cbd9b29047fbd98c9947b2f5204447b39100544729fc742f45ea40743647d9fca83a48b3ed024d4792f5204d43f95074124
  | 5, 0 => 0x3ed325c2685d400e53f998b84d5003d9ca7f2a135400f67235cb8235003edac832a135400fb729fca84d5003955099380f5400e56b254a84d5003952c842b0e9401162a1345212500395b296481354011672b21204d5003953a742a135400fb6ca58a83a500429ca7f2a135400e53f9509a3a500395a65c1d08d400fb6ca3ca84d5003ed067f2a135400fb419509a00500359065426849400e53f9509a125003957c3a17891400d64c8e85c12500395ac991d0bd401167b20ca8475003957c8b2a0e9400f65f2588e2f500394b83a1185d4011641954a84d500459f2e541935400f66b244b84d500395b27f2a0e9400e559a58a84d5003edac912e135400e5419509a2a5003652c541d049400833f9509a1250039574962a0e9400832a1342400500459ca903e135400d64c9709a095003d9c8d74c8b9400fb5f15074245003edac992a0e9400fb66264a84d5003d97c8f2a135400d6489709a125003bd327f2e135400f97b2f92c4d50039550662e135400e56b2289a2f500395b0962a0e9400e55b9d0a83a500395a6991d0b94010b5f224a83a5002f8a83a12049400e55f1fca83a500459f65c268a5400d64c9345a1250035932541d049400f972af5323a50039506542685d401014c9fcb24d500395323a1705d400e54320ca84d500459ca90390e9400fb6b20cb84d500459ecbe480e9401167daf9203a5003d9ac8a2a135400e54e9d0a83a500395b29047935400992e0e82e125003d9c89940171400e55a9fca84d5003edac8a2a135400e55a20ca84d500395ac912a135400e56b2449a3d500459cabe1d099400f66b1708e235003957c932a0e940116419345e125003d92c742a11d400e53f970a83a5003d9c8d74c951400e55f28d224d5003ed067f2e135400fb419709a00500001cabd480e9000fb6ca612c4d500395225c2685d400e568a58a84d5003d9c8992e059400e55f258ba3a5003590e5c26849400e569a64a83a5003ed9a962a135400ef54264b84d58b2f914542680d80117729509a29500459065426815400e55f259203a5003952c4d17855400e54b9709a29500395324d1685d400e54c95074175003f9ca832a135400fb5f23ca83a500405ac992c8e9400e56c9509a225003edac992e0e9400fb66264b84d500459eccf4c971400e54c1d0a83a500395ac991d0b9400e554a58cc5c5003d9ac99238b9400e54d258a83a5003d9caa94b15140000729fc9a2f4003d9cad74b151400e56b1709a285003fdecbd2688d4010972a0ca84d500395b2541d091400e56b21c9a3d500359325c1d049400fb4b1509a155003d97c962a125400f66ca58a847500465fef66ca65400e56ca3ca84d500395327f1d0b9401167b3950054500394fe542691d400d94b154a84d5003ed7c9630935400e554a58a83a5003d97c962a129400f972b652c4d5003957a90268e9400e56ba58a83a500395ac912c135400e5451509a175003edbcd64c935400be4da58a83a500459ca822a0e9400e550a64b84d500459ec903b135400993f97074125003957c5426889400fb6b228b84d500395ac701e88d400e569258a84d500315324d17049400007d9fca84d400258a84d0a849400e53f9c0a84d500459ca802a0e9400e54b17ca83a500395107f2a135400e55ea58742f500459cad9480e9400f65f1508e24500395227f2e135400f66b264a8475003fdecbd4c911400003f9509a1240035932552a135400962a13468125003957c90478e9400e552a58a83a5003589a2e118494011672950742950046e2cfb4193540116419709a05500459ec902687d400e56ca1cae4d500459ecd9488f5400f64c9708e17500395ac832a0e9400fb5ea58a83a500395ac99318e9400fb5f2612c3a500395324d1704d400e55f2f5203a5003952c3a1787d400e54b0e8682f500395b27f268bd400e554264742e500395ac872c1354009b4c9d0b83a5003652c4d17849401167d9f4a84d500264b84d09849400e5419fca83a500394fe682a1354011a8b3ed064d50039506541d001400bd4b150741250035932701e849400e55f291224d5003ed7c96308e9400a84c97074125003edf0832a135400e54b188a83a500459e8e541951400e56b244b83a5003ed2c541d07d400e56b1709a255003ed2c541d0d1400e5489ecb84d5003edb27f2a1354011672aaccc3d5003652c5426815400e5268b846175004317c892a135400be4b1508e065003959a962a135400e55f1fc9a2f5003d9c8c64c971400d64c9345e12500395ac991d0b5400f74c9fcb84d500395b254268a94005c2688c2e125003fde4bd4c935400e55f23ca83a500258a83a0f849400e56b238a84d500258a83a1a049400d93f9509a125002f92c552a0e9400f972af92c3a5004058a992c935400e54c9709a14500459ca831d0bd400e54c9c07a17500459ca7e2a0e9400ef6b1709a23500394a84d120554010e5c258a83a5003652c5423049400fb5f1fca84d500395c4742a0e9400f97b2f5324d500359325426815400f64c9fcb847500395ac802a135400e56aa58a83a50039572962a0e9401167b35d225c500395ac8a2a0e9400e56cb59204d5
  | 5, 1 => 0xe55f258c03a500395ac872e0e9401167b2f920445002f8fe5426849401167d9f4b84d500405ac592688d400ef70b59324d500395b2b12a10d400e53f9e8a84d500459ca9041935401167da0ca83a5002649a2e0b849400fb7c20cb84d500395ac54268a5400e54c9345e175003952c54288e9400e554a58e054500459ca9026855400fb5d258a83a5003edc2d64c935400d64c9708e0650045906541d049400e53f9509a295001fcb85426849400e56cab52c54500394a84d14801400be4b0e85e125003d97c9648135400e56c9345e24572af92c542680d800fb4c9509a17500395b2d642935400e54b204a84d5003952c752a0e9400f65ea58a8475003d950992e11d401167b35d14545003fdcad74c8e9400e55ea65203a5003952c741d0bd4011672b09224d5003fdcabd1d08d400e562a64742e5002f92c541d015400e54b1507415500264a84d0b84940116729f4a84d5003fdcac64c935400e5419709a13500395327f380f5400fb6c9509a24500359325c26815400f872a0ca84d5003d1cad94b151400c54c9707412500359324d17049400e563a58a83a50039564962a0e940116792f9204d500394a83a1207d400fb6b244a84d500405ca7f2a135400e52a0e86824500459ca903b0e940000729fca83a40042db2892a135400fb4b1d0a83a5003957a9026911400f64b1508e1f500364a84d12049400e56b0e85c23500459ca4d178a5401167da0cb83a500459caa6488f5400e5659fca84d5003958a912e135400993f9345c125003fdecbd4c8e9400e56b20c9a2f500459ecd948135400ef4c9709a17500358b83a11849401167db65204d500258e8541d049400e55f240743950046202f66ca654011672b649a2650045a147a2a135400e55da58a83a500405ecd64c8f5400e56ca58742f50039578962a0e94011672a40741f500395325c1d04d400e5419fc9a2f500459f654268a54011672a407434500395064d17801401014c9649a175
  | 6, 0 => 0x395ac99268e85cc00743957c992e0e9800e56bb59325426b00202e54c9709a17600459cad92a13452c0072af9325c1d009800e56b265145c1d30017c992a0e82400600001ca992e0e82ea0072b597c5c1d08d800e56b2649a2e0930022ce55aa64a44d600395ac5c2c93446c008b3d914542687d800e55f258e8541d3001d4e55f264a84d6002f9327f2e13424c0072b65325c268f98011672a449a3d0fb0022cff7b2649a1f6003953276380f400c0000459ca83268bd400d64c970b04d093001ac992e1347412600459ec5c2388c3ec0072b6562992e10d8011680af532591d30017c962e1507412600395b2962a13474c0072a64fe7a2e135800e5723652c5426b0022d014c9d8b23a600395ac992e1342cc008b3ed7a992e0e9800e56cb59323a17300218e45f264b84d600459cad54c95074c0072b2d325c2685d800e56c970a84d123001cac54c934882e600395b2962a13424c0072b59325c268a5800fe5f264b84d033001ecbe451509a00600459cad44c97074c008b2f8b84d11825800e56b264b83a1b30022cd94c9708e06600459f6d94b1509ac0072aa5329638171800e55f258a83a193000011672af9203a5003957c962a0e872c008b3d97a99238b9800e55f2449a3d0030022ce54ca0c742e600459ec993b11c5cc0072a64fe5c268b9800f65f1708e230030022ce5419509a476004597c992e1280cc008b3957c922d1358000072b59145426a801b2d64c9707412600459cabe4c98074c008b359324d170498011672b657c9026b001ca9f4ca58b84d600459de992e0e83ec0072b656e962a135800e55f198b84d1230022ce56b2649a2f600315325c2691024c0000395ac872e135400f672af8a84d123001fcf65f264b83a600395ac99331709ac0072b65067f2a135800ea72af9323a173001ece56b264a84d600395b2832a13400c008b3d9cac64c971800e56ca64742e003001ca963a170a83a6003edcad64c9509ac008b3952c541d07d8011672a58a83a1a3001cabe4b150983a600459f6be4c99474c0075b917c992e0e9801164ca0cb83a093001ca993f9709a29600459cad93f9509ac0072b6562962a1358011672a64742e0ab0022c832e134240f600395b2ad4ca58b8c0086b957c991d0b9800e54c9709a290030022cf65f264b8486000022cfb419509aa0072b59325c1d0cd801166ca58a84d0930022ce55f1509a29600459865c2688c24c0077af9325c1d0018011672a44fa5c26b0022ce5419c0a84d6003a97c992e0e824c00883957c992e135800f6722f4b84d11b001cad657264b84d600459cabe4615074c008b3957c5c1d095800d94c9707412003001cad96b244b84d60039532701e87c00c008b39510832a1358011672b5d32701eb0022cf472b65322e6003957c54268e848c007b395325c2685d801164c97074150930021abe4c970741260045a02992c8e83ec0072b593254268e98011680a64b23a1a30022cfb4c970741f600459cac64c97074c008b3d97c912e111800ef6ca652c5c26b0022cfb4c9707434600459f6ba4c95074c0079395ac992e135800fe5f264b83a093001cae16b264b83a600395acbe4c8e85cc007b2f92c542691d800f65ea652c5c23b0022ce52e0e8461e600459cabd380f446c008b3d956992e11d800e56ca58a84d123001cad64c9509a1260039540992e13400c008b39522832e135801166ca64b84d02b0022cf66ba65145c600459f6d64c9509ac00004590654268494010172b59325826b0022cbe4c8e85e12600459cacd4c9709ac007d36532962e135801167b2648e2e0fb00202e55f258a83a6004057c992c8e800c008b3953263268d1a2ce55f264a84d01b801cad96b2649a2d6003ed7c992e0e800c0072b65ac992a0e9800d65f264b83a093001cac84c9707400600459b299268b824c008b3957c8e2a0e9800e56ca44b84d003001ca992e1609a17600395325c268e82ec0072a652c5c1d055800e56caf92c541d30022cf65f238a8476003957c964495074c008b3fdecbe2688d8000072b59325c1d28022ce52e1509a29600459ca993e9709ac008b395325c269058011672a44b84d0ab0022cfb6ca44a84d6003957c833f9509ac00003d9ac992e11d400e53b198b84d003001cabe419509a00600395325c2685c24c0080b6532962c935800f65f2648e2e0030022cf65ea64a84760045a02c84c9649ac005f2652c3a17049801167b2f9144d17b001ca993f9709a3d6003d1cad94ca58b8c008b359325426849800f65f264b84d0230022ce56c8e85c23600395ac832e1509ac008b3d1cac84c971800e56ca649a2e1230017ca44c9709a12600395ac992e0e85cc0072b65325c1d05d800ea72af932541d3001cac74ca58b83a600425cad94c9709ac0072b65324d16801800e562a64e05c26b001ecbe4b244b84d600395b2992a0e800c0072a64b83a1207d8011672af9204d1d3001cad65f244b84d600459debe2e0e846c0080b95327f2e135800e54c9707434123001debe4c9709a24600001ca993f97074a0085b6532892e1358011672a649a2d0ab001cae45ea64e03d6004597c992a0e80ac008b39532541d0558010d72af932541d3001f6f86ca64a84d600459cad9419345ec00003958a99268b9400f6722f5325c22300000e54b1509a15500459b25c1d08c24c008b395325c26869800e55f2752c5426b001ec994b1708e1f600459ca701e88c3ec006ca64b84d12049800fe72af932541d30022c993c9709a12600459ca992e13442c007b3917a99268b9800ef72b59325c26b0017c96381509a12600395b2962e15074c008b2f9225c1d0d9800e56b1709a4711b001cabe4b1509a06600395067f2e1509ac0072a652c741d0b98011672a0cd05426b001deed5ea64b84d600459e8e56ca64a8c0072a0cb85426801800e565a64fe5c26b0022ce55ea64c63a6002f932962e13412c008b3953276318e9800f679af5325c23b001cad668a64b84d6
  | 6, 1 => 0x3b1cabe4b1509ac008b3d97a912e135800e56b265065c1d3001f6be4b1509a3a600459ec913b1709ac0072b5932682e135800be4b198b84d093001ecbe4b1509a126003957c99268b82ec008b395aa5c1d08d800e56cb592c5426b0022ce54c9e0b84d600459b299380f424c007f3d9b2992e1358011672a81325c1d3001cad94ca58ce5c600459caaa4c97074c008b3d9ac992e11d801167db35325c26b0022cef4ca0cb84d6003957a994b0e85cc008b3957cac2e1118011672aad323a173001cad64c9709a106003f5cad64c9709ac0072b652c54269318011672a64b84d1fb00202f66b264b84d6003957aa44c9709ac0075395325c1d07d800008b394a84d14a801cae45ea64a83a6004597a992e13412c0072a913c992e135801164c9d8b84d04b001cad94c9509a176002f9325c2685c24c008b2f9324717019800e562a64b84d093001fee55f2652c3a6002f9325c268f824c0077b65325c268018011672b65225c1d3001ca99419fcb83a600405b2d64c9649ac0072b5932702e0e9800e54ca0cb83a003001ec993b1708e006003d9cad62e13446c005f258a84d1d049800bd4ca58b83a0930022cef4c9709a1560045956992e0e824c0086bbd7c992e135800e5712f92c541d30022d085f264b447600459f6bd4c95074c007db65ac992e1358011672b64b84d12b0022cfb5f238b84d600459ca763317074c0072a58e8662e135800fe72a64b83a0fb001cad94b1fca84d600459ca992e13430c0072b653296380f58000072b59065426a801e8e56cb59325c600459cabe4195074c007b3952c742a135800fe72a64b83a1a3001cabe3f970a84d600001cad64c8e85ca0072b0cb84d11801800f66b32d325c26b001ac992e1509a12600459ca992e13456c006b264b84d1e849800e55ea58e05426b0022ce54b1509a15600459323a1707c24c00803917c992e0e9801164c8e8682e093001fcd94c9709a126003955099381709ac008b395323a1787d8011680a65065926b001cabe4b15074366003957c914797074c0072a64b84d1705d8011672a64743417b001ca992e0e82a00600459e8e54ca0cb8c0072af92c54230e9801167db95065c26b00202d64c9709a12600459b299268bc24c008b395b2991d0b5801167b244b84d0fb001cad665a649a2e600001ac992e0e824a0077b597c992e1358011689b2d325c26b00202e56ca58a84d600395ac5c2c13446c0072b58b84d1d08d8000072b652c541d280202d94c9649a00600395aed64c9345cc008b3952273268f5800e55f258cc4d1eb001f6d94c9709a006002f9323a1704800c008b2f532541d0498000072a0cfe5426a801ca963a1509a3a600459cad9471509ac008b4053259268558011372b59325c1d30022cfb5f264c23a600395c2d94c95c9ac0072a64b84d2206d8000072a0ca84d002801cabe4c8e85e00600395ac5c2688c24c0072b652c892a135801167da64b84d0ab001cad967264b84d600459cab5419509ac0072af9325c1d0318010c5f265125c26b001ca994b0e85c1f6002f932962e11c0cc008b3d1ca992e055800ea72af9324d173001ca994b0e8682e600395b2993f9345cc007f39590992e135800e563315325c26b001cabe4b1709a2c60039548992e1343ec007b2f9225c26801800e55f2dd32531d30022ce541970a83a600395b2cb4b1509ac008b264b84d0f825800d76b264b84d093001b2994b1345c1260044db2c94c9709ac008b3d97c912d1358011672b55323a173001ac992e134240b6004599099268b824c0072b65ac5c1d08d800e55f264a84d0bb0022ce56b1345c23600459cac24c97074c0072b59325c268cd800e56ca64b84d153001ec992e11c3e00600459f6be4517074c008b3d9ae992e11d800e55f2651e5c1d300000e56b244b84d5002652c5c1d07c24c008b3d97a8a2a135800ff72af5324d1d3001cabe4c9c07a24600395ac99471709ac008b3ed32541d07d800ea5f264b84d09300202d65f264b24d6002652c5c1d0d024c008b3957c8c2a135801167da64a83a1a300224f65f264b847600365327f2e13424c008b2fd325c1d049800fb6b2f9325c26b001cae16b264b04d600459ded92e13446c008b3957a91268f58011672a44ec4d1eb0022cff7b264ec4d600459cad24c9709ac008b3d97a5c2388d800e54b1c0a84d0fb0022cd94c9509a056002f9325c2682400c0072b15325c2c935800f672b59325c2230022cd62e1344612600359325c268481ac008b2f93254238198011672b35325426b001fce56ca64a84d600395bed96b2649ac007b395ac99268b9800ea72af8b83a11b00218e55f258a84d600395a2ce4c9709ac007daf932541d001801165f264b84d2430022ce568a64b83a6003b1cabe4b15074c0072b64b83a118018000072af8a83a12280202e56b264a84d600459ca991d0b83ac0080b95ac99268f58000072b59324d16a80000e56b264a83a50039532792e13400c008b395b28a2a0e9801167297074230ab001f0e55f264b83a600435cabe2e0e846c008b3d97c99238b58011672a64b8501d30022ce54c9f8b83a600395325c268902ac0072b657c5426891801164c950741f093001dce55ea64b84d600001ecbe4b1508ea008b264a83a1a049801167eb2d325c26b0022cef5ea64b83a6003f9cabe2e0e846c008b3bd32762e0e9800ef4ca58e85c26b0022cbe4c954a83a600459fee56ca6474c008b395b296268bd800e54c970a84d0bb001ecd64c9709a12600001cad34c97074a0072a64b84d1e85d800e56b265005c26b0022cf972af9323a600395aa994b17074c0072b652c662e1358011680b64b24d11b001ece56ca58a84d600459caa74c97074c008b2f8742e11849800c34c9709a1200300208e55f258a84d600459325c1d07424c0072af9327f268b9800fb72b652c5426b0022cef4c9709a1e600459cad64c9c07ac008b3d1cad92e08d800e56b32d325426b001cabe4c9709a3c6
  | 6, 2 => 0x45a02d94c96474c008b39532701e855801165f244b84d0330021ae55f264e03d6003a9ca993b1709ac0077af532962e1358011677aad325c26b0022cfb6ca64b83a600459ece56ba645cc007fb95b2994b1358011680b95065426b0022ce56b244b84d600459fee5642649ac0000459ca832a0e940000729fcb85426a801cae46ba64b83a60045dca992e13452c00003957c961d0bd401164c9708e1f033001fcf65f264b844600365ac99268b824c008b405cac24c9358010b722f9325c1d3001cad96b2649a2f600459cabe471345ec0072b59325c2c8e98011672b65323a173001cad95f2589a2f600459d8e56ba64b8c008b3d97c912e0e9800e5722f4b83a11b001cad62e1345c23600459ecd94c91c5cc007f39532832e135800e56c9709a230bb001cabe4c9709a13600401c8d94c9709ac0072aad325c1d001801167b35d325c0930022cfb5f244b83a600459cad14c9509ac008b3d97c5c26895800e56ca451e5c26b0022ce565a0ca84d600459cabe5817088c0072b918c992e135800e55f2f52c541d3001cad64c9a0a84d6004593283268b824c0072b597c99380f58011672af9325d1d3001cad94c9709a22600001ded64c9709aa008b3957c541d091800e54c8e85c1f0030017c992e11c0c00600459cad74c8e85cc0072a64743417001800e55f258a8471d3001cabd4c950983a600459cad64c9345ac008b395ac992a0e9801166ca64b83a093001cabe4ca58c63a600459ca992e1348ac008b3ed9a992a135800e55f291325c1d3001fce54c9709a15600459ecbe4b1508ec008b2f9325c1d025800d94c9345c120030022ce55e8e85c236003d9caa94ca58b8c0072b65324d17801801164c9345c15093001e4e562a64b84d600459cabe4ca4074c0080bd97c962a1358011672a649a2f0ab001ece56ba652c5c600264b83a0f84800c008b3958c99268b9801166ba64b83a093001325c1d0d024006003edf0be4c97074c0084b9532832e135801165f244b83a09300000e54c9509a17500459cad9489609ac00003ed7c962a0e9400e56cadd325326b001cad94c9707424600459fee55f0e846c0072b5932702c135800f65f259125426b0022ce54c9e4b83a6003a9ca992e1343ec0072b5932872e135800fb6cb59325426b001cabe4b1c0a83a6003bd32962e1343ec008b3ed7c8e2a1358000080b59325926a8022cbd2e0e846126002f93296380f424c007db657c962a135800007db59325c26a801ecd94ca58b847600459f6d9451709ac008b395b2701e88d800e56ca651e5c26b001cabd4b170a83a600459cabe450e85ec0072a64b84d2205d8011663264b84d0930022cf672a65005c600405cac54c9709ac0072a64fe5c2691d800e55f264b83a023001c2d64c9709a126003597c99268b824c0072b21324d170018000072b15325c1d2801caa94ca58b83a6003d97c994b17094c0072a652c4d170558011661a64b83a093001cad65f2649a2f600459ca83331709ac008b3d9ca832a1358000072b59324d172801ece45ea64b83a6003f97c992e0e86cc0072b5d32962e0e9800f672af92c4d17b001ca99451709a17600395ac99361709ac008b3edca832a135800e55f1709a230bb001cabe4b244b83a6004597c991d0b424c008b3d9cad74c951800e55f258a83a0fb0017c9b4ca58b83a600459ca994117074c0072af8b84d1f08d8011672a64e25c1d3001cabe4b15074346000017c962a0e824a0072af92c54218e9800e55f264b84d113001f6d94c9509a00600459ca832e0e866c0072b55325c1d001800d96b264a84d09300190992e1342400600395a4994b1709ac008b2f91c5426849801165f228a84d03300000e56c9509a245002652c5c2685424c006caf92c5426849801167da64a84d0ab0022cf65f264a8496003f9ecbe4c9509ac0072b917a991d0b9800e54ca58e8701eb00000d64c9709a12500459cad6451509ac007c395b2992e135800e54c9fce05c26b0022cf66ca64a84760041dc8be4c9709ac0072b65324d1705d8011672af9204d223001cad62e1347a23600459ca994017074c008b394742e1187d801165f1708e230330022cf672a64b81660039586994b17074c0087bbd7c992e13580116728e8682e11b001cabe4b194a83a6003f9cad92e13446c008b36532552a135801167daf9326126b0022d0a72a0ca84d600459ca832a13474c008b39532701e8798011672b91065426b00000e54c9fc9a2e500459de992e1343ac008b3d97c992a129801167cb95b29926b0022cf65f228a83a6003957c96268e85ec008b3649a2e11849800e54c950741f0030022ce56ba64a83a60039532541d0d000c008b3950654268498010172b58b84d11b0022cfb5f228a83a600359325c268b824c0072af96c994b0e98011672af922541d300000e56b1707423500459cabe488f474c008b3fdecbe4c8e9800d94c9709a17093001d4e54c9d8b83a600459ecbe491708ec008b3d922732e1358010e72af92c541d3001ecbe4c9708e24600458b83a1187c24c007db597c992a1358000072a58e8541d2801cad74c9c0b84c60039556a84c97074c0072b59325c2683d801162e0e86823093001b2992a1342400600459cabe268f44ac0072af8742e11801800e54c970741d00300000993f9709a125003edecbe4b1509ac008b264a84d0a849800e54b170a83a0fb001ca962e15074346003f9e4be4c9709ac008b395b2832a0e9800e56c9fcb85426b001fce54c9d8b83a600395c2d64c9509ac0072b85ac99268f5800e56b32cb84d11b001b2962e1509a12600459cad94c98c74c008b395325c1d0a5800e56bb58b84d11b0022cbd4c8e85c1260045932761d0b824c005f1707423090018011672af5323a17b001ece562a64b84d6003e1cabe4c95074c00003fdcabd4c8e9400e55f258d0541d3001d4e55f1709a236003d9c8be4b1509ac0077b65ac992e135800d65f264a84d093000011672b65204d5
  | 6, 3 => 0x4597c962a0e824c008b39532541d0798011672b65325c03b001cad665a64b83a600395327f2e13424c008b3ed7c832a1358011672b64a84d123001cad76b264b83a600395b2994b0e85cc008b395065c2683d800e56ca58a84d23b0022cf64ca0cb847600459cac84c8e85cc0072af92c612a135801167b264b84a0fb001cabe4ca2cb83a60039532833f9345cc0072b057c962a0e98011650264b84d093001ecbe48a3cb84d6003953283268b800c0072b6548992e135801166ca64b84d04b001cabe4ea58a83a600459cad12e13446c0077a64b84d0f801800f2722f5325c26b001debe4ca58b83a600395b2993f97074c0072b8dac992e1358011672a44b83a0fb0022cef6ba64b84d6002f932701e84800c0072acd32962e1358011672a44b83a1a3001cade6b264a84d600459ecbe4897084c0072af92c541d0918011672b65329026b0022ce56c264742e6003d9b2992e11c00c0072a65065c268a9800d94ca58b83a0930022cbe4c9707405600459f6d94c95074c0072a652c701e87d800e56b228b85426b0022cc84c97074126003edf0d94c9709ac0072af4b84c1d08d801167b264b8470ab0022cd9489709a12600459cad62e0e846c004ca0cfe5c268498011677af4b84d11b0022ce54c9709a40600001f6d94b1509aa007d2f932962e0e9801167fb95b24d11b001ecbe4c970940060035932702e13424c004ca0cb84d09001800e54c9345c15003001cad94b1c0a84d600458ec662e13424c0072b59325c26819801165f20ca84d093001cad958a64b84c600001ac99268b824a008b2f9323a17049800e55f244b83a0030022ce5419a0b84d600459ca992e13874c008b361325c1d0498000072b59324d17a8022ce5419e8a84d600395c8c24c9709ac008b395b28a268bd801167b2f9324717b0022cfb5f244a83a600395b2992e13408c008b395323a1687d8011372b59324d173001cae06b264b84d600459ca991d0d05ac0000394b84d1185d400992e1342a1200300000e54b150741f500459cabd4515074c0080af932962c8e9800f672b59325c1d300000e54b15074345003d97c99479709ac007b3597c992e11d8000072b64fe5426a8022ce5471509a1f600459fef25f2649ac0072b652c912e135801166ca649a2d093001cabe4c9709a20600459b2992a0e824c008b39590912e135800e561a64b83a003001cabe4c8e85c24600459fee54c9d874c00003652c5426849400e55ea58cc5c26b001cad94b1509a43600459caab331709ac007b3957a962a1358011672af8c63a11b001cad64c9509a4760045a02f66ba64b8c0072b65ac4d1708d801136b264b84d093001fee55ea649a446003d9caa84c9709ac0072af9323a16801800e56c2652c5c1d3001ecbe4ca588e2e6003956e993a17074c008b39532701e875801167db65065c26b00216be4ca24b83a60045a14cb4c9709ac007dbe17c992a0e9801167b345325c26b0022cf672b5cb8236003957c8e2a13400c008b3950654268a5800be4c97074240930022c832e1509a126003957c993f97074c0072a64fe5c2c935800f672b15325c223001cad64c970b03a600395babe4b15074c0077b917a992e135800e55f258bc5c1d30022cf66ca28a84d600359325c268481ec007c3d97c992e135800d96b1709a23093001cad64c9709a0160045984992e13424c00003edac992a13540116779709a230fb001ca99419709a1760045a08be451509ac008b3edb28a2a135800e672af9325c1d3001cabe381509a2460039532762e1347cc008b2f8e03d11849800e56b264b83a093001cad95b2652c4d6003f9ecbe2e13446c0072af92c842e0e98011672b65225426b0022ce56ca449a3d600459fef66ca649ac0072b59325c1d0c1800e54c9709a470bb001cad64c9c0a84d6003957a962a13474c008b3d9b25c2388d801167cbd97c9926b001cada5f258a83a60039550992e13474c0072b649a2e1180180116729d8cc4d1eb001fee55f26474396003957c984b15074c008b3d97c5c2508d800e569a64e05c26b0022ce5268b84615600459cac44c9709ac008b395b0992a0e98011672b59065426b0022cbd4c9708e066003957a99260e85cc008b264ec5c23819800e52e0e8461f0030022ce56b9707423600459cad64c8e85cc0072970743411801800f66b265145c26b001ca9d4c9d0b83a6003bd7c5c2688c00c0082bd97c992e11d800e55f2451e4d1eb0022ce545150741f600459ca762e13458c0072b65325c2684d8011672a28a83a1a3001ca992a1342a006003956a993f9709ac0072ad132832e1358011668a64b84d093001cad64c934882e600395ac99489709ac0072b0932962e1358010b72af92c541d30022ce5419509a4c600364b84d1184800c00003957c7f2a135400e56cb58fe5426b001cad96b264e03d600459fee54c8e83ec0072af932932e0e9800e54c9c0b84d0bb00000d64c9509a12500459fee54c8e868c0072a58cc5c2687d800f872b65325426b00226e46ca64b84d600395b296341509ac008b1709a230a8498011672a64e25c26b001ece54b1509a1f6003d932963a1708ec005ea64b84c1d049800e55f258c2541d30022cd64c9707412600395ac99451345cc008b395065c268cd800e54c9d8742e00300000e54c9345c175003958a992e1345cc0072b85ac5c2688d800e56b2f89a2e11b001ca962e1509a1560044dcad64c9509ac008b395b2962a0e98011672b0cb83a11b001ac992e134241060039586992e13448c0072af914541d001801167b264b8470f30022ce5419fca84d600459ca99419c07ac006b264b84d22049801167daf9065c26b0022d025f228b84d600395a2994b1709ac007e395b2992e135800993b170741200300000992e1342e12500395325c268f83ec006b2f8b84d11849800e56ca64e03d0030022ce54c9709e4d600395bcd64c9709ac008b395325c26871800e54b1509a3a0fb001ca962a13474346
  | 6, 4 => 0x1caa44c9d0b84d6000018a992e13424a008b2f9325c240198011672b41325c26b0022ce54c8e85c1e600395b2984b1509ac008b405ecd94c8f5800e56b2f9324d16b0022ce55f1509a27600395acbe4c95074c0072b65ac8a2a135800e55f1c07a230030022ce55f258742f6003d97cb64ca589ac008b3d97c912a1358011672a44e65c1d30022cf65f2449a3d6003957c963317074c008b4057c591d08d800f672af92c541d3001cad96b21cb84d6002652c742e0e824c007fb95b2d64c9358000000394fe5426a001f6e55f258a83a600459ec992a11c3ec0072b58e05c2688d800f672b59325c26b001ece56b264b83d60042dcad94b1509ac008b3fdecbe4c9118011685264f45c26b001ca963a1c0a84d600459325c1d07824c008b2f532701e8498011677b59325c26b0022c993b1c07a126003edcad64c9709ac007f3d932762e1358000072b589a2e11a8022cfb6ca0ca84d600459cad82e0e846c008b3d97c471708d801167fb95328326b0022cf64c9708e1d600395a2992e13400c0061a652c5c26849800e55f264b83a0bb001ca992e1649a176000022cfb419709aa008b3d97a992e129800e55f264b83e1d30022cf64c9d8b84a600395b28a2a13400c00729709a230a801800f87b2f9325426b001ecbe4c9508e00600459cabe4a15074c0072b917c962a0e980116792f9225c26b0022ce5451509a15600459cabe419345ec008b3957a912e0e98010172af9489926b001de993b1709a006003957cb84b15074c0000358b84d11849400e55f170a83a1230022ce5489d8b83a60040dcabe4c9509ac008b2f9224d1e849800e55f258a83a093001cad64c970a83a600429cad64c9709ac007b395327f2e1358011672a649a2e14b0022cff72a649a15600459ee99419709ac0072af53296380f5801167daf92c541d30022ce555a64e03d600451cad64c9709ac008b3ed74992e0e98011372b58b84d11b001fce56ca64b83a6003d97c962e1508ec008b39532631d07d8011672a64c63a1a3001cad64ca54b84d60045a02d64c9649ac008b365065426849800f672b5dac992e30022cfb6b264b84d600459b2991d0b824c0089b5996992e135800e55f2dd2c541d300202e56b264b83a60039550992e1347ac008b395b2991d0bd800e56b265064d173001cad65f228a84d600459325c268a424c007b3917a992a1358000072b652c4d17a801cad64c9348e2e600395327f2e1489ac0000395325c2684d4010b72365325c26b001ece56ba64b84c600459cabd4c8e85ac0072b597c872e1358011672b08b84d11b001cabe4b2449a3d6003fdecbe4ca589ac007b365ac992e11d801167b365225c26b001ca9d4c9d0b84d600001cabd4b15074a0085395327f2e1358000072b5932701ea801ca993f970b04d6003957cb14b15074c0072af932631d001800e54c9fcb84d1d30022cf66bb29325c6003958a99359709ac008b4117c912e135801167db65225c26b00000e554264b83a500459cabd471509ac008b264e03d0f849800fe7b264b84d0fb001ac99419709a126
  | 7, 0 => 0x8b3d97c99489709ae008b394b83a1187da2d017b2f5325c26bc59d6e55f264b83a78b3957c99451c07aef672a64b84d0f801dece55f2652c5c1d3c5a02f64c9d8b84d700459ca5c1d0d046c0072b653254268018011677af8b84d11b459cac84c934882e78b3a9cabe4c97074f167b3957c912e135dcabe2e1347a2300380000e54c9fcb84d5893d9cabe4c9709ae008b395325426855a2cf65f265144d1738022cd92e1344612685b95b2994b1709af1672af532702e0e9e2cf672af4b84d11bc597c992e0e8601278b3cdcabe4c9345cf165f264e05426849e2ce54c9d8e05c1d3b9532963a1c0b84d78b435cabe4c97074f165f264e04d1e849e2ce56ca64b8541d3c5a14e56ca64b84d772b65325c2691000e0072b652c5c2a135a2ce55f264a84d033c59fce55f264b83a700459cabd4c8e85cd1672af9325c268e1e2ce54c9709a440ab8022ce54c9d8742e686b957c992e13488e0072af8b83a118019cad94ca58b85326bc597a992e1347a1278b321325c2691024f1672a64e05c26879e2c993b1709a3d093c59ece561a64b84d78b3d5cad94c9709af1672b2d325c2c135c011672af914541d33f9cabe4c9709a4478b395a2be4c9709aee56ca65145c26801e2ce55f264b84d04bc59cabe4c9707432772b657c5c2688c00f1672af932942e0e9e2cbe4c970741208bc59cee55f264b83a78b405cad94c97074ee54c9709a3a0f801dcae45f2652c5c1d3c59cad94ca0c9a2e78b395babe2e0e846f1672b5d325c268e9dca992e1347434003801cad65f264a84d68b395328a2e1342af1672af932662e0e9e2ce56caf9145426bc59ece55f2649a2d700459fee55f26474d1672af9225c268e9e2cf672af932541d3c59cad94c9348e2e78b2f9324d220b824e0072af92c662e135a2ce560af9323a173801ece55f258a84d672af932962e0e824e008b2f5325c1d049a2ce56b2f9325c1d3c59f6e55f264a83a78b395ac992e1649ae008b264ec5c1d0499cabe4ca58b83a183c5a2af65f264b84778b3fdcad95f2649af1672af4b84d1d08de2ce56ca64b84d08bb957c994b1c09a3d700459cad94c9c07ad1672a64b8471d07de2ce55f264b84d1abb95acbe4c9709a4478b3957c993797074f166ca65065c26849dcabd4ca58b84d1ebc59cad965a64b83a78b39556992e1347af1672b64b85b2688de2ce56cac5325c26bc59cabe57264b83a772af96e994b17074f1672b9186992e135e2ce55ea64ca5c1d3c59cabe4ca58742e78b39532763297074f1660af9325c1d049dcad65f265145c26bc59cabe4c9a4b84d78b405ec992e1343ee0072af9325c2685d9cad96b264b84d0bbc59cabe52264b84d78b39586992e13424e0072af9325c268f9a2ce55f2649a3a16bc59cae45f264a83a772af9325c238e800e0072af92c54268e9800e55ea652c5c1d3459cabd4c9709a3378b3c9cabe4c97074e008b39556992e0e99cabe58a652c5c1d3c59cabe4c9a8b84d78b39532702e0e83ef167b394b84d1187de2ce55f264a83a093c59ca9938170743478b3957a99471709af165f264b83a09019e2cbe4ca58b83a093801cad64c970a84d68b429cabe4c9709aee570b65ac992e135c00e56b264b84d1eb459cad945170a84d78b3d97c992e1508ee008b395323a1707d801165f264b8470330022ce54c8e8682e68b395b2992e13448f017b2f9325c26801c00fe72b65325c26b459b299381709a1278b264b84d1e87c24f1672a64ec5c2d8e9dcad94ca58b84d23bc5a02f65f264b44d78b3957c96381509aee560af932962e0e9e2cf672af5325c223c59cabe4c934762e78b395b2992e1340ce008b365324d17049a2cf672af5324d173b957c9d4ca58b83a700405cad64c9709ac008b395b299268bda2cf672a64ec4d173b957c9938170740078b3957c99419345cef672af8b84d11801e2cf372af9325426b80000e56b264b83a572b917a992e13474f1672af914662e135dcabe4ca58b83a123c59e0e55f264b84d78b395325c268d868f1672af93291268f5c01164c970741f0930022c992e0e8681268b3953276371709af1680b957a99268f5e2ce52e13474230fb801cabe4c8e85c00600459cabd4c95074d1680b953276268f5e2ce52e134743411bc59ece56ca64b83a75f264b84d1e84800f167b3657c992e11de2cf672264ec5c26bc59d8e55ea64b84d78b2f9325c268ec24ee572365325c2d935e2cec72a64ec5c26bb95b2be4c9345c00772b653296381709aee54ca58b84d1e87de2cf64c9d8b84d093c59cac84c9c0b84d78b2f932832e13424e0072b5996992e135a2ce54c994b83a0fbc59cabd4c970883a78b395b2992a1348ef1672af932612a135e2ce54ca0cf45c26b801cad76b264b84d600395b2994b1345cce55f2652c5c2c8e9e2ce560af932541d3b95b2d64c9709a2e7002f9325c1d04800c008b3959099268b9a2ce55ea649a3a173c59ca993b134742e772af8b84d1d08c00f1672b6132702e135c00e54ca58b83a0fb459cabe451509a3a78b395325c269103cf1672af5328a2e0e9e2ce54c9709a330fbb657c992e134240078b39586994b1709ae00753957c992e135800e54ca58b83a1a3459ca992e134683378b3757c992e0e824e0077af932962e135800e56ca64fe5c26b459cabe4c9b0b84478b395328e2e1343ef1672b65325c2c0e9e2ce572365325c1d3c59dee55f264b83a78b439debe4c9709af166ca64b84d0903de2cff72af9324d1d3b957c9932970740078b3957c5c238e846f1672a65065c268b9c00d94ca58b84d093395b2994b1709a43700459f6d94c9509ad1672af9325c1d0e1c011672b55325c1d3395c2d65f264b84d77b3957a994b1709ae008b321325c26849a2cf672aad325c26bc597a992e134741278b395325c2d8e83ef1672b65325c1d049c011672b58b84d11b45932762e134741278b395325c2d8e868f1672b65325c1d0c1e2ce56ca64e05426bc59ece54c970881f7
  | 7, 1 => 0x8b39532702e1343af167b3957c99268b9e2cec72af932541d3c59cad94c970743678b2f9325c1d0e424f167b395b0992e135e2cf64ca28b84d0fbc59cabe4c930742e78b3f9cad94c9709af1672af5325c2c8e9c011672b45325c26b459ca993b170b23a78b3cdca992e1343eee55f264b83a09001c00e56c9709a23003459cabe4c9a0b83a772af9325c1d0c000ee55f264e05426801e2ce54c934882e0fb80000e56b264a84d572af93270268f400f16803957c992e0e9e2d015f264b84d033c5a0ce55f264b84d700459cad9451509ac008b394b84d11855801167b2f9325423b45a02be4c9649a3a78b365325c2684822f1672b65325c268e5e2d0172b59325c26bb95b2994b170b04d772b6532962e13474ee57236532962e135c00e55ea64b84c1d33bdcabe4ca58b84d78b3d97c992e1688ee008b395ac992e0e9a2cfb5f264b84d1d38022cef5ea64b84d68b2f8e05c2688c24f1672b6532662e135e2ce572321325c26b8022cef4c9d8b84d600459fee56ca649ace56cb59325c2691de2cf672b65325426bb9590992e1348800772a64ec5c268f400f167a3957c992e0e9e2ce55ea64b84d1dbc59cabe2e134460678b2f9325c260e824ee56ca652c5c26849e2d0472af9325426bc59cabe4c9709a0878b3edcad94c9509ae0072b59325c269119ecbe4ca28b84d003c59cac84c9709a1278b405ecbe4c97074f164c9709a440f849e2ce55f2649a3a173b957c994b1707432772af932962e0e872ee55f2649a4417001e2cf65f2649a47173c59cad94c9bcb84d78b395b2992e0e866f1672a65065c2691de2ce56b32d325c26b801cad64ca28b84d60039532762e0e800c0000395325c2685d400e56b2f8b84d11b459cad957264b84d772b656e994b1709af167b3957c5c1d08de2cf672af9245c26bc59cad94ca589a2e77b3957c992e13448ee56ca65067f2e135dcad96b264e05c26bb95b299419709a0078b3adcabe4c9709af165f264b8541d049e2ce56ca64a84d1d3c59cae46ca64a84d78b2f9325c268e824f165f264b83d1d049e2ce54ca58b83a0fbb95b2992e1348e0075f264b84d2204800f1672a652c5c1d0d1dcabe4ca58b84c1d38022ce55f264c63a68b3bd7c994b1709af1679395b2992e135e2ce56ca64fe5c26bb9582be4c9707400772b6562994b1709ae0072b65ac99268b9a2ce56caf9323a173c59ca992e1348e1578b395b2992a13424ee56cb5992992e135e2cd94ca58b84d093c59cabe4c9709a2978b3953283381709aee55f29132962e135e2ce55f264a83a1cbc59ca992e164741f78b4057c992e0e824f1672af9328c2e0e9e2d0172b65325826bc59ca992e164743478b3d9cabe4c97066f1672b917c5c1d08dc011672a65064d1733957c992e1347424700365ac992e13424d166caf9325c1d049e2cf65f228b85426bc59cac05f264b83a700459de992e1343ed16813957c992e135e2ce55f1707423093b95b299381709a00772a64b84d1e87c00ee55f2652c5c1e8e9c01165f264e03d093001fcf65f264b84d68b395ae992e1347ae008b395b2992e0e9a2ce55f170743011bbd97c994b1709a4778b395325c268ec3ef1672af8e04d1e88ddcad65f264b84d23b8022cf66ca64b847672b6532962e13448f1372b65ac992e135e2ce54c9c0b84d0abc35cabe4c9c0b84d78b395b6be4c9709af1672af93254260e9e2ce972af9325c1d3801cad94c9345c00672af9325c2c8e800ef672af5325c26931e2cf672b59325c26bc59cabd2e1347a23700459ecbe4c97094c008b265065c268498011672a649a2e0ab4597c992e0e8240b78b2f9325c2684814f0172af932962e0e9c00e54c970741f003459cad941970a84d700459cad74c97074c0072a64b83a1a001a2ce55f264b844033c59cad94c970742e7003bd7c992e13400d1679b957c5c2688dc011672af9225c1d3459cabe4ca38b83a78b3957c99268b80cee55f264b84d1d801dcad95f2652c5c1d3c59ecbe4ca38b847772af932964497074ee56ca652c5c2c935dece45f264b85b26b801b2992e134240068b39590992e1649af1672b657c912e135c011672af4b83a11b3957c99419fcb84d7003957c994b1c07acf672a64ec5c26801dcad65f264e05c26bb957c99419709a00700459325c2685424d16843957c992d135e2ce55f264c85c1d3c5a1ce55f264e03d78b3d97c992a1348ef165f264b83a09035c011672b19325c26b395b2d64c970b64d700395c2d64c9709ac0072b597c99268b9a2ce56b264b85826bc59cad64c9709a3a78b3bdcad94c9709af167b3957c991d0b9c011672b0d325c1d3459cabe4b170a83a78b395b25c2691c46f165f264b84d09019e2ce560af8b83a11bc59cad64c9709a12772b757c992e0e800f1672af9326e2e0e9e2d0172af932541d3c5a02e55f2647a3a700459cabe4c8e85ad167b3917c992e0e9e2ce56cb45325c26bc5a18e55f264b84d78b39532832e16c9ae00003957c962a0e962ce56ca64b83a1cbc59cad95f2649a2d700395b2d64c9509ad1672b657c992a0e9c00d65f264b84d093001cac84c9709a00600459cabe471509ace54c9d8b84d1d001e2cf65f264b83a093801ca994b1709a15672af93a994b1709ae0072b657c962a1358000072b59325c26ac59cad96b264b83a772b917a992e1347aebe4ca58e05c26849e26e56b2f9325c26bc59cac54c9709a4478b395325c2690c3ef1672b917c991d0b9e2ce56c9c0b84d11bc59ca5c268f4461f772af932962e1340cf1672af5325c238e9dcad96b264b84d223c59ece56ca64b84d78b3d9cad94c9707af1672a64ec5c238e9e2ce54c970b64d0abc59cabe4c98c9a3a78b411cabe4c9709af167db95b2992e135e2ce55f264742e0938022ce56c9345c2368b3957c5c2c8e846f1672af9065c2a135c00e5722f5325c1d3001cad64c9709a2e68b3957c992e1344eee56cb59328a2e135e2cf65f264b847173801cad94c9709a176
  | 7, 2 => 0x8b3957c993295074ef672af93296268b9e2cfe7b2f9325c26b801cac34ca58b84d68b2f9324d1d0b824f1689b957c992e135e2cf472b65325c26bc59cabe4c934742f78b395b2992e13420f16763957c5c1d08de2cd94c9709a4c0938022cf65f228a84d68b3f5cad94c9709af0172af93296268f5e2d017b365325c26bbd9c8be4ca58b84d772b597c992e13474ee55f1c0b84d11801c000072b58b84d11abb1cabe4ca58b84d78b439cabe4c95074e008b3957c91268f5a2ce55f26474361738022cf65f1708e2368b3957c8a381509af167b3957c992e0eddecbe4ca58b84d093c59f6f65f264a84d772b597c992e13424f1672a64b8541d07de2ce56ca64e05c1d3c59ca992e0f4741f78b3d9cad92e13446f1672a64b8541d0d1dcad96b2652c5c26bb95325c269103e0078b3d9325c2691c3ef1672b5d325c26911e2ce55f2652c701eb8022ce56ca0ca84d68b3957c912e13488f1672af9324d1c8b9dcabe4ca589a3a173c597a99381709a12700459cad94c8e85cd164c9d8e05c26849e2cf66cb2d325c26bc59b2992e1509a1278b3b1cabe4c97066f1672af8b83a1708de2cd94c9709a3d093c59ca992e1346830772b6532962e13498f1672a64ec5c26819c011672a64b84d14b395b2d64c970b24d78b405ca992e0e83ef1672b597c99268b9e2d0172a64b83a1a3c15ece55f264b84d78b3957c99371509aee562af9325c26911e2ce55f264d0541d38022cef5f264b83a672af9325c2a0e800ee55f264b83d1d001e2cf6722f9325426bbd97c992e1348e0078b3957c991d0cc5cf16763957c992a135e2cbe4c9709a39093c5a02d94c9709a1275f2652c5c268e824f167daf93254268e9e2ce56cb2d324d173b95c4be4ca58b83a700459b2992e0e824d1677b657c992e135e2cbe4c998b84d0938022ce54c9c07a1f68b3d9cabd4c97074f1672b64b8582688de2ce56c9709a3a11bc59ecbe4c9509a1278b395c8d92e13446ee56ca652c7f2e135e2cf672a64ec5c1d3801cad64ca0cb84d68b3bdcabe2e13446f1672af932832e0e9c011672af92c541d33d9ca994b1d0b84d78b421ecbe4c9708ef1672a65065c2c935e2cf272b21325c26bc59ca992e0e8663178b395b2d64c9509af166b2f9325c26849c00e56b264b84d23b3957a994b1c0b84d78b3955699381709af0172af9325c1d001e2ce54ca58b84d0abc59cac34ca28b84d78b395b25c2688c24f1672b657c962a135dcad94ca58b84d1ebc59ece54c9709a1e772af932962e0e86ce008b39540992e135a2cbe4c9707433093c59e4e55f2649a2e78b3957c992e13420f1672af8b83a1c88de2ce56ca64a84d263b95b2be4c9707400772b65325c2c93400f1683b957c992e135c00e55f264e03d003459ca992e1649a1578b365325c2684816f0172b6532962e135c011680af932591d3001cad94ca58b83a68b3c9c8be4c9709af1672b65325c268cde2d0172b21325c26b8022cfb5f264b83a600459cac84c97074d1672b59325c268b9e2cbe4c9509a3a0938022ce56ca44b84d60039532833f9709ad1672b9132762e0e9dca994b1d0b84d1d3c59cad94ca38b84d78b395b2992e1342ef16763957c991d0b9e2d016caf9325926b801cad64c9c0b84d60039532832e13400ce56ca652c892e135e2cf25f264b84d093c59ecbe4c9c0b84778b3956a99419709af167db657c992e135c0116729d8cc5c26b459cabe2e130742378b264e05c2687c24f1672af5325c1d049dcae45ea64b84d2238022ce55f20ca84d68b3d1cad95f264b8f1672a64ec5c1d049e2ce55ea64b83a183c59cabd4c9c0a84d78b395b2992e16c74f1672a64b84d1d079c000072b59324d172c59cabd4c9c09a3d78b39532762e0e860e008b3957c991d0b9a2ce54c9d8e04d1ebc59ca992e1343e0678b3bd7c992e13412e008b395b0992e0e9801167b2f93247173459cabe4c950743678b3d9cad94c97088f1672af9326c2e0e9e2cd94c9709a1206bb95b2cb4ca58b84d772b597c992e1649af167b395b299268b9e2cec5f264b83a093c59cad94b170a84d700395325c2685400d167b2f5328a2e135e2ce56ca64dc5c26bc59cabe4c9509a3978b405cad94c9509af1672af9328c2e135d7c99381709a12003c59ece54c970741f78b405cad94c9347ae008b395b299268b58011672b6532541d300000d64c9709a125004597c992e0e824d1679b9532762e135e2cf672a64b83a1a3c59ece46ca64b84d78b3957c99331347af167b3bd7c992e135e2ce55ea649a44173c59cabe2e0f47423700001cad94b1509aae55f264b84d1e891e2cf65f1709a4711bb953296381709a1f78b395acbe4c9509ae0089b95ac992e1359cae45f264b83a1cbc59ecd94c9709a1278b395b8be4c97074f1672af92c662e135e2cf672af92c5426bc59cabe4c9709a2c78b3fdcabe4c93488f1672b5532702e135e18e55f2652c5c26bc5a02e55f170742378b395b2cb4c9509af1674b957c992e135e2cbe4c970742e093c59cad94c934742e78b395c8d94c9345ceec72af932962e0e9dece55f264b83a003801cabe4c9707424600459ca832e1509ad165ea64b84d22049e2ce56ca65145c1d3c59cabe4c970740f700395b2d62e13446d1672b657c5c1d08de2ce56ca649a2e093c59cad92e1649a2378b395c8992e0e83ee008b39584992e1359cad95f264b84d123c59cae44c97074347003d97c994b1708ec008b3957c701e88da2cef722f9325c26bc59cabe4c8e8722e78b395325c1d07c24ef672b6532962e135e2ce54c9707434093c59b2992e1609a1278b365325c268e824f1672a64b83a1807de2ce54c9c0a84d0fbc59f6f65f264b84d78b3bd7c992e13424f1672a64e04d1e87de2cf672b21325c26bc59ca992e0e8683078b3957c962a13474f167b2f9325c2d91de2ce55f2651a5c26bb957c994b170742e78b3958c992e13488f1672b65325c268a5e2ce56b264b85426bc59cad64c9709a3d7
  | 7, 3 => 0x8b3959099359709ae0072b65ac992e0e9a2ce56ca64b8591d38022ce56b2649a2e65f264b84d1d04800f1672b64b84d1708de2ce55f264b83a08b801cac54c9709a4468b3b1cabd4c97074f16873957c5c1d08de2cec72a64ec5c1d3c5a02f65f264b84478b3d9cabe4c97096f1672a64b84d1c87ddca994b1709a3a0fbc59ca992e1347234772b65ac992e15c9aee54ca58b84d1d0d1e2ce54c998b84d0fbc59cad94c9a0a84d78b395b2be4c9c07af167b39532542687ddca993b1c0b84d0038022cef6ca64b84d68b3957c5c2d8e846ee56ca64b85426801e2ce55f2c5325c1d3c5a02e54ca0cb84d772b65325c268f400e008b3d97a992e11da2ce55f264c2541d38022ce54ca0cb83a600459ec993b1708ece55f264b83a1b001e2ce54c970a84d0abc59ca992e1347a15786b957c992e1347ae008b359325c26849a2ce55f264ee5c1d3c5a22ef5f264b84d700459cad94b1509ad167b3957c4d1708ddcad96bb59325c26b8022ce5619709a2368b2f9325c2684820f167b395325c26875e2ce54c97074330fb801d4e55f264b83a68b395325c1d0d066f0172b65325c26801e2ce55f1b8b84d11b801cad94c970740068b3957a992e0e85cf1672af9085c26911dcabe4c998b84d003c5a02e55f1347a2378b39532762e0e85cef672af9325426801e2d0172a64b84d0abc59ece45f1709a2378b3959699419709ae008b395325c1d0558010d72af9325c1d3459d8e55f1709a2378b3957c8a2e15074f1672a64a84d1d07de2ce55f264b83a123801fce55f264b83a68b2f932702e0e824f1672b6532702c135e2cf65f1709a23093c59ca992a1347434772af932962e11c74ee56b2f9325c2a135dcad65f264b84d1ebc59e4e54c9709a1f78b3bd7c99469709af1672b65ac5c2688dc011680b65325926b459cabe4c9707406772af9325c1d0cc00efe72b657c992e135dece55f258b85426bc59ecbe4c9708e06700459f6d94c9709ac008b2f9323a170499cad965a64b84d003c59ecbe4ca58b84778b3bdcabd4c9709af1672af89a3a1708dc00008b395065426a8022cf472b65325c68b3bdca993b1709ae008b3957c991d0bda2ce54c9709a3a0ebc59b2be4c9345c1278b395b25c2693046f017b2f932962e135e02e56b2f9325c26bc59cad95f2649a2f700395acbe4c97074c0072b59325c2c9358011672b65324d173459d8e54c970741f772af93254268e800f1672af9325c1d0ddc01167b2f9225c26b395c8be4c970b63a78b395b299361709af1672a64ec5c1d0e5de4e55f264b84d003bd97c994b224b84d772a64e05c2687c00ee55f2652c702e0e9dece56cb59325c26bc597c992e110240b78b395ae99381709af165f1709a3a11849c01167b264b8470fb45a02be4c970743678b3d9cabe4c9c07af1672af93254238e9c00e55f2652c3a1733957c962e1509a3a78b3957c99268cc5cebe4ca58b84d1e849c011672b59325426b459cabd381709a23700459b2992e13424d16873957c991d0b9e2ce55f2651c4d173c59cad92e1347a237763957c992e0e800f167b39590992e111c00e55f291325c26b4597c99329707412772b657c994b1345cf1672af8b83a1b08de2ce54c9709a3318bc59ece54ca0cb84d7004597c992e13412d1672a64ec5c260e9e2ce54c970742e0fbc5a26e56ca64b84d78b395325c1d0d05cf1680bd97c992a135e2d017b2f9324d1ebc597c992e0e8240f7003d97c992e11c00d1672b59325c26911e2cf672af932441738017c994b170741268b2f9325c268cc24ee55f2652c5c218e9c01167daf932541d3459cabe2e134722378b405cad92e13446ee56cb59325c268e9dcae46cb59325c26bc59b2992e1345c12700459cad92e0e846d16872f9325c1d049dece56ca64b84d003c597c99471709a1278b2f9328a2e1340ce0072b65325c26891a2ce55f264e0541d3c59ecdd5f264b84778b395c8be4c9c07aed95f2652c5c26849c011672a64f25c26b459f6d95f264a84d7003957c96381509ad167b395325c26855e1af672af9325c26bc59cad64ca28b84d78b395b2992e1341eee56cb59325c26849e2cf6722f9325c223c59cad65f1709a2378b39532832e1489af1677b95325c2687de2cbe4c970b63a093b957c992e0e85c0078b3957a992e15074f1672af932701e849dfcf672af9325c26bc59cabd4c9707a3a772af932963297074f167b3917c99268b9e2ce54c9d8b83d1d3b9532963a1709a3d78b3d97a992e1348ef168539532832e135e2cec72af9324d173c59ca9941970b04d78b3d97c992e11024f1672a65065c268e9e2ce572265065c26bc59ec993b1709a4778b3d97c994517074e00003958a992e13562ce56cb2cb84d11bc59deed5f264b84d78b3d97c99268b824e008b30d325c26849a2cf372af9325c1d3c59ece55f264b84a78b39532832e13424f167b3957c99268bde2ce54c9709a3d0f3c59ca992e0e8721f78b3d9e6be4c9708ef1672b65ac99268b9e2d01792f9325c26bc59cabe4c910742e78b3957c994897074f1672a64b83a1c8d1e2d0172af5325c1d3c597c99371709a12772b6532962e1345cf1672a64b84d22065e2d0172a64ec5c1d3c5a02be4c9347a127873957c994b17074e008b2f932541d049a2ce564264b84d173b95b2992e1609a00772b65325c268e800e0072a652c742e0e99dee55f264b84d003bd9cad65f264b84d772b917a99381709af16762f9325c26849e2d0b72af9325c1d3c59ca992e134741578b395c8992e1342af0d72af9325c268e9e2ce56ca649a4c173c59cabe4ca28742e78b3657c992a13424ee55f2652c5c2d8e9dcad94c9709a12003c59ca702e134461f78b395b2994197074e008b395325c1d079a2ce56ca64d05c26b8022ce55ea64e03d67f3957c992e13474e008b3953276380f5a2d0072b65325c26bc59ca992e1342a1278b365ac992e13424f165f264b8441d049e2ce55f264b84d073c59ca992e130741f7
  | 7, 4 => 0x11672af944992e135e2ce55f264b84d033b957c992e134660078b3d9ca99268b83ef166ca64b85b26849dcad94c9709a2e0038022cbe4c9345c1268b405ecbe2e13446f1672af9324d218b9e1ce55f264b83a003b957c99471709a0078b39532832e13452f1672af5325c1d0d9e2ce54c9d8b83a1b3c59ca992e1347a1d78b395325c268b82af1672af9326d2e135dcadd5f2652c5c1d3c59ca99371709a1f78b3d9b299451709af1680b95324d1e87dc011672a64a83a0fb459ece55f238a84d700459ca992a0e868d167b391325c2687de2ce55f264b83a1abc59e6e56ca64b84d78b3957c702e0e846f1676395325c2687ddcabe4c9c0b84d123801ece56b264b84d68b3957c992e1346ef167b3957c992e0e9e2ce56ca649a44173c59cad94ca44b84d77b3957c992e11000ee55ea652c5c268e9e2cee72af9325c26bc59ca993b1709a3978b39556992e13474f167b264b84d0f849e2cfb72af9325c1d38022cd94c9509a1268b3957a99331709ae008b3957c3a1708da2cbe4c9709a43093bd9cabe4c9345c0078b3d9cabd4c9509af165f264b84d09039c00e561a64b84d0030022ce54c970741d68b2f8b84d1e88c24f1672a64b8441d07de2d0b72b65325c26bb95b2d64c9709a4c78b395b299451345cf1672b657c4d1708ddcad94ca58b85b26bc59ca99268e85c1f78b2f9325c2691c0cf1672b5932832e135e02e55f2649a3d003c59cac84c970b64d78b395324d1d0d05cf166ca64b84d09041c00e55f264a83a003395acbe4c9709a2e78b395ac992e1348ef1678b957c992e135e2cd94c9709a44093c59cabd4c970743378b395328a2e0e83eeec72af9325c26801dcac862a64b84d223c59ca99451707434772b657c992a13400f1677af9328a2e135c01165f1707423093459cadd5f264a83a785b957c994b17074f1672af9325e2e0e9e2ce54ca0cb84d263801cabe4c9fcb84d672b65ac993f9709ae0072b59325c2c135800e56b264b84d1d345a00f65f264b84d772af9325c220e800e0072af92c5c2a0e9a2cd95f1709a23093bd9ca994b1709a1f78b264b84d1d07c24f1672af932842e0e9e2c992e1347434093b95b2d64c970a84d772af9324d1d0b800f1672af53254268e9dcad96b264b84d1ebb957c994b170a63a700395ac992e13424d1672af91c5c2a135e2ce56d2f932541d3b95b2be4b170a84d78b395b2994b17074f16793957a992e135e2cf572af9325c1d3c59cabe329707423772af9328a2e0e800f1672a65067f2e135dcabd4c9c0b84d263c59cad64c9c0b84d78b395325c269302af1680af9325926911e2ce54c97074360fbc59cabe4c91c742e78b395325c1d0d868f0172b65ac992e135e2cf472af9325c223c59ca99419709a3d7
  | 8, 0 => 0x8b3d9cabe4c970a84d88b3d9cabe4c9709a3d800001cad65f264b84d68b405ece55f264b84d800459ece55f264b83a7003957c994b1c0b84d78b3d9cad95f264b84d88b439cabe4c9c0b84d88b3957c992e1509a3a88b395c8be4c9709a3d88b3957c992e1347a1288b405cabe4c9709a3a800459cae45f264b83a78b395b2be4c9709a3a88b395c8d95f264b84d800459cabe4c97074127000022ce56c9709a23600459cabe4c9707430700459cabe4c9c0a84d700459cabe4c9c09a3d78b395b2be4c9709a12800459cabd4c9709a3d700459cac84c9709a44700459ca993b1709a3d78b3957c99381709a44800459ecbe4ca28b84d700459cabe4c934882e78b3957c99451c0b84d8000022ce55ea64b83a6000022ce54c9d8b83a600459cad94ca0cb84d700459cad94c9709a477004597c992e1348812700459cac15f264b83a78b3957c994b1709a3d88b3d9cabe4c9709a3a800459cabe4ca58b83a700459cad94c9c0b84d700459ca992e1347a1f78b395b2be4ca58b84d88b439cabe4c9709a448000022ce56ca649a2e600459cabe4c970b23a78b3957c992e16c9a4488b395b2be4c970b24d8000022ce54c970741f6000022ce54c97074346000022cef5f264b84d68b395c8be4c9709a3a8003957c992e1347a00700459cabe4c9709a3b7000022cd94c9709a1268b3957c992e1347412800459ece54c9d8b84d700459cabe4ca0cb84d78b3957c992e1347430800001cabe4c9707400600395b2be4c9709a00700459cadd5f264b83a78b3957c99359709a44800001cad94ca58b84d6000022ce564264b84d600459cabd4c9709a3a700459ca993b1709a3a78b3d9cabe4ca58b84d800459cad94c970b64d7000022ce55f2649a2e600459ece54c9709a1f7000022ce56ca64a84d6000022cbe4c9709a12600459cabe4c9709a43700459cabe2e1347a2378b3957c994b1709a3a800459cad94c9709a4478b3957c992e1649a3a8000022ce55f1707423600459cad94ca28b84d700459cad95f1709a23700459ca992e134741f700459ca992e134743478b3d9cadd5f264b84d88b39590be4c9709a4488b3957c99381709a4c8003957c992e134740078b395babe4c9709a3a800459cabe4c9708e3a7000022ce56b264b84d68b395b2be4c9709a4780045a02f65f264b84d700459cabe4c9c0b83a700459ece55f1709a2378b3957c992e134882e88b395b2be4c9c0b84d8000022ce55f264742e6004597c992e1347a12700459cad95f2649a2e7000022cbe4c9707412600459cabe2e1347423700459b2be4c9709a1278b421ece55f264b84d8003957c994b1709a3d7000022ce56ca64b84d600459cabe4c994b83a78b439cabe4c9709a3d800001cabe4ca58b83a600459cabe4c9709a33700459cad94c9709a2e70045a1ce55f264b83a700459cabe4ca38b84d700395b2be4ca58b84d700459cabe4c970b63a78b3d9cabe4c9c0b84d800459ece55f264b84478b395b2be4c970b64d88b3c9cabe4c9709a44800459ece55f2649a2e7000022ce561a64b84d600459cabe4c9b8b84d70045a02e55f2649a3d7000022ce55f264a83a600459d8e55f264b84d700459cad95f264a84d78b3957c99451709a3d88b3957c99381709a3a88b395c8be4c9c0b84d88b405cabe4c9709a44800459cad96b264b84d700459cabe4c970883a78b3957c99381709a12800459cabe4c934742e78b395b2be4c9709a44800459cad94c9709a4c700459cabe4ca28b83a78b395b2be4ca28b84d8003d9cabe4ca58b84d7004597c992e134741278b439ece55f264b84d800459cabd4c9c0b84d700459ca993b1c0b84d700459cad94c970a84d78b3d9cabe4c970b64d800459cad94c9709a3d700459cabe4c9707436700459cabe4c9709a3970045a02e56ca64b84d7003957c994b1709a3a7000022ce56ca64b83a600459cabe4c998b84d700459ece55f264a84d78b439cabe4c9709a3a88b3d9cabe4c970b44d800459cad65f264b84d78b3957c992e16c9a3a88b3957c994b1c0b84d800459cabe4c970743378b3d9cabe4c9709a44800459cad965a64b84d700459cabe4c9509a3a700459e4e55f264b84d700459ca99381709a1f78b395c8be4c9709a44800459d8e55f264b83a78b3957c992e134881288b3957c99451709a3a8003957c99381709a0070000000e56b264b84d5000022ce55f264b83a6000022cf65f264b847600459ece56ca64b84d700459cabe4c970742e700459cabd4c9709a4478b3957c992e134743688b395b2be4c9709a2e88b3d9cabe4ca38b84d800459cad94c970b04d700459cad94c9709a3a700459cae46ca64b84d700459dee55f264b84d700459cad94c9709a12700459cabe4c970743978b3957c992e1347433800459cabe381709a23700459ece55f264b84d78b3957c992e1649a44800459cabe4c970983a700459ca992e134881f78b395b2be4c9709a4c88b3d9cabe4c9709a2e800459cabe4c970a83a700459cabe4c9709a3a700459cabe4c9707a3a7003957c992e1348800700459ecbe4c9709a4778b395b2be4c970a84d88b395b2be4c9709a3d800459cad94ca58b84d78b395babe4c9709a4488b3957c99381709a4780045a02e55f264b83a78b3957c992e134742e88b405cad95f264b84d800001cad96b264b84d600459cad95f264b83a700459cad94c970b24d7000022ce55f264e03d68b455ece55f264b84d8000022ce54ca0cb84d68b3d9cabe4c9709a4c88b3957c992e1347439800001cad94c9709a006000022ce54c9709a156004597c99381709a127
  | 9, 0 => 0x8b3957c99381709af1672af9325c26911c011672b65325c26b0022ce55f264b84d68b3957c992e1347ae008b3957c992e0e9a2ce56caf9325c26bc59cabe4c9709a3a7
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0a0f0a000000000f0a0f000f0a0f000f0a0c080f0a0c080f0a0c080c080c080f0a0c08000000000f0a00000f0a00000f080f080f080f080f080f08080808080f050f050f050f050f000f000f000f000f000f000c000c000f000f00000000000f000c000f000c000f000c000c000c000f0005000f0005000eeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeee00eeeeee00eeeeaaaaeeeeaaaaececececececececececececa0a0a0a0ececa0a0ececa0a0eaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaae0e0e0e0e0e0e0e0dddddddddddddddddddddddd00000000ddddccccddddccccdd00dd00dd00dd00d5d5d5d5d5d5d5d5d5d5c0c0d5d5c0c0d500d500d500d500d0d0d0d0d0d0d0d0d0d0c0c0d0d0c0c0cccccccccccccccccccccccc00000000cccc8888cccc8888cccc0000cccc0000cc88cc88cc88cc88cc88cc8800000000cc00cc00cc00cc00c0c0ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0c0c000000000c080c080c080c080aaffaaffaaffaaffaaffaaffaaaaaaaaaaff0055aaff0055aafaaafaaafaaafaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaa00aaaaaa00aaaa8888aaaa8888aaaa8080aaaa8080aaaa5555aaaa5555aaaa0000aaaa0000aa00aa00aa00aa00a0ffa0ffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a08080a0a0808088ff88ff8888888888f888f888f888f888dd88dd88dd88dd88888888ffffffff888888888888888880808080f0f0f0f05f5f5f5f5f5f5f5f555555555555555555555555000000005555550055555500555544445555444455550000555500005544554455445544550055005500550050505050505050505050505000000000500050005000500044444444444444443f3f3f3f3f3f3f3f333333333333333330303030303030301f1f1f1f1f1f1f1f0f7f0f7f0f7f0f7f0f5f0f5fffffffff0f5f0f5f0f5f0f5f0f1f0f1f3f3f3f3f0f0f5f5f0f0f5f5f0f0f3f3f3f3f3f3f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0a0f0affaaffaa0777077707770777070707077777777700ff00ff00ff00ff00ff00ff0000000000f000f000f000f00077007777777777005f005fffffffff005f005f5f5f5f5f005f005f005f005f005533770055337700550055ffffffff0055005555555555005500550055005500550044ffffcccc00500050f0f0f0f00000ffff0000ffff0000ffff000000000000ffaa0000ffaa0000f0f00000f0f00000eeee0000eeee0000cccc0000cccc0000aaaaffffffff0000aaaa0000aaaa0000a0a00000a0a0000077770000777700005f5f00005f5f0000555555555555000055550000555500003f3f00003f3f00003333ffffffff0000151500001515000000ffffffffff000000550000ffff00000000ffffffff
  | 1 => 0xffffccccccccccccffffcccc00000000ffffcc88ffffcc88ffffcc8800000000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc0c0c0c0c0c0ffffc0c000000000ffffc080ffffc080ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffa0a0ffffa0a0ffffa0a0ffff0000ffffa0a0a0a0a0a0ffff8888ffff8888ffff888888888888ffff888800000000ffff5555ffff5555ffff5555ffff0000ffff555500000000ffff5050ffff5050ffff505000000000ffff4444ffff4444ffff444400000000ffff0000ffff0000ffff000000000000fffaffaaf0f00000fff0fff0ff00ff00ffeeffeeccccccccffeeffaacccc0000ffeeccccccccccccffeaffeac0c0c0c0ffccffccffccffccffccffcc00000000ffccaa88ffccaa88ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00aaaa0000ffaaff0000000000ffaaf0a0ffaa0000ffaacc88ffaacc88ffaacc88ffaa0000ffaacc88aaaa8888ffaacc8800000000ffaac080ffaac080ffaac08000000000ffaa0000ffaa0000ffaa0000aaaa0000ffaa000000000000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ffa0a0a0a0a0ffa0ffa000000000ffa0cc80ffa0cc80ff88ff88ff88ff88ff88ff8888888888ff55ff55ff55ff55ff55ff5500000000ff00ffaaff00ffaaff00ff00ff00ff00ff00ff0000000000ff00f000ff000000ff00cc00ff00cc00ff00c000ff00c000ff005500ff005500ff000000ff000000fcfcfcfcccccccccfcfcccccccccccccfcecfcecfcecfcecfcecfcec00000000fca8fca8cc88cc88fc00fc00cc00cc00fafafafaaaaaaaaafafaeaeafafaeaeafafaeaeaaaaaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaafaeafaeafaeafaeafaaafaaafaaafaaafaaafaaaf000f000faaafaaaaaaaaaaafaaafaaa00000000faaaf000faaaf000faaaeaaafaaaeaaafa00fa00aa00aa00f8f8f8f888888888f8f8c8c888888888f8f88888f8f88888f8a8f8a888888888f888f888f888f888f888f88888888888f800f80088008800f5f5f5f555555555f5f5c0c0d5d5c0c0f5f5000055550000f500f50055005500f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f000500050f0f0f0f000000000f0f0f0a0f0f00000f0f0f000f0f0f000f0f0f00000000000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0f0f0c0c000000000f0f0a0a0f0f0a0a0f0f08080f0f08080f0f05050f0f05050f0f0505000000000f0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0e0f0e0c0c0c0c0f0e0f0e000000000f0e0c0c0c0c0c0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f0a0f0a0c080c080f0a0f0a0a0a0a0a0
  | 2 => 0xffffffffccccccccffffffffc0c0c0c0ffffffffaaaaaaaaffffffff88888888ffffffff0f5f0f5fffffffff00000000ffffffaaffffffaaffffffaaffffaaaaffffffaaffff0000ffffffaa00000000ffffff88ffffff88ffffff8888888888ffffff8800000000ffffff00ffffff00ffffff0000000000fffffafaffffaaaafffff0f0ffff0000fffff0a0fffff0a0fffff0a000000000ffffeeeeffffeeeeffffeeeeffffaaaaffffeeeeffff0000ffffeeee00000000ffffeaeaffffeaeaffffeaea00000000ffffe0e0ffffe0e0ffffccccffffccccffffccccffff0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1000200020020800051000000242901258840002040a100826205364224290124084000200081000220053642040100040040000000010002200122000000000000000000000000000000000000290120080000200080000000043642040901258040000040a100826201324220000001000000000020000040000000240be5b5e468010840eb0982e2e1b372640901258040000040a100826201324224010005004000000021000260012200200000010000000000200000400000002409012400400000008100022001324204010004004000000001000220012200040901240040000000810002200132420fb7bdcf9efffeef737dfecffff77fbfbab61d4b9ab7fce7733cf4ccdfb65dafb082040b02361c82323ca408d5a241aca7b5350f9e4956e45125368b66d57f8ebbb53d4b9e9ffee77334f6cd5fd67f8fbdb7a5c59cefb6eb707dfec3fff73fbbb8a2054188a634a2703ce480d7a615aba9a525419c8b26a25024c68157d43f0bae37bdcf9efff8ef6379f8cefbf77fbfba361d4b9ab7f8e76338f0ccdbb65dafbc23a5c58cea202a4069c882f3e5373325dfe6b4756d97d9bcdf3f73acfbabf8d082061041241490b81c252084aa81a8c5dfe6b4756d97d9bcdf3f73acfbabf8d55900240141104090813433241922c815cbe6b4656807189ccf0f33a4e9a37045cbe6b4656807189ccf0f33a4e9a37045490024014000009081043324092240040be4b46468010800cb0902a0e1a370440be4b46468010800cb0902a0e1a3704597a484146d96c9305d3e43acf32bb89082040000241480301c240084a201a881952400140d96c1301436410cd22b8891852400140906801004060104d02b0885150004104590c1301134432c132a8890000000000410803010240004020088851100040041104010013403241122881c13accd86fef84b6379f8cefbe323b13403a4840468000800490802a0e1233000020400002000000008000080a00120040100040040000000010002200122000ab6ffdbfebfffff6f7efbccdbf6ddbffab61f5bdab7fcf76b3cf1ccdbb6ddaff2a6f7927c2907bc0c4e0b0080f4dd3eca36fddbfebff9ef637af9ccdbf6ddbffa34194b9a97f8e76330f0cc5b165c8fb000000b021618822230a0085102408ca234110b9a0150e44120308842145c8eb2341102180590e52010304008165c8e92241102180100a40000000000145c0e86269186186100ac00490802a0355c3e82241102180100a40000000000145c0e8010110982015040412030884210508a38a20753c8b62cb26a3cc180d3a69527e8200141888220224020c0805304140320000001000200020020800051000000202001000800002000000000000414020096061250379cd32a1cb14099b289acd836e4d07cafb1eb205af94099f68db9d096e690742d97d92c5e3b4088f289b8df7df9e4bccdf3ed65d37ad72a573edb90140000100590c120103040081208889c29e1e4acc8212840c348822245365307dffebe777ddfddbfdf3f7facfbebfcd5cbe6b4656807189ccf0f33a4e9a3704082061041200410980c052084a8812045c96634654807109c87073324c9a34045cbe6b4656807189ccf0f33a4e9a37041c96630650807109c86073104c8a34045cba4a40568060890cd0e33a4e9237005490024014000009081043324092240040be4b46468010800cb0902a0e1a37040020410402000000008010080a08120440900240040000000810002200122400583a48404680608104d0e03a4e123300bfc5b7bfb97fff7ffb6f7fd5f1edccffa685b7beb926936cfa2c1bc530cd44768284171e882212240a2c1805304944363dc5a3a7315dfd5bf96377d0c1ac8ccdbf6feda7fbfffffbf5eff7d9dfecdbddffffffefffdfffdffdf7fffaeffffffd3d6fe9a773ddfddbf5e3f7d8cfac9bcdbfc5b7afb95fff5ff9677fd0e1edccfd7d69a8e1375deddbf5d3e7fac3b48bc9bfc5b6bbb97fff7ffb6f6fd5f1e5ccfbbd41a4b9397fed7ff34f6fd5f1a488dbffdfbeebfddfffdffd77eff2e5f7edf93d41a0a1315ded5bf14367d0c1a488c9f7d196e9bd5f8e5f39174ff2e1f7ecf9be2feda6fba6f3e9f4ecf3d95ecc5354fe9fbeeafd86f3cdfc74ebf264d76570aa6eed27cbeafbf2e5ecb4499e68d35c082061240360c922a1c810091a28124c822e4d06caa212a004ac90091e485314febfff6ecfa6f3e4fcfcb97b3e5b7774ffffff6fcfdeffd6fdf5bd7aaf7bf77d7dffeb6747dcfdd2fdf1b57a8f3ab74d286ee92743c8f9d2e5e0b4488e28934c882eed9e6ba6f1a4f6ecb8cd3e081316ffffff4fce9e77d4dcf5bd7aaf5bf7355cbe6b4646807180ccf0b13a0e1a3704082e690642807180c4e0b0080e0813047fff7b47c69877d0ccf1b53a8f5bf725c2be5f4ece8212840cb4982a2e5b7734c1288cd82f6f84b6379f8cefb2300b130020009023618022238a008d12200a02c10084d82d6f8436331f0ce7b0300813c0280c580e2200a4069c882f32100312c1288cd82f6f84b6379f8cefb2300b1341280840064904920593842a82300b01f7df9edbedffb6f67f3fadf7b573ed3381008498296f8436330f0cc5b02008138000041808220024020c080530000012c0288cd82f2680a4369c88ef32100312412888c0274d8492359384ea82300b0154be0a42468030804cb0a13a0612270040280840060000800490802a0210030081008498296f8436330f0cc5b0200813f7df9edbedbeb6f47e3dadf7b553e53300000000000000000000000000000000f7ff9e4bcffeb6f67dbdad7bb773e731c1288c480e0e049414958c6aa2100311f7df9e4bcc9e36d45c35ad72a553e531
  | 1 => 0x597a696556d96d9b85d3f63acfbebbcd082061241241490b81c252084aac1acc7fd77367d4d97f5bc9737732cdfffced080061241041490b8142520048ac18cc7eff7b67d6907bc9ccf0f33a4fdff7ec3ef77327d2907b49c8e073184fcff6ec483a69645680498984d0d22a4e9e33cc082061241200490980c052084a8c12cc7ed77367d4907b49c87073324ddff4ecbfd7f7bff9ffff7ffb6f7fd5fdeffcff3ed773b7f1f1fb6beb6a73955deffceeab41f5bdb97fcf7fb34f5ec5f9edd8ff080061b43161c92ba34a528558ac18cebed7773fd8b27b6dca6c7b157dcff4fe3ed77337d0b07b69ca6873155dcff4ee8a00753c98224b2d824c5a0578cd50fe3fd77327d0d97f5bc9637710cdeffced0940612510594d1b81435600c9ac98cd080061241041490b8142520048ac18cc7eff7b67d6907bc9ccf0f33a4fdff7ec3ef77327d2907b49c8e073184fcff6ec082061241200490980c052084a8c12cc7eff7b67d6907bc9ccf0f33a4fdff7ec082061241200490980c052084a8c12cc7eff7b67d6907bc9ccf0f33a4fdff7ec082061241200490980c052084a8c12cc3ed77327d0907b49c86073104dcff4ec080061241000490980405200488c10cc029653b6f1e19a2b2b2a52855cef7cee55b153dc3635042d1a9b5bbf7b9f3ea7597a48f177f9ecbb27dbe6bfdfb6bbcb185240b171f1e82b234a62955da6b8ca597a486156d96c9b05d3e63acfb6bbc9403a48f077e188ab279ac2af5eb63bca5dfb5ad976dd6c9f1fd3efbeefb7bfab082040903241480b03c2428c4aa41a8a1dd3529970dd6c1f1b436f94eda7bcab55bb5ad87695048d1e93cbbe6f973fa3f7d196f9bd7f8e7f3b1f4ff7f1f7ecfb559112f835758c2f3b1b4bb771b72ceba34194b9b97f8e7f330f4ec5f1e5c8fb000000b03161882b230a428550a408ca77d112f9b4150e4d1a134bb661d7eceb224110b1b0110a490202428441c5c8ea000000b03001080902024284408408ca36d1123190300a690a08431551c7e4ea77d1126194590e5b09134732c1f7ece936d1122190510a4b0902431041e7ece82341102190590e5b01034600c1e5c8e9000000201041080b0102420040a408c876d1126194100a490810433241d7e4e8000000201000080900004200408400c836d1122190100a490800431041c7e4e82241102190100a490000420041c5c0e8000000201000080900004200408400c8d79116d8bc37062d1a1f4bb771d76cb3559112d83435042d1a1b4bb771972ca382001498b823022d020e4a8570c548b20000009030210029020a42855084088257911240941106090813433241d76ca155d112d9345d0c1f1b134fb6e1b7acab0140009130590c1b03034684c1a4888b5dbf7bde7695758ddef3fbbe6f9f3fa7082061943201410982c2528c4a8c1a86d59196d83d7f843f3b1f4ff7f1b72cb3559112d83415040d1a134bb661972ca30000009030010009020242844084088214911210101000090a004314418724a255911240141104090813433241972ca1549112401410000908104332419724a0549112401410000908104332419724a0149112001010000908004310418724a0597a495546f96cb307dbf43fdf3abb8f597a494546d96c9305d3f43acf3abb8ddbfa5e59cefb6eb70fdfec3fff73ffbb082040100261482303ca400d5a201a8a5150005104790c33031b4437d132a88b51100050041104010213403641122883a361d5bdab7f8e76338f1ccdbb6ddaffe3ffdfffefff9ef63fbf9cefbf7fffffa361d5bdab7f8e76338f1ccdbb6ddaffa3d7d7bfe9ff9e763b2f1cc5bd6ffcffa341d5bda97f8e76330f1cc5b96dd8ffe3fbdef9efff8ef63f9f8cefbf77fffbe3d196f9ad7f8e763b1f0ce7b177ecfb409012f8256188262b1a08a730372ceaa34194b9a97f8e76330f0cc5b165c8fb000000b021618822230a0085102408ca62d1127984100a440a1008262157e4eae3d196f9ad7f8e763b1f0ce7b177ecfb010110982015040412030884210508a30160411502790c32038b140d9b289a8f0160410502590c12018314088b289a8d03d65307c0d91e12092314008d6bfcad0140001100790c32030b04059120888b41d0125904590c160b130c26a133acab0140001100590c12030304048120888b010000100011040002030004010008835cbe6b5656a071a9cef8f33f5e9a37065cbe6b4656807189ccf0f33a4e9a37041c96630650807109c86073104c8a340454900250140000090a10433640922402c2be5f5ecea212a40ebc982f3e5b7736403a495446a000a00698902f1e1a3306002e491642a010a006a8900d1e08130600204114022000200288100d1a08120602965316c0a012200a2810051c4b74264296535ec48012040a3018262c5b742600004114000000000200100408081006c2be5f5ecea212a40ebc982f3e5b773642be5b46c68012800cb0902a0e5b7724403a4944468000800490902a0e1a33040020410402000000008010080a0812048296571ec8a212240a2c18053c4b743602965306c0801200082010000c4b742442be5b46c68012800cb0902a0e5b77240020410402000000008010080a08120402965306c0801200082010000c4b742400004104000000000000100008081004c2ba5e58cea202a40e9c882f3e537732403a485046a000a00698802f1e12330200204010022000200288000d1a001202403a4840468000800490802a0e12330040ba5a58468000840e90882e2e133722c29016588c2202240a1c08273053643240901258042000240a18082730132422401000500420002002180027101220028200141888220224020c080530414032
  | 2 => 0x597a69f577f9edbba7dbf6bfdfbebbcf483a69f477e1c9aba7dad2af5ebe3bceab61f5bdbb7fcf7fb3cf5ecdfbeddaff096061b53379cd3ba3cb568ddbac9acf3d6fe9b773fdfdfbf7ebf7dddfac9bcf082061b43361c92ba3ca528d5aac1aceffd7f7fffdffff7ffb7f7ff7fdfffcffbfd7f7bff9ffff7ffb6f7fd5fdeffcff3ed773b7f1f1fb6beb6a73955deffcee080061b43161c92ba34a528558ac18ce7fd773fff4dd7f5fdb737fb6edfffcef094061b530594d1b83435684c9ac98cf080061b43041490b8342528448ac18ce7fd773fff4957f4dda737bb66ddffcef080061b43001490982425284488c18cebff7f7bffbffff7ffbef7fddffeffeff3ef77337d2b07b69cae8731d5fcff6eefed7777fdcb27b6dca7c7b377ddff4fe080061341020492982485205588c10ceffffffffffffffffffffffffffffffffbff7f7bffbffff7ffbef7fddffeffeff3ef773b7f3f1fb6bebea739d5feffeee082061b43361c92ba3ca528d5aac1aceffffffffffffffffffffffffffffffff082061b43361c92ba3ca528d5aac1acefeff7f7fdeb27bedcefcfb3f7fdff7fe7fff7b67d6d97fdbcdf3f73acfffffed3ef77327d2d17b4bc9e273184feffeec
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6eb779f57b73dfaf020000055abe5eeeffff7ffffefdff7f0a0008267fdffcefffffffffffffffff00000007ffffffffffffffffffffffff00000007ffffffff6eb779f57b73dfaf000000055abe5eee3fff777ffeb9fb4f000000045dcff4ecdffbfffff7ff7eff0a000827eff7bfbfdffbfffff7ff7eff02000007eff7bfbfddd17bf8f6d51e3d0aac982663973ca7ddd17bf8f6d51e3d0a00082663973ca7ddd17bf8f6d51e3d0200000663973ca74c9179f072511e2d0200000442961ca6ddd17bf8f6d51e3d0000000663973ca7ddd17bf8f6d51e3d0000000663973ca71dd17b78f6911a0d0a000824439734a4fbffdfffffffefff0553641fff7ffbfbfbffdfffffffefff0142400fff7ffbfb6ab759f57b73cfaf0142400d5a3e5aeafbff5ffffefdef7f001340167f5ff8ebfbffd7ffffffefff00000007fd6ffbfbfbffdfffffffefff0553641fff7ffbfbfbffdfffffffefff0142400fff7ffbfbfbffd7ffffffefff00000007fd6ffbfbfbffdfffffffefff00000007ff7ffbfbfbffdfffffffefff00000007ff7ffbfbfbffdfffffffefff00000007ff7ffbfbdffaffdfc7ff7cfbfffffffbeff3bf9f4eb279d543735caba3ca52894ab21e8edffaffdfc7ff7cfb0553641beff3bf9fddd07bd8c6d51c391a134bb263933c87dffaffdfc7ff7cfbfffffffbeff3bf9fdffaffdfc7ff7cfb00000003eff3bf9fddd07bd8c6d51c391a134bb263933c87dffaffdfc7ff7cfb0aac9823eff3bf9fdffaffdfc7ff7cfb00000003eff3bf9fdbfadfdfc7ff6cfb0553641bef73bb9b4ab259d543734cab014240094a321a8adbfad7dfc7ff6cfb00000003ed63bb9b1bfa575fc6b9684b000000004d43b088dbfadfdfc7ff6cfb00134013ef73bb9b4ab259d543734cab000240014a321a8ad9d05bd8c6d50c390013401263133883dbfadfdfc7ff6cfbfffffffbef73bb9bdbfadfdfc7ff6cfb00000003ef73bb9b4ab259d543734cab000000014a321a8adbfadfdfc7ff6cfb00000003ef73bb9bf37fd6bfbdffeff7e5ecb44fbd6debfbf37fd6bfbdffeff7a1c8100fbd6debfb337f563fbcb9eb47e5ecb44c1d4de0e8f37fd6bfbdffeff700ac9007bd6debfbf37fd6bfbdffeff700000007bd6debfb623750b53973cfa700000005182c4aeaf37f56bfbcfdef77000000063d4de8ebf37fd6bfbdffeff700000007bd6debfbf37fd6bfbdffeff700000007bd6debfb337f5e3fbcb9eb47fffffffc1f5de0e8337f563fbcb9eb47000000041d4de0e8d15152b8b4d50e3500000006210528a3f37fd6bfbdffeff7a1c8100fbd6debfbf37fd6bfbdffeff700000007bd6debfb623750b53973cfa700000005182c4aeaf37fd6bfbdffeff700000007bd6debfbf37ed69f8dffedf3a1c8100bbd69ebdbf37ed69f8dffedf300ac9003bd69ebdbd37ad69f85ff6cf3e5ecb44bad61ab9bd37ad69f85ff6cf35c35ad73ad61ab9bd37ad69f85ff6cf300000003ad61ab9bd37ad69f85ff6cf308248823ad61ab9b0c80294042001008fffffff8429214040c80294042001008fffffff8429214040c80294042001008a3ca5288429214040c802940420010081a134bb0429214040c8029404200100805536418429214040c8021404200100800000000408214040c802940420010081f536fb8429214040c802940420010081a134bb0429214040c802940420010080aac9820429214040c8029404200100802881000429214040c802940420010080a00082042921404088009404200000805536418421210002405202038009304fffffffc108c44642405202038009304faac9be4108c446424052020380093040aac9824108c44640400200000001000fffffff8008004042004000008008100f5fff7d8100840409148860a848c2050fdfffffaa541a1110000000000000000f5fff7d8000000000000000000000000fdfffff8000000000000080000000000fffffff8021000000000000000000000fffffff8000000000000000000000000fffffff8000000009148860a848c2050fd77effaa541a1110000000000000000f55367d8000000009148860a848c205018134bb2a541a1112004000008008100f5fff7d8100840400000000000000000fd77eff800000000222e8407092ae1c2e5ecb4499c68c358222600050922c182a1c8100918284248222e8407092ae1c200ac90019c68c3582004000008008100fdfdbd78100840409148860a848c2050fdfdbd7aa541a1110000000000000000fdfdbd78000000000000000000000000e5ecb448000000000000000000000000ffecbfe8000000009148860a848c2050fdfdbd7aa541a1110000000000000000fdfdbd78000000000000000000000000e5ecb448000000009148860a848c20500551241aa541a1119148860a848c205008ac9822a541a111c0008880014604b0fffffffba2300b1340000880014204a0a3ca528902300a02c0008880014604b01a134bb3a2300b13c0008880014604b00aac9823a2300b13c0008880014604b00553641ba2300b13c0008880014604b00553641ba2300b13d148868a85ce24f05c35ad73a561ab13c0008080014604b000000003a0200b13c0008080014604b000000003a0200b130000080000000000fffffff8021000000000080000000000fffffff8021000000000080000000000fffffff8021000000000080000000000fffffff8021000000000000000000000fffffff8000000009148860a848c2050febdbff2a541a1110000000000000000fffffff8000000009148860a858e20d0fdfdbd7ba561a3118000800000040010fdfdbd7aa00001119148860a848c20505c35ad72a541a111
  | 1 => 0xffffffffffffffff0553641fffffffff6eb779f57b73dfaf0142400d5abe5eeeffffffffffffffff00134017ffffffff6eb779f57b73dfaf000240055abe5eeeffffffffffffffff00000007ffffffff7fff7ffffffbffef000000055ffffeeeffffffffffffffff00000007ffffffff6eb779f57b73dfaf000000055abe5eeeffffffffffffffff00000007fffffffffffff7ffffffffff00000007fdefffff7fff77fffffbffef000000055deffeeefffff7ffffffffff00000007fdefffff6eb771f57b73dfaf0000000558ae5eeefffff7ffffffffff00000007fdefffff7fff77fffffbffef000000055deffeeefffff7ffffffffff00000007fdeffffffffff7ffffffffff00000007fdeffffffffff7ffffffffff00000007fdefffff6eb771f57b73dfaf0000000558ae5eee3fff7f7ffeb9fb4ffffffffc5fdff4ec3fff7f7ffeb9fb4fa3ca528c5fdff4ec2eb779757a31db0fa3ca528c5a9e54ec3fff7f7ffeb9fb4f0aac98245fdff4ec2eb779757a31db0f028810045a9e54ec3fff7f7ffeb9fb4f0553641c5fdff4ec2eb779757a31db0f0142400c5a9e54ec3fff777ffeb9fb4f000000045dcff4ec2eb771757a31db0f00000004588e54ec7fff7ffffffbffef020242855ffffeeefff77bfdfff7dfbf1a9b5bb77bbf7eefffffffffffffffff0753669fffffffff7fff7ffffffbffef020242855ffffeeeffffffffffffffff0553641fffffffffffffffffffffffff02024287ffffffffdffbfffff7ff7eff1f536fbfeff7bfbf4eb379f573735eaf0342428d4ab61eaedffbf7fff7ff7eff00000007ede7bfbfdffbfffff7ff7eff1a134bb7eff7bfbfffffffffffffffff1a134bb7fffffffffff77bfdfff7dfbf1a134bb77bbf7eefffffffffffffffff02024287ffffffff6eb779f57b73dfaf020242855abe5eeeffff7ffffefdff7f1a134bb67fdffcef7fff7ffffef9ff6f020242845fdffcee6eb779f57a71df2f020242845a9e5cee7fff7ffffffbffef020000055ffffeeeffffffffffffffff00134017ffffffff7fff7ffffffbffef000240055ffffeeeffffffffffffffff00024007ffffffff6eb779f57b73dfaf000240055abe5eeeffffffffffffffff00000007ffffffff6eb779f57b73dfaf000000055abe5eee3fff777ffeb9fb4f000000045dcff4ec3fff777ffeb9fb4f000000045dcff4ec2eb771757a31db0f00000004588e54ecffffffffffffffff1a134bb7fffffffffff77bfdfff7dfbf1a134bb77bbf7eefffffffffffffffff02024287ffffffff6eb779f57b73dfaf020242855abe5eeeffffffffffffffff00134017ffffffffdffbfffff7ff7eff1a134bb7eff7bfbfdffbfffff7ff7eff02024287eff7bfbfddd17bf8f6d51e3dfffffffe63973ca74c9179f072511e2da3ca528c42961ca6ddd1fbf8f7d71ebd1a134bb7e3b73fb7ddd17bf8f6d51e3d1a134bb663973ca74c9179f072511e2d0202428442961ca65dd17bf8f6d11e2d0200000443973ca6ddd17bf8f6d51e3d0013401663973ca7ddd17bf8f6d51e3d0000000663973ca71dd17b78f6911a0d1a134bb4439734a41dd17378f6911a0d00000004418734a4ffffffffffffffff07db741fffffffffffffffffffffffff0553641fffffffffffffffffffffffff0f536c3fffffffff6eb779f57b73dfaf0342400d5abe5eeeffffffffffffffff02134017ffffffffddd17bf8f6d51e3d0213401663973ca7ffffffffffffffff02881007ffffffffffffffffffffffff00000007ffffffffffffffffffffffff00000007fffffffffffff7ffffffffff00000007fdeffffffffff7ffffffffff00000007fdefffffffffffffffffffff0a000827ffffffffffffffffffffffff0a000827fffffffffff77bfdfff7dfbf0a0008277bbf7eefffffffffffffffff02000007ffffffff6eb779f57b73dfaf020000055abe5eeeffff7ffffefdff7f0a0008267fdffcefffffffffffffffff00000007ffffffffddd17bf8f6d51e3d0200000663973ca7ffffffffffffffff02881007ffffffffffffffffffffffff00000007fffffffffffff7ffffffffff00000007fdefffffffffffffffffffff02000007ffffffffdffbfffff7ff7eff0a000827eff7bfbfdffbfffff7ff7eff02000007eff7bfbfddd17bf8f6d51e3d0200000663973ca76eb779f57b73dfaffffffffd5abe5eeeffffffffffffffff00000007ffffffff2eb771757a31db0f00000004588e54ec4c9179f072511e2d1a134bb442961ca6ffffffffffffffff0aac9827ffffffffffffffffffffffff02881007ffffffff6eb779f57b73dfaf02ac90055abe5eee6eb779f57b73dfaf028810055abe5eee7fff7ffffffbffef020000055ffffeeeffff7ffffefdff7f0a0008267fdffcef6eb779f57a71df2f020000045a9e5ceeffffffffffffffff00000007ffffffffffffffffffffffff00000007ffffffffffffffffffffffff00000007ffffffff6eb779f57b73dfaf000000055abe5eeefffff7ffffffffff00000007fdeffffffffff7ffffffffff00000007fdefffff3fff7f7ffeb9fb4f0aac98245fdff4ec2eb779757a31db0f028810045a9e54ec3fff777ffeb9fb4f000000045dcff4ec2eb771757a31db0f00000004588e54ecffffffffffffffff0a000827ffffffffffffffffffffffff02000007ffffffff6eb779f57b73dfaf020000055abe5eeeffffffffffffffff00000007ffffffffdffbfffff7ff7eff0a000827eff7bfbfffffffffffffffff0a000827fffffffffff77bfdfff7dfbf0a0008277bbf7eefffffffffffffffff02000007ffffffffffffffffffffffff02000007ffffffff
  | 2 => 0xffffffffffffffffa7db769fffffffffffffffffffffffffa3ca528fffffffffffffffffffffffffa3ca528fffffffffffffffffffffffffa3ca528fffffffff6eb779f57b73dfaff7fff7dd5abe5eee6eb779f57b73dfafa3ca528d5abe5eeeffffffffffffffff1a134bb7ffffffffffffffffffffffff02024287ffffffff7fff7ffffffbffef020242855ffffeee6eb779f57b73dfaf020242855abe5eeeffffffffffffffff1a134bb7ffffffffffffffffffffffff02024287ffffffff6eb779f57b73dfaf020242855abe5eeeffff7ffffefdff7f1a134bb67fdffcef6eb779f57a71df2f020242845a9e5ceeffffffffffffffff02881007ffffffff7fff7ffffffbffef028810055ffffeeeffffffffffffffff0a000827ffffffff6eb779f57b73dfaf020000055abe5eeeffffffffffffffff0553641fffffffffffffffffffffffff0142400fffffffff7fff7ffffffbffef0142400d5ffffeee6eb779f57b73dfaf0142400d5abe5eeeffffffffffffffff00000007ffffffff6eb779f57b73dfaf000000055abe5eeeffffffffffffffff00000007ffffffffffffffffffffffff0553641fffffffff7fff7ffffffbffef0142400d5ffffeee
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x68081800002504100000122208000009010a000004808380000240418000012020a000009010400000480818000024040800001202020000090100000004688180000230428000011820e000008c10500000460820000015041000000a2214000005110400000280838000014041400000a02080000050103000002808100000140404000009a20a000004d104000002688180000134408000009820a000004c10300000260808000012440c00000902140000048109000002408380000120418000009020a0000048104000002408100000120404000002c2080000015104000000a082000000484280000024212000001210700000090830000004841400000242080000012103000000908100000048404000002221400000111090000008882000000404140000020208000001010300000070850000003841c000001c20c000000e10500000070820000003840c000001c204000000e10100000068850000003441c000001a20a000000d104000000688180000034408000001820a000000a10a00000050848000002841c000001420c000000a10500000050820000002840c0000014204000000a10100000048820000002440c000001220400000091010000004085000000204140000010208000000610a00000030848000001841c000000c20c000000610500000030820000001840c000000c2040000006101000000288500000014414000000a208000000510300000020850000001041400000082080000004103000000108500000008424000000420e00000021060000001082800000084100000004206000000210200000010808000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x2c4610200016140804000b09041200058482050002c2410200016048810000b02040a000580e2040002c069050001602480c000a9a040e00054902030002a4810100015230828000a81c414000540a2030002828902800123508100009128408000488c20a000244610200012120824000909040a0004848204000240710500012038814000901c408000480e2030002406905000120288280009014406000480920300024031050001201880c000900441400048022030002224104800110408280008820408000440d20a00020241028000e250810000712040a00038502010001c241028000e120810000702040a000380a20a0001c051018000e02480c000700c406000380220a0001c011018000d3408140006928408000344820a0001a241038000d120810000682c40800034122040001a061028000d03080c0006814414000340620a0001a031020000d00882800051a84080002850201000140b1020000a0488140005024408000281020500014071028000a038810000501a408000280620500014031020000a01880c0005004414000280220500014011020000a00880c00048a040200018d42040000c4a10200006240814000311840800018162040000c0910280006048810000302040a000180e2050000c071020000602480c000300441400018022030000a021050000501080c000200a40a0001005204000046a1020000234081c00011a040a00008942040000448102800022408080001118408000084d20300004241048000212081c000109040a0000848204000040b1020000204881400010244080000810205000040710280002038810000101a4080000809203000040310280002018810000022820800000d410400000688850000034441000001a020e00000d0105
  | 2 => 0x8c01201181c6008120c15b84a090608d9120903056c1282898527059450c11380689060898154d03054c0aa08182a6051230c293028824614981441130a4c0a20718526051034c29302880461498144023054c01a2418517514350c10b268120606593400d3052c9a00118287958034c103c4a0906081e120943040d2280498186894144c28344809060a1a120903050c9a02418386490040c0c324801a6040056404204002b0689020015814481000ac01c408005600d204002322410200119010810008a890412004540420a0022a0210180115008814008a1a8408004508d203002284610380114134814008a09a406004500d20700228069028011402880c008a0124060045009202002280490080114020814008a00a40a0036414204001b208102000d9020810006c8084080036115204001b04a102000d8244810006c0a24080036002204001aa24102800d5020828006a8084140035404205001aa02101800d4250810006a0904080035014204001a801105000d024080c006809040e0026051204001300710200098034810004c00c40800254102030012a0210180094144828004a0a0402002504d205001282410200094038828004a01a414002500620500128029028009400880c00480a040200240482070012024103000901208140048090408002400e20300120069010009001880c00480044060023048205001180110500059450810002c12240800154d0205000aa6810180055040814002a012402001448c20a000a228102000510488280028822414001440e20a000a20690500051028828002880441400140022010009a261028004d13080c00268124060013404203000900410280048008828000d1284080006848204000340690200019350810000c9184080005890205
  | 3 => 0x338069286095c36410304ae1b20418257019230c12b8068906095c03412304ae01a051825700d018c12b80680460958024503018e8904a18246448034c2a322400461518230483078c01a24183c6009134c0e300481c6071802406303
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 128)) 64 (i % 128)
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
private theorem wireChecked_224 : ∀ i, 224 ≤ i → i < 256 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_256 : ∀ i, 256 ≤ i → i < 284 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 28 256 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 284 → wireOK i = true := (range_split (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96)) (range_split (range_split wireChecked_128 wireChecked_160) (range_split wireChecked_192 (range_split wireChecked_224 wireChecked_256))))
def wireS (i : Nat) := if i < 284 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 284 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 284
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 256)) (SW s) (j % 256)
def SS (s j : Nat) := stateWires wireS 9 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 9 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (_ _ : Nat) : Nat := 0
def idxH (s h : Nat) := let p := HAt s h; if p = 0 then NN s else p - 1
def CBW : Nat → Nat
  | 3 => 3
  | 4 => 8
  | 5 => 9
  | 6 => 11
  | 7 => 12
  | 8 => 9
  | 9 => 3
  | _ => 0
def CBM : Nat → Nat
  | 3 => 0
  | 4 => 15
  | 5 => 255
  | 6 => 1023
  | 7 => 1023
  | 8 => 127
  | 9 => 0
  | _ => 0
def CBD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0x6
  | 4, 0 => 0x816040f78120e56301c0d0c32942cae
  | 5, 0 => 0xde858102a2b000001edd878201e070280000026cc4000026bc2812d0e4c00020300b0b81020780004bdde4001c025d40008005cc180c020581c20020402d71000180002025bc000402028001002020016b03000040806018040000000180cae808281006566af45084fc0c04024b4112906000001a0146c10060c00808020100808000246410060200a2a180144c08068882a1efb0c03004027cbdc2002023bc18df6c811aecf0233400c90101808c5062f57612032cd5a06548081c0a012640c000023d1a0001224040a02008040242818047d011b428060119cc6060100000022e80804062d954a6020200810000107004492081004040100810020101000081f810040a010182431138940c0a0101846210f838081b0b8380022000101415
  | 6, 0 => 0xcf0402008018000093bb008ecc0100075ee940239f7360200002001c03802000004e65ca80271601802004018de5b98026d6d9401010008d7c06000008048030080400c003016004008000086b2029a3b3f66a020010326620080800200c0080200c00800995808636c640b02e0100100a01c004020060080000980730f004020010020040318681000c050053090040300100200c00009002004031838065f6bd4030020000e00500201c00800004000008040065e2bb57580202000974802008020130005c20100100c00403001018040b7d6ead3008041618200040980302c0040100100856200955a9901ca540000605000806293008a440128d0180500128b5020013ca77014008050084e60280026d0040113580801001133802004001328000080093180a01400800259008030012510140180101648201801000452020040020100491382601088c010040000090c81240e80400008004010000043f60100900a0307acef802068080ed8063aa0080400600474c01008020010e0808376008db802000058cd80e3320180101a32a63c0018b01460c060023020080117b000020b980c0105b4051672ca0580615b00401809004014008a98000145440114f018000a580226a4cc0100c24e0080500200c0080a00202c4740100003846c000020180188b9130040100c004222424071070240088281800802002008202008090020180007a80e1de39c03008004374070020080000302419e0086680200c04801002010010010c900031c000061460000100213a26c030000040080b00602425c468061122043f802020008030770041c40100400803001002008020368040d2010010020101842f800000040000040140101b0000040080001e00014400004004008228020000082080e0620bc1580a04e0080000a004010030040100100200e000008040230140080200a010008010040080001600200c06010802
  | 6, 1 => 0x1c123ce804f2201bc680200ddcc050020000500b01808403000769ec200baf80e07c0d00501a0dc13bac806eabd24000060440039980e0000281d00000dc9c0c7210140182d00606dc7f8380a00c0080300600409b82800028068037030100183a00a009c04016ffde20100300e01800373eddd9fb1c096bf00dae4090040100580d0060780035a836d620134981c005a240000c0000d00700401803005002cfa0002800005406801679ce20033780201c0001a0320100080200001d9b4000000081bb35e69008018010000000000e00004c0600a0080080081102007598f2c80e02005326e390058a70d84202d8540161300401840000065844030240017eefcdf70080482700cbca010060000040980002800c0980501e01178c0100001177c0301a005774050000000480200ebb774c02008b8e0a8145c500406ae0864010048020120440483201ab7f6dedadb3010012d8dad00d6ac100060056740700cb260080158f00804805002b12070090020380200158303400abf808008018080080055ec0857904c020010000400080056300958401547a460280300ea0a0300302600d40c010009ef3c4030009c601a6d80a99e0100a0100000200300498e0000a00c01006807006010042608080200000a006010008070229520080700e00c0125380494a0425182c0100180d497000010020009260580a0020380080149100c0281000491a0724580c0212264380c00802a40c7f8ae0080245189e0280400000400a2680400112c02012015114060020000000405e00c0000143f87a06000012004070000100000100601a0080380003a00804804008008098070020150ec070140080580200001c01800014010008080040050cc000180280b8000040150b40142583e0400041d0040320d80a04c01a0980481a00802012018041fd81e004020010100000000f3f1010028050087daf8c0000c7c20480e00c79ef34023c3
  | 7, 0 => 0x46500e00242503200200c02600400400c40d40500204e0040043ff0000040040060143fb00c3ef0060040023eb00e00801000800600a01c0100020100140003d300000e01c0060003c90060060163b70020020040480283b33a90080060060000080063a103201202639d02c39300238300a00400a01600437f05600037900a37100800801600400c00600601400636d00400236900a00800000600200000000000235d00600000635100000401400c34700600401400234333732f00032d02601000c00207400600400000c00232b00400a00232731700601804430f00200800030900c00c0023010042f72e700400200400c2df00a00200001000602800001201c00601200200601a00003000202400400200200201000a00800800400402800a0100000180002cf00e00200e0280022c70022c500200800a00201000401000c00a0082bd00201a0022bb2b700a2a700628300200200800627726900200600426500c00600600200200201400200800201c00e00226302800225d00001200000200400801401e00200a25500600600800200401424301400800c23f00c23d00422d00200401222500201800600000200801800802a00800201021700c00200c00200000600800020d0080020062052031ef1e900200200c0000000001e31df1d900a01202400201401c0040040061cd0001c100000201000400000c1b10120060040141ab00e19b00218900218700218301200400617116d00600816b00200215714f14d00200c14b00200200202a00400000200813f00613500a00200404000413312d01400400200212912300601c00801000200201c00a01200a00a00c11910701000e0f30040020420000ef00200400001c00c0ed00400a00c00201600202200a0020020100060040020dd00400001c0040080db01000a0cf00201800200800200400400001200800c0560b500400609d01a09500208d08500602c00c01000201000807d00207700200200a05900200c00400400405700801200005100a03300602f01200401a00200802d00201b01500600400800200b002000003002
  | 7, 1 => 0x400408082f02400e00c01600800203400401c04401400000803482b00400082500400201600600601a82301000800c01601404681f02200a06e81501c04a00280b01880903880700200202003e01080580301480103c7f902e0047e90000100020400167e50380047e301e0527d902a01c01a0380040120200120000167d30000060060147cd0580120080020007bb0007b300600000e7a97a700405a00200401e00000a78b00400e04400000200a00000201402a78300403401a00a00003a77d00c77b77300477103e01200201675d75b00401205201800201400000004c01c00400801800275901000000202200e00800674b03a00802401473b00604201273302400002c01200600201a03000800801872100a03002406800c01000870f02601800070d7010026f901e6f100600400607605e6d900000402e0180986d36c902200800800001001e00200600400c01c02400001402200000a00400200801003a0066c300606403e0026bd0186b96ad0460026a56a100600269701001800000000669500c68f00000201a00000804000067966d00201000000266b66700e00e00000001e00400400600200603401665301000400006600000a64f64b64900400002a00264163300862f00462d00061700c00000000c60f60b00202e60107800c00c00a00007a01400200600600e0045ff5f700a5eb0285c10125b95b35b101000600a0020020040385ad0340240020040085a759f00802401e00000058d00658558357f00256f01c00800c01200256b00e01000000c00c02a00056700e05002600200600401400200201c00600a00400600a01602400600c01c04c00600001201000255d55700600c01400200202006401000200000400055554100202600c03602c00400a00e03200200e00800c01801400400400200400a05200653f52100200200800000801601400e01601a51b00e00800201800400000800400051700a00200000a00000a0024e100c0000064d900c01e03a4bf0164b900600200a0000024b34a501000200648300801047900c00a47700447301002600400047146f
  | 8, 0 => 0x87d0f030581014010481082858282909184146006040a84016031d00c020a0b81c027b82040f5053a5aad10506196060000030140425c043e499f408650117c04530101096080a000923d1d8087020040a41c210005020020f8082c000200010000a808260c01040000c01020080e000340408030500802000301000050100a04130000402008080402030780400
  | 9, 0 => 0x6
  | _, _ => 0
def CBAt (s i : Nat) := fld (CBD s (i / 512)) (CBW s) (i % 512)
def CVW : Nat → Nat
  | 3 => 15
  | 4 => 15
  | 5 => 15
  | 6 => 15
  | 7 => 15
  | 8 => 13
  | 9 => 9
  | _ => 0
def CVM : Nat → Nat
  | 3 => 3
  | 4 => 72
  | 5 => 597
  | 6 => 2681
  | 7 => 2951
  | 8 => 364
  | 9 => 2
  | _ => 0
def CVD : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 1, 0 => 0x0
  | 2, 0 => 0x0
  | 3, 0 => 0xbc7761300005863
  | 4, 0 => 0x6018b6d3717ab3c58cdbc2f886927180007ed493db11f587dc470933eb25a4c42e660001d51d67c000159d6ce88000a6fe5c06b390000c1297fd2d910000c42e5cacb8ca4c76dc2fd82c3f623ec45a5cd8b94dd3eacc3814526d17144998eab000061092e13355c0005666b95cdb3b1010000acac00000006238c4145c4dfb3e1516dc96259260e206
  | 5, 0 => 0x939c13cc30f00014d76985848f246c000301f30707efa5cf303e1d0500000001d5cdf9cc89a5c469addcbe19976ea1ebd1718c1ec00031914887a5cd22340002b69c0054b34000048cc078463edfb00007f68747698b0000b81b6fb6a1fdd846a5f238c000606b000188915bc02623a3000000005a359de94cf2ce32f1786320000ee23533c0429344000535124400000e925bd096e4fe7a9848000a6d400029b749b4497493380000000c01f23a2b270000000182c64a65fab04d9851413b9715c40a9326dec84a800018074b8d4328a5de00029745fbd8a9b4d0ede352de0000d83526d170100005cec0005c2700012304000537a28854cc4b94d2d591c175b6c52599056b5235024be027b7a80002a10454aa5b77ffc0002316a66a00022bfe011c14a2aa8b8ad2dbc1aa0002ef419a6000188e9265d2e2a6ab4d99277173856d80000b8860ddc09973fb122d2e8b5860002c3788f4000115b62bb80002e53234b1ae24efc458000306231ee00005cc29b52b79000023b4000000011894c02d65e09100014d24000623600000000134198391756dae96559f4b3c09abefe8827900005cd25a63fa54d174d5af1600007ea400021898000a6ff80f6a1e456271ce000301bc1b091db80c2f3adc50092f801400024ef000167e800000002e3d26fc1240000bfba3eb6a15489e00018fbc0005c78000188fc0000000c1445c262b980008aa367992cb59dd2e237f5297a60bf756c0000b9e5f6ac0592eea5c260cd798915d2978d2c7c36e12ed250e23da5f97fc6ffcc8efb14d4d7067e604cbf86a57d92056792e814c86e4edfcfa5fd7e555b0e223a80b233a978df138a93817ece7cb42c7085c5f03ae032acf9812248153568adc5cd720d88f32e77239cb8d45672e4d4c8ee50e1b32e280942fedc616acd409a70dc52f82331816c550d4d719fe2efde620ce584d45c06ff81709c54981b81123c099ad25ca0b980245c185822ea02c5779147225d5a797107af65cf4a2e970c2438fe02c4b97257a438126d91d314c456748ed7a5e1e2e394beae5cdd1804c29382ce2e17e33d651cce85620fb7fd0c4ce84972c152b623110bdf86754ead8297a249e09805c4703d2b64a856ea2edecd90a49954ced5a68495a63d8baecead2d12e677f80b4ada0096fad4d41a8c8de83665c6a4ae5fd93d0f74c303ba055bfd893e9c63d33604c8d176776e044b8d37a5db67c8c8a6530c9e1ef84a8a5bd1d7f0086203bfd982ba40008df7b057c19783d327091367b047c172dc3e0125467e24d9b2e523e6194c960a69451c213f6080094567bed2e24efb8db4df1de9618fbc75859cb95c91f
  | 5, 1 => 0x297cd9c1a6b174b311000002e5d803e9ba24dcc0ca000126724cc0000000000016c4000000024595c75b9457298241800000016bcef63c57f86125c5091480007afa0002d4d16e3867c5c2248404817ab85ca24710410bfc94b99fb7146ba6f2488d2df5fc5048633ee45e0245000182400000000b8994cac000024e3a2a0000b870000c2929610a38d97f28e7646000017344d445cc8000000091f40002b885f91
  | 6, 0 => 0x1dea5b361598c514bea2a3511104789dbae3f013352eaa69108ec26b532044694df29acd303af828c5e4d9475414e0f2e9af9b4549e8c3115c064b02180906b41ef1d2c5f13127985200d6603a9ae29ae22568a8ab1f5b8c534e10cd14d4f5ea2c167214dd583753f21d0e8cc6985081160b466e9450092b04c0e0d61d3e04192474d0a7dc8a1a10f2f1ec1bd4eff146c13344a04eda0932be1467ce08204ec0068632b8f46ed6d7887629717641922e581007ee02c33b9c13d4f013d760f7d80b94448ae863c8948975c199209208c6bd208696a1cc121b2318ab2e0801350d323a682c3c215a5fd00e25f9c9c7c3d804dab7a8137c8957d913170a2bc56c4bcef4bc0d911ad28b696d997e836d27902aa60291d3703037f6d404245e8edc4190856dffa43aa5c920c515e8006eb00424997ee068a11ca4570801a6b2f67021fa3a2a7013f15bb59759438cf65511a28106d543b388cf0c4ba5c8e36c12c825a38de3be40c6541a2fb0dc95c0a38341ddf507e1698287616f4b8502f0a5b932e1058ac254270790c0d996cb7e1aef0106f0c1d364038ef571239023a145c335e462c04058a481d8591425c02f2092c12bb7081de83b552d79d1c65dc4f1191ed2f197eb267630e0a8c0492794a984c8be84c34d2a45bd3442d1a5c55ecb907007209af29aad5cd16449908196c4f07b7c28b21a152cc610f4b6e47890037b56ce91b9241ae3c96a5e6989c14060994dfe7da28971036a2cc839025c5c62462d964338647547b5910ba0621652b1d163d45519e4030586cb42c5a5e809863648aa01da69eb9184b05ea8469c1025e2afd4456126934bb31c571c00b8e9f01d4a69d4bbd9c6ab9a150c997c1fb01ab04f63c08f400413a6b52ffd339c57933150db0134223c51627ae5b8c0a0a2b9aa222a825340935e09429bc03d3a5e4a54647b9d738e90cb2d9630aaa3da14bf51860250a6e122809500a9514565a6185c250b56b0cbc4157d36c339e5f0d2880fc04d380fb819b13ad09b64e7ea0f5356a82e40fe2d817e0463a09e54023608004ae05cceb3d9c84c8be8c1fd8a7c604e3b6405d02694e880fcd22496d60e434d219e9826a08d8b028cc2cb9b3a7809ddd9e363e831d2ff18344ac704ab508933e0a020482746e0e63d2c2d5e3b5876c46c2a6d34c74a2cc8f0094e09ac124c34805d0f9c453c1b79a6ecf980e9b19a357d609ea8d78ca29d274d520c1ad2c14b0138052d53661146f72c762199ea5ea970c52ed3272364e0c06f582f18320ce109e72fbd51a2511c27f59fe931cb1d3033d337c0d64b862344bcb086097d88188a01c04e8ec4eb5c99a2bef5e041543062
  | 6, 1 => 0x57817303f31df8a2f4000029b09ca8810945222200003b4168f2007000109100000021a6e25f59c14d3480001371204f847e00005cef0c380006ee93d6c13300000000ae6800003c2910f2ec4e390000a6e80000b2c3da8a8747994139b1ee19fc130127b5326a6c82ae2973321900323b393c9d362646609dc12108db600aa83e78b08546a485b018760a545f4e407a0c412a761263b2ded3446206634dad34482769ddb4de29ab907ca6db299d7cd3211004851d4b93c76204eee40095eb396061256500a30e8d1517393d1850183062ca2e677fb2345e6c0d11dbe28989346570062129759bb93ef1460071a08f07501af7475f0e6474e943684d0a0f4460e9afc1a669b94d08423015627a2f4e917f0264a6ba293a187d369652620f653530192422884ccc482db2ec6050dc6cb58d4ea6230c55384a8080f816a4468ed528568be0e8d1e71619150d5fc9d9fa2e492f1c52d0d05a5d94bf4bbcd42457146bd91709d053a8a886d4a7b616a6ae974294a52554a4ac881966258809ff4d16060d300ac2c098a5fc4fde5d74a0fad66534c67111b80ede2fb53b314db476795baa6a20d713b8b21a0014a7969a6cfd204baa95def0381db78c0536de43f1584a0dade9b1974b084c974585bc89f60c059a477127bc8ec95bc00a0d3740664ce8463cb8d5a6ae052db9638da04b74d8e13acdcb7bd2467649924722b0a2a88b4b1d3ca6e6cef985a3e1f167ea2c6df1974056e25f9aa1f8ec59e82f60e9a7e003592af050b3e976d43f4cef9c7b22c5031b4cbc027139f97e54dbd3ea49ca9e8c74945351d114f30a454532536a6d72e0b4537b6256721501886f8efb47203142761173b037f3c22968534706f85aae9ada23f02ea505e6fed6230009297e2a1c9872da8ae7c90ec99aa69242664fed9ce844ec3f40b1265f571b230db93040007ce88208d019f304941102790b38491035c429a11d3005014d609d4d3668e9cbe08b97c1a650eb3e00eb7817c140b3b6ccf653667b70adbc193826b057e062a34b498a049f5041e04a8a6676a41e08dab39551068bc0b76d80245a6dd7a9b3011b7bd7585012f087709486626b7e32fda58e28dc0c81453155b2061ed6c373099c4fa1c03138aa5a0122448983e604fc740812704196c76dc1c756a33f096f4d994b5369aa6c00950cc421f2332a9170e8a0aa0b8ccd1d27dc9d102e72096022991a25c8e09da9b3370c09ab069d28cd324a5b4dce9b9a008402c6231aaf284babf9e3b41edabd86abfc5a2882b105c459e095c14e498d63bd2f20b6659d6504ebedd71e800807ae9150b8d889a0930185e3b5c5621b454d9e131288f
  | 6, 2 => 0x71e60001112a65a1cae0000b42432e67020001f37c6f470176f2911884271dc52ed4000027ca6a4714018c0000081a000013400004eec0934000002400005c41406d2c330000001f24041c068a00029b521d208b888a803084ba11bb4d48000000006594d8efe58304615d4dc80c6903ba6cb1d7400000000000dd2403fd332084c7ada4f48000a6ea0c08b84000000010ff000052fe053400000001d3c2034099c000000015723b24b952b4d866528fc17e04ae701cad140e000006432364698684be000005c545882af18b6f69296f8cca40ded57d49496d3864e00027d40d0743a20000520d34aa5b82aa4b9d3a39a5a04fe81f330d06be400000000000337e743c0000304a69000017dd3dd1000006c026480007bd54c32b828706483800029b580000000e9769a381c37a3e0da585d52fb331e74180c0b38128a0000051b00005f468852982aaa011a45c808df4760c08d5768407b69f626400001820000000123fe9ab288400007a8c000129497882904156e17750222a0c0002ff4b7d94dce9bd0ca41b523b94000297b613f4b301e213cb0000bb5c53cb8e507dc00020d0826200003d440005d0658020f3e3cd0ce675aace3518e969509410cd40005496a5b8be113b956020000663a31c800000000b2877f12b9491a881c523534a0000000020c10793a502126e5b800000014d369bcafb8202009e08cf802c00014d14000199b000107ce0fd80006e86120400002de53e43b18b4b0331570ebefc000000200008e20d7716cd4bae0bbd91688e704a03272995881100012910a55b9a3a58e7301c6fa478103f4d4c54b4eea00014d1c0000d876687235911283fc03295c99e1eb39d2e08c06c00025de000000029a680009906913423f96af2d040000e8702514a680001855c7440000cef079db14214e609700000000000021c982a8000489c1055c778000a6ae8090000000000000000788827068f000007672b6160707bba664b8d333101382951e077a66074ac000199f02d54d825e0d2ea5124cbc6396000000012950f3c00008320c6b455fd34500014d18cd252da06a4c0d9b8280005151156400002e5000067790d252c195600001c02af9b271411108c132c90000b1169612b4e08d40001611800006ea00000000a253d107458000000001f90cf052b99ab458a20cd44184145830294c0002fbb000059200001d160000ccf48e0288600000df21280000462f4bc400001550000000142553092d620000000307c27c2337c63da81b616a000000000a3049692d903bbe4500005c5800000007030000245c000023128be0504907e0000000051c8000000144e454dd40c
  | 6, 3 => 0x33700004a3100004fbc0002894033c987c402d31104b4000000052cd0910000076143d7a87a0049a2013d31e7d4d450fb025114c05f3dc12531646040b5400000000c61096a98b8447330e0001ba0000000009255b4d17d25f7c000016f0f0500000000829cc09a6e000019cc973ca5eac8540d4a5d1a6e8ddc69aa9e5b05e94d511cf38f802ce10b08c6b23d599210d6cf78000143a4ac5e8b3772b3ba00029b122ca00012d85b1dd3df09ba665646e355128965ffd8098000562e00000000eca3a9051200db8000516ebe58000000000014d201a8b0817e462a6cb8bd35a7b214bcd02397f21502127012d1e960000ce70000000006bb48b80000d953d0e0000c4a8000ab4433929b400004af358715a300003369556400000000000000000053120988e0fd3f5a384235acc6c000573f0e1694340de3daf2e2a09bd4530180a5ae0002b59ce268e73263a3b880ae676f347c8d000001a357fa52efa80c4098ae65c05220104975031e91000000173bd94104989000095001ea04b100000930000540e28513ef544321c7084000010390737a5f111ae9ac16f120ea10e984282563a047ad812b99a504a002419d2000004f443ee4d7464704c56fc800001af0000000000000005066a0c80003d980000093db90ac2a83960002a074f46a5c23a40840146684b052025790ede00e20001c6bcd9c230306911d1825b64e0b85800001b4715e217a0e396bb4972adf8828cf6e689b4f548221b753a36740e971bccba6c358e82558000705094440cb2b99782e9f5425e8000a2ba5c7421e605744600984011b8d17fc94d4847ba83f14e0812c00004bd513c5a989b68000921e38845204b34273b4df69880aad94d13f440002531978206b000010778610096e9645372096a309e0c2029ea6e623dc5464bf10000f4d1e9580004a7e0000b7adfc91d916fb86d432f7bfc80000000431548e446b563e3dbb201b4dc8000444a00014dec000278746c4b5ec00054a43a7c000256e1ed96e935110000531d0000e0581910000917e00021b56172002f4c6dc888000048e000194a08d8509800029b48ef9145e103699c4754501f4d910e6000060040000000371d11122889c15a1d5a6a000029a8a5cc04c90f6c00030fd1e300ca64ea10420000c8515a15356059a92741f780004cb2052c0000aa90992e7dea09336e04f54d880000000a6f54c0d972c1d200004f522ab2b65000005321880000a57251590f1b084a6d205b540780004440888a998a23aa87400019cc8359000023251cf80004bf800000d7b38d08480c2e2b9a8a048f74d4c253e02da6e74d4d3cd4321094b06aced45366
  | 6, 4 => 0xe044b5e01a444414b4e9a10000000000029a2605e3d1e0002531158f00000000cda31d2247d424d9b4533c0000000118dab9da6ee5fb543a0aa2a82a0001f3600000000292c00048ea1d7609856cc80001daa00015b000000000000000000006f2630329dd8ec95ebc8bd0000431f253812782710000015610a08cad2ce1b5c46d8000000061fce37e2b08000a6a829c5a3c83f3a6830cd400054103a600b1c44a0000155d808181a88580000e0524c6a05861a4b80a990339c04a6005e94fd1cc1b36cebd5cbd2c165f80df8000307f8bb2d33acf18f3d000000000003d2204c000029b3800024700000632b0153d614afd41d0000242b80620b58a6f02bb0780551033b0000000170080001901090400001b0000150e000032f60000000296bb5c8661c0000137c8db167613d40000a0c538122cd1188874978200029a8a97b91c6a48c13c82f8a66322a91598035925580e6df4107ba07c5d01ba5d323706846b516d48a8201e462c0003c2f5d58c1f40c400005bba000218c0ecea6a94d9a9a1383c8ef4a0dc00000004d40976278d800004c0106901c0000a6c2000287c281d91389ef29b69d060000594b014a7a82d18c29a3b8848f10845c4d96b49999dae6634000000000000000775cbf00000e04e79080006e7200008c70f9d142ed7e400b0000079e00029912674638f4ded33323f1152d7f09ef100000000760000048ea9d84000000000000000093e526000020b8aa4d83180004b193b1dee9026f148b4df12fe8cef58a54bb0000323602d24178cd380f511be13ade89800051414c10a4882de7b508b4054101be0512f78400052c906d600000005fca000028c5ed1be8e16c72390000000000013f029af542700000d6c00052d800001d680000000000056be77cd2e0149a31b5f29a8bea5174d1c00019eb00000002965c97b918209f80000000a6b409f64df8000669e1062b1e80001df609712ff12a000009fb400d800003325c6299ba473000089029b800003a44cc12a1d84e4297829148c2800069145ab4000169e66b600ccce48000207674bc18a15a81dba5b1054b32130359801ea02a7ce9d9c42aa9b50db40140095019c94be00010cb6a1e9728a84c0001b200000508ae188000171233124f4000052ec1e675868e848a8b334e000144932cac0ca66169b3238e0000000000000001d2a000299011834470b01e9a70000613c00024612923583a000074b072107fa9ec0a3800b764625a51b1a825f0001806a1fc00006074ee540aa00e5a6f6c8780283d8b0000c37a767085200013cda981800094f681e01fa4368140b4b71de2223d6ca00000a20d2d0
  | 6, 5 => 0xf502f98571c75a1ec248b14b12c79800052c4608b4d24e8800002faa000012d8000284406b8e9303480000f7529b18ab6119e7ab99079047000110c1e9680007b254bf55c49e9ca856e9ac183c3e104d4a2880001d9f04a09d4800023945838000055ed319a066289e526a3330000127000039b1645e2a44000382c90ac0000560289e04fa0b780003c231df088a042aa82c00010f48eb380009874d1a2315a1fa1484e5424c11e4800014d5a0074eeca6ee000012499f4000000029a8cf3300000000badaf9f7b840001ed2bd8d0001267c953d315a5b45c3e9ac531b4df22a1812e3479
  | 7, 0 => 0x9e220d50efe8ab307ae0db9c638ef700cc91b863a82ad06de13a026901e904d436b013482b814f8098c1fc830414a85ef80388a12078c39b4a5d0b5520043bb9bac8dce702e11c07948a3a06c4015015d836205f600f419a02ab0c2601c518504f707ec135c1b406f0029c0db419b92a81542137c2300ab81d8629647738aa12cb006d827a804100a706bc03e8360150e26a9449b732098a3e2807a804f515234d423383f7a68414801f3b2da0f38189c0c0106c035d37981ef8a82116a1894001a82d43f6064826738ef155a05b8ac7805024d207781b48300017c111c54886e808f013340ac12d394e2297510927d79bfa001455f07ee30a83b655c503e01d9a4cd90818c02ac441ee19db0a994f7828fc434a7c21d5456746548ec301c002f87750ee10b8007e181381e41df81328929802801c228d881f8a0d833802845578ede06b42aeceba817e1d90035c063804b00360e001ff027016250fa07c1846f20420c801b1036603be46cc63803c2089c281484a8ab6078409863ae83e703be39567dc0a4207903ad062802ec156e090eb18036d09e00b1c05b04c9008c01666f50372256a3b2428303c705cc2a300e3834c0f5005ec017084005ee078c0350b2905544e7877683fe45f21eac77b0e951dd31d080c203c20e8a071855d139100dc069c55d8aba01f6284405500683be801500c589c8078b1be093c81f53cc69d8474704f106f6599c0d491a706dec37860d802f016c45c84cc829d14781e301b883dd0be0410945c0ea81dae07013ec8e8902e4576c0d9a79a08f80f4c8050a8d14323e4841e3333222a001c8cf8695038a543880f134008d475599c4176515600034173019d07202c041be8e213b07064c54901a0131209787b3276606e43cdc23304c308a800d4739017c25ec46e01f98aaa08153c78f52221f036a0d586e083d2010e441c1f101a104fe01cc1f6844400822a841f8819f182e97c5baf9e76007042e850784f8004409224c10c660784210143c081c6d081128000879c0d6a0fc052084501bc80d7075082f11df2be3419e0ab5019036c406f81fa0598201a0ca861108dc4c8402808a2035c0f581e437364eb6b1f40b8800707b43930553967f3de20d8c30501711508028c0e8168205fa0aa41b48c4e4eb801629aa13ff06f6668c17703ed6e4c01080a705a70c6402847342c7fa6c60169ecb996621f80f748010ac006a05bb8f278b829f582989040001d07a23af042202d300860d98b09019002c07590f3f83d101201d741bc8dd805c20d20764138814400dbd1158ddf00580f7c1a103580002589ca4b003c078e280c41f8354132e8e1c6998dcd
  | 7, 1 => 0xa6cc2a9854c8a1118962a3423d8a6738940b0855f85fb1dee139985683df036a3e1c1f48aa600d25af0cdab75f09d00fc00c410fc38b410164cb81870012180d455826520a60f546e6c1b1015206f427681ee50ec39dc1a38a811bce13dd2fb90471da0ce5872f801394f4240541cced209a40d28031285b60dc9e8c6d49d583c8e2a10555080b06f613941510ea1234e0df81ba8a8a06703b4806e03d0575000980da02fd71d4226838a11bc102e2a487c9002c0e8c0378163836b1ba820805439010099e2ae000813d114d607a80ab03d661ac00281388a5a048806941a482df08524011c1f07b222709f08138063e43a2186c73b8f1d27f60bd0f5f8abc294028fc54199e406f418c81678dfb0346792c13e00701b2006604e7072e0e000f24cdc8684207ca2f8044036a3cdc3b307d484241f404cfc95f805e8efa2a600a1035720a6137917c0069612605f58710629ac0c7f2805b00a860620fd4b7a83db00a666a4743c6ec15120d7816a863e1d4c0db81f11d94088a812c010001001363bb43cb81bd47703a301e68fa503162a9c61392901a6c142d2e58a5000e2003012c043d038266f83d9806b06ee36281a19a7f1e8213b00e001bd1e90b1784ea82fc03f088e854a86243c8c185a9b783622c983bb876d81c331c824a199589020a483b806f68a9b01104018188c9891f0c00f860883e8008e00dc0f60179150ea0681b782a51ba85b698048aba07b60d1400e99957186a09c1ab0146058e68b0163816f09f206a027900e11f6c2a982dfa2f900a2396015e83ed3c9aa15c5558ec24be200c01e08ed91bc53d405478b089e14766c0f4800709e03c6412904c77004bea803a8aa506e42a0597283e0036a208c0180ee807bf26a005e0ec81df81d000c0844617360144ec983f327c60990132247306ccc01561e826ca6aa2aa41baa1f509fa796c55b00bb057a3bec2c1919b07a006f8a1c19732052285dbb095b0294c91885509dfb1e460d8003007040064c2bc05f086e00200fe807080e1151e0f641ab2c62156c09205d58319039ea0a0154202a07da0bd46e38a0d84a40230031846b06a803c80360a35069a13369b4843007cc003c007880405e40bacea7036629282a2d430534a00721358f4d880a15601c0443927f7085e06840bd836306d6069c8d5007e0154004c6f59c8106062ad8ea9017d04ed29586fc8a891db218141ae0dc64154064476f081107be13640ad382605c600440ce118161320238760814e09f400f0c9d80a0087e4c9c2fc86a100a852980cc92cc97821be41e4007160e60dd807996bf017e0250ad30a8820662e5402303d10c6001b987381d2
  | 7, 2 => 0x668000118527283b580f49eb80362260816491a600004114497cbf0a6820ab8ada9ef8154e0db80000f7726da2acc03d01db0090000027500001d6e61880c52b971bbc29f00000fb0039c4cbc000001b0000b1a81608f23064834cc0cd83e708d806b40148df11816000041582a70d7c4d182848ee51e000000122025e00000f7000006fe09e001190073078172687ec00003d01f6e3b801a403f4008e0ffc7318a2c0298000223b90154710092480700000a76be9c00001551db2273076a42180000791474b142f39da00005490dec068529501ba82da001c000077a062700000df4000037302fc0b708df1a8c00002ac8ac680000000246855d19b420963ba97c48a1e300400005da862200000000167009e056e9798214b0bd7be94d788cb05a001900d741f193e200013ba038510670000015d8281c3a03c000005fb004c1e0242340d5015e06ba00000000a95062c000000019d745d0067c4fb0000647c29b400006be01a800001e18000154228b00001ddd09fe2a780f11690000001c006a83871bac00000000dee26327ae00f900001e174db076082f900002a784c9999764400000000001f00e613486f9000023643e40000045f152401d80df02b60000790933e8a84035e0000033ced700000001b0580009e124a744190f7d000000007d18c5c07c600d83d38000151a00000000ecb09c012100cd8ed80000136438c0a9e036c369455d96491ba40000ef48ed407a009246e300000aa41abc5560000587aae4826c00003bdc01e8bbc0000206213fc00003776e6a00000000070141b37cc000534a036406e0000016a066200000000278577a0dde77b0354068e068801601d207d8007007580000000a00c0d000000000094827a199c6d0e103423b81a30328da0c2610b81001a00086e10a9b14d2000041e8721036c0540000019205b43b78000042b153ecebc0000324a6b600002670c5c000013fc189a2f41f6000006038f0033be284877a081103b6000050297cd09bc0000543800006c44e5c0303da507b53e1106890fe029a4afdb9d861f00d00d800d9999b00a600004c20000055419bc0a2043d0054000055d800002a02aa41a30a8604e6000000015d31df609fc0788000154818942f08a2b07f20d6c0000000061400000001d46201236a4170000007a691b83cd8000369a52a800016bb3dba2a5426216a601804ab8078000015722a9064601c7470657ac0ef047d000046b517a0000002c0d380f801f0000011781ef80008d9a1c9c77b80001d5c0665c6287b933240d4d11a8eb6148c14b544c4a762ecc3b8c5540abf93a63e55b83833137e4a2c00a99698
  | 7, 3 => 0x3d662ad8b3c96fd27ec00001ef8a8c0d9c00008380a86000000000001b63000000011ce827533f46af80004f390000da885d4800000000f3c1fb802c0000000051e800000004e7c00a8fb101c60df0a470410000030486dc8a93586252a800006d603fc46480b00eee1b080afc0dd03451cda3bc5912847b0298240c0000b3002be0000197000003422accf1204c7142a000027100000068f7329ad026c00b60fe9815ca5820da29b81f6836b142200007668aa940381310213804300582cac0af278807de00004c80000000158981f680000a160c640000349a6e016d80c083d32d8a00001a98000015000013b8018015723b6858e281801dc00000000272277613b8506025700011bc003e800009900c8c5418aa400001ee041a800027ae46f01550dc92cf800001a8800000000000166801b1bca000026b101f3b900f98ee383ca273097d400004085114000077c000007ea00003a68000087000027aa04e56610100450f8000125c2a540a30a9a937a30e8bb3cbd2362006ed5c4998c07d83a749fe0167033803e0000042b033459281450ec70b222a156008ec500000000000034e254e00a02320000000044f01408b4e1f4200015dc080b428e7f0002003416eaa29806f68a85150d2a0082e8000610b3c28987806a15140134455903f4e962afa957000000000b7ce4207a300000000135b6901ded3e9ce98836b9eb4720412080002b2e1e5000003f2295428ac0003df909ee000000002d7148405980000006002000f80d281f5154a000000e03363caa12840df00860000091473d84f6232c00000000a74154a00000b484fb065620181788ea105d400000000469063629e06f8829d07b487d417f09f51d840002b15534e15800dd01f3000000000344349030c0592051deca00652b24376991f800007d83b303b780002370170000015d4000002f01f6807f00000fa923904da07d4064872a90fe6ee809dcf42819000001be400000664a040df4000000020820d2400015ae05063a3c0be037414783b485720a8d831e0dd0000000000000958000000006c63e927d103dd2c860f700c2807f155a000000000b7500e2d2021b09ef02b606c1c02800014e0025004101a31f78116000003c500a52fcd9930000271c52b454b80be1554008004306d83f54a1d81f601481d6e0001ed006c313360f080df8281000000001a80a8500b400001f7880106d413c800002c1009e06c815e0a9971e00f703910ee100000fbc42481bb1df03b781268000065627bcf4822d400007c0081c968a05c200008249ba900b000253c701a0105c00000231675061405150f500001f08cb5c263035b
  | 7, 4 => 0x134a2e8d9758dfa089800987aa15a1037e0000000000006f07aa40000ed516142a60963000029480d5476a019b163e000277e560821ca4ce00628181609c000077a8ddf000013581bf1d090000000000019d2144000001938a9a03fe3bbc586b33009a20c141fc00000000873c1b3803d336c0d6c1b2037a03e800001b4b3a7151a00001a000b909ee3b54000000f28062ee08c8801d1f720520000000006c600f000010f8a6c855f01b2000025160dfc139800015440d68270800007aa053c156005c0000137c00d8ef200002724015007100000f788cecf0567560d1455a000014684eb41b987a100003ef026f80001574306400482f100000d98000019f000005f01fb003f000001246e680001e3000d84d795f81566293426b000005a14d58cd48f19140a10405cc04da00000000b46000003520ce9914b2c1036e133851601a30000720d3fe017800000b6e92ea1f902fa000000027b900002a8c9e00310000072ac1b384c9a690046c00000000bc40000000026b61ce000023105261b8002404938efc143200000161010138049729a28ab700000c80000000029a80c241998000231c000054585a0016f3b240001d8e3a2400001a40f01011a00000000ffe000037f853a80bf1bb40001431b007000000012ee14a904df26dc00041991462b0580050000146407281a8807f15640aa41e083f309d801fd601018a0000096c5598ef2037400c65fe0000000046a47c480000f1207180078df019094d6800004c900000f3c27b8ab7151ec8040518aa7079014f57d4100a152e28081f19c0771ca3e9c55083c700180000000129e000039980000ee6181a05e677b000001a4000197301d010aa0280000000000002af48cb006a0bb613d081e84f02008000018484e206f42808000069c04f20f9400005b0121e00000000039000002801ea80007b160994f5f0000000000d4540537c01641a740000a0d000091202ffaf950f08294e37a800008f6015c3c6835e000000018030c130f28000000006199edc000000c04d04432000022b824e07fa09505900269000000003d28a0407f2295876b0000000002741958aa1a6883b6494314be3d6200000b7000000841c88270800000007a4455690851dba10d40aa000001ac0d7c03284d8000000002790eb4000037a65f32756262637b8362836008ce47280f300001bf02654a09900d61ea0be000680030a7220e80cd00001572013027a037e00002a5c0000eaf0000000191202ef3bb43b8c7868056145e3cac00002ec09a20001eff33913d5484c805f1bc3117a0000ccb000009d41e200001271000028c03d9000006d6000055b304c
  | 7, 5 => 0x111c4930a0931a6288c14d9d6e00002a5000001d02c841bf462500000000c3993d7861600000fa00111de107f83b603cd0eb24706362c5a70aa600003bcc010b776658c2990000007606780ccc8ca800007cc0000000006ea6d4210c2f103d31db402c07608000155800001a514ac2cd63df00004fa900a800001ab01a200000cc00d9000314902a941fa8a9d014a2484972000102b832f4077000027183b8c74d036d00aa0730fb880001a3b4d30b471673337a000001f00000000136800013d01bb213384b3034261681048000000014e207d0038205a14301b500cdbdb614402d980000010a6f326866f8016d09b80000529000065ee104c0f6847f204a46880f1000003c629c076c835f0fb20914b22036609d800001f88000110a00000bc84dd03b83d6852d093f03b479f116680001a8e023c4c413ed05b800024c900001e3c00023a70ee61d880df000001c401a80c8000004fc04be0f6400010080000759873c220b00003c3c2de91be03103b38411000006860701b8a805e26662804707c76e1d3c00000b4834200000fdd9de0f2f05100a6855887bd33f249ac00001b9083200001be03692d1a000003a5374000091e63ac0ab315362a180a780000000291c0d604dd00a4000040a0dd61dfa0000ce080001dc6014d1d55345083c2a1c05e8eca3a3a000000000007bac14540a8000014c600cc000101b034c0c743550366443407e452500762d423c946ee806e150a00000000418259813387c6005700000d58000018d6d1a46489cc800000c47c3005c80a71ddc000055c800000ae37761ab8a5306c220681f10a9302d079b4055801702a2000000000ac0566e0de6e402f5030800000000aaa108e3b7c4ddd363000000007cb8c7600680099c05800000002a38000006438a476ae7b90d078efa1e1826801fe00714dd00002c68000000046f980000a6c132c82703d501cc2ae41f4000000000d7c000034707aa026c1ff0003005600007a200005f260000b538de200000fd40d08000
  | 8, 0 => 0x1d70bd9a3052a1b605780002c4aa431c811d35853129b06ecc4828700905782ac00014d0ac0bccee12cc2a54120ec70d307b41be3de0000401cc200028a8338000e5030d0d740001ce000057c6b40f21be039000005f0be066c000e6f00300001c8037000062805c16b1aa00003020f50002a1038c000340c9700006b514c000000014c0bc0d2956604800000006a000027f49f41544c36ff00000002a91f100001f60000330001d840f600000001b836603500882c20000b38000dc40de6f480000000ff000000156c1781b30788d841e905281640803e2263969c18a61330280015320170c016902da9d96e993100012466ef8000000e5b1aa16cc08469b1f3811c1ceecc00f000055818307d18cc000143043000036016d0338319dea3740b3949c12a00005580000da000000035c000ef21b583687e404d0d2832c9b20b20ca839800018900001181fa0000000f982fc9bd03303a818600000000f47b217114c05cc31818a4ef800057800027d0f340ec07d0f02a313220502d485b9cea07207c00a1dba28228483c833c0ef34301d00faed855503487ba36f00e01c8dd89fa0788d14086ed472f82a41d205426801bc3e40862729a142ca0830b900f81a03fc5600a489c60ef2deaabc7b201f06497142ec19a0d982c02e01820a78178d88ee46f6814c1a407c1471738b9e04801e046c7ce4db06aaa10dccaa514c8f585281af1ef26ec6964c600597253ba05205503793f01670b5010d36e5a954eb7d82e017728387c536c6860a3023c0fc0bf0bf0585b9a17b00413353c4ef3032946c1905e43071bb4148a9303f874c200079
  | 9, 0 => 0x3900161
  | _, _ => 0
def CVAt (s i : Nat) := fld (CVD s (i / 512)) (CVW s) (i % 512)
def CAt (s h : Nat) := probeIndex (CBAt s) (CVAt s) (CBM s) (CVM s) h
def cutHintAt (i : Nat) := fld (HintB (i / 128)) 41 (i % 128)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_97 roots_97 6 s ws hint
  | 1 => checkCutEntry dom_306 roots_306 7 s ws hint
  | 2 => checkCutEntry dom_429 roots_429 7 s ws hint
  | 3 => checkCutEntry dom_503 roots_503 8 s ws hint
  | 4 => checkCutEntry dom_547 roots_547 9 s ws hint
  | 5 => checkCutEntry dom_551 roots_551 8 s ws hint
  | 6 => checkCutEntry dom_575 roots_575 7 s ws hint
  | 7 => checkCutEntry dom_598 roots_598 7 s ws hint
  | 8 => checkCutEntry dom_608 roots_608 5 s ws hint
  | 9 => checkCutEntry dom_615 roots_615 6 s ws hint
  | 10 => checkCutEntry dom_619 roots_619 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let q := CAt s h
  decide (q ≠ 0) && ((q - 1) % 64 == h >>> 26) &&
    checkCutByIdx s ws (cutHintAt ((q - 1) / 64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_620 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_97 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_306 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_429 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_503 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_547 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_551 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_575 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_598 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_608 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_615 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_619 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_620 goalM u ys) : RunD dom_620 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_620 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 34 0 = true)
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
private theorem z5_320 : ∀ i, 320 ≤ i → i < 355 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 35 320 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 355 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_64 z5_128)) (range_split z5_192 (range_split z5_256 z5_320)))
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
private theorem z6_640 : ∀ i, 640 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1157 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 1152 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1157 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_64) (range_split z6_128 z6_192)) (range_split (range_split z6_256 z6_320) (range_split z6_384 (range_split z6_448 z6_512)))) (range_split (range_split (range_split z6_576 z6_640) (range_split z6_704 (range_split z6_768 z6_832))) (range_split (range_split z6_896 z6_960) (range_split z6_1024 (range_split z6_1088 z6_1152)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1143 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 55 1088 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1143 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_64) (range_split z7_128 z7_192)) (range_split (range_split z7_256 z7_320) (range_split z7_384 (range_split z7_448 z7_512)))) (range_split (range_split (range_split z7_576 z7_640) (range_split z7_704 z7_768)) (range_split (range_split z7_832 z7_896) (range_split z7_960 (range_split z7_1024 z7_1088)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 212 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 20 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 212 → Z 8 i = true := (range_split (range_split z8_0 z8_64) (range_split z8_128 z8_192))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 8 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 0 = true)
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
def RootG (s : Nat) := ((roots_620.map (· &&& dom_620)).sublists.all
  (rootCheck dom_620 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_620 roots_620 goal_620 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_620

theorem low_620 : Lower dom_620 roots_620 goal_620 10 := S_620.noCircuit

def target (x : Fin 6 → Bool) : Bool := (17339093403459163541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 13]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_620.testBit r.val = true →
    roots_620.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_620.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_620, Avail mask256 roots_620 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_620 hfan 0 roots_620 roots_620 rfl hsup0
  set out := (execN C.gates roots_620).getD C.output 0
  have hout : out &&& dom_620 = goal_620 &&& dom_620 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_620.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_620 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_620 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_620).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_620)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_620).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_620 &&& mask256 = dom_620 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_620 = goal_620 &&& dom_620 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_620, hd63, hout]
  have hncT : ¬ IsConst dom_620 goal_620 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_620 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_620 roots_620 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_620, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_620 roots_620 0 roots_620 from rfl) hwsD
  have hL := low_620 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_128439__k10

theorem PEqualNP.Outside.V_meta_128439__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339093403459163541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339093403459163541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128439__k10.upper, PEqualNP.Outside.V_meta_128439__k10.lower⟩
