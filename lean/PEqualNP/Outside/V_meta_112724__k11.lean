import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112724__k11_aux

def tabT : ℕ := 0xfffffcf0ffec0000 * 2 ^ 64 + 0xfc00fc0000000000

def fn (x : Fin 7 → Bool) : Bool := tabT.testBit (PEqualNP.MetaComplexity.tableIndex x)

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

theorem Run.done {d y : Nat} : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {d y : Nat} {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {d y : Nat} {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {d y : Nat} {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {d y : Nat} {P : ∀ t ws, RunD d y t ws → Prop}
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
  [mask256 / (2 ^ 1 + 1) * 2 ^ 1,
   mask256 / (2 ^ 2 + 1) * 2 ^ 2,
   mask256 / (2 ^ 4 + 1) * 2 ^ 4,
   mask256 / (2 ^ 8 + 1) * 2 ^ 8,
   mask256 / (2 ^ 16 + 1) * 2 ^ 16,
   mask256 / (2 ^ 32 + 1) * 2 ^ 32,
   mask256 / (2 ^ 64 + 1) * 2 ^ 64,
   mask256 / (2 ^ 128 + 1) * 2 ^ 128]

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

theorem noCircuit_gen {dom goal cap : Nat} {roots : List Nat} {pairs : List (Nat × Nat)}
    (hd : dom &&& mask256 = dom) (h0 : isConstB dom goal = false)
    (hnd : (roots.map (· &&& dom)).Nodup)
    (hp : pairs.all (fun p => dom.testBit p.1 && dom.testBit p.2 && !(goal &&& dom).testBit p.1 &&
      (goal &&& dom).testBit p.2) = true)
    (hproper : ∀ zs ∈ (roots.map (· &&& dom)).sublists, zs ≠ roots.map (· &&& dom) →
      unorientedCov pairs zs = false)
    (hfull : ∀ s, s ≤ cap → RunD dom (goal &&& dom) s (roots.map (· &&& dom)) → False) :
    Lower dom roots goal (cap + 1) := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom goal := by
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist (roots.map (· &&& dom)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& dom)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& dom)
  · subst heq; exact hfull s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hp hrun'
    have hbad := hproper zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

def nlet (a : Nat) (f : Nat → Nat) : Nat :=
  match a with
  | 0 => f 0
  | n + 1 => f (n + 1)

def pc64 (w : Nat) : Nat :=
  nlet (Nat.sub w (Nat.land (Nat.shiftRight w 1) 6148914691236517205)) fun a =>
  nlet (Nat.add (Nat.land a 3689348814741910323) (Nat.land (Nat.shiftRight a 2) 3689348814741910323)) fun b =>
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add b (Nat.shiftRight b 4)) 1085102592571150095)
    72340172838076673) 56) 255

def pcW (w : Nat) : Nat :=
  Nat.add (pc64 (Nat.land w 18446744073709551615)) (pc64 (Nat.shiftRight w 64))

def ckey (xv y : Nat) (zs : List Nat) : Nat :=
  zs.foldl (fun t w =>
    nlet (Nat.land w xv) fun a =>
    nlet (Nat.add (Nat.add (Nat.add (Nat.mul (pcW a) 4225) (Nat.mul (pcW w) 65)) (pcW (Nat.land a y))) 1) fun h =>
    Nat.add t (Nat.land (Nat.add (Nat.mul (Nat.mul h h) 2654435761) (Nat.mul h 40503)) 4294967295)) 0

def ckeys (xs : List Nat) (y : Nat) (zs : List Nat) : List Nat := xs.map (fun xv => ckey xv y zs)

def cselStep (st : List Nat × List (Nat × Nat)) (c : Nat × Nat × Nat × Nat) : List Nat × List (Nat × Nat) :=
  let ki := st.1.getD c.1 0
  let kj := st.1.getD c.2.1 0
  if kj < ki then ((st.1.set c.1 kj).set c.2.1 ki, (c.2.2.1, c.2.2.2) :: st.2) else st

def forceL : List Nat → (List Nat → List (Nat × Nat)) → List (Nat × Nat)
  | [], k => k []
  | a :: t, k =>
    match a with
    | 0 => forceL t (fun r => k (0 :: r))
    | n + 1 => forceL t (fun r => k ((n + 1) :: r))

def csel (keys : List Nat) (net : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat) :=
  forceL keys (fun ks => (net.foldl cselStep (ks, [])).2.reverse)

def capply (dm y : Nat) (ms : List (Nat × Nat)) (zs : List Nat) : List Nat :=
  ms.foldl (fun acc m =>
    if moveOK256 m && (applyMoves [m] dm == dm) && (applyMoves [m] y == y) then acc.map (applyMoves [m])
    else acc) zs

theorem capply_runD {dm Y u} : ∀ (ms : List (Nat × Nat)) (zs : List Nat),
    RunD dm Y u zs → RunD dm Y u (capply dm Y ms zs)
  | [], _, h => h
  | m :: rest, zs, h => by
    have h1 : RunD dm Y u (if moveOK256 m && (applyMoves [m] dm == dm) && (applyMoves [m] Y == Y)
        then zs.map (applyMoves [m]) else zs) := by
      split
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact applyMoves_runD [m] (by simp [hc.1.1]) hc.1.2 hc.2 h
      · exact h
    exact capply_runD rest _ h1

def nletB (a : Nat) (f : Nat → Bool) : Bool :=
  match a with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem nletB_eq (a : Nat) (f : Nat → Bool) : nletB a f = f a := by
  unfold nletB; cases a <;> rfl

def crange (cp : Nat → Nat) (chk : Nat → Bool) (h : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, j, e =>
    if j = e then false
    else nletB (cp j) fun x =>
      if Nat.shiftRight x 16 = h then chk (Nat.land x 65535)
      else crange cp chk h f (j + 1) e

theorem crange_sound {cp : Nat → Nat} {chk : Nat → Bool} {h : Nat} :
    ∀ (f j e : Nat), crange cp chk h f j e = true → ∃ k, chk k = true
  | 0, _, _, hh => by simp [crange] at hh
  | f + 1, j, e, hh => by
    rw [crange] at hh
    split at hh
    · contradiction
    · rw [nletB_eq] at hh
      split at hh
      · exact ⟨_, hh⟩
      · exact crange_sound f _ _ hh

def iprobe (ht : Nat → Nat) (n h : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | f + 1, i => if ht i = h then i else iprobe ht n h f (i + 1)

def goalT : Nat := tabT

def dom_d69_65 : Nat := (723401728380766730 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_65 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd69_65_pairsG : List (Nat × Nat) := [(67, 83), (73, 89), (75, 91), (75, 107), (81, 83), (81, 89), (81, 113), (97, 113), (99, 107), (99, 115), (105, 107), (105, 121)]
set_option maxRecDepth 100000 in
def Sd69_65_r1sG : List Nat := [67, 73, 75, 75, 81, 81, 81, 97, 99, 99, 105, 105]
set_option maxRecDepth 100000 in
def Sd69_65_r2sG : List Nat := [83, 89, 91, 107, 83, 89, 113, 113, 107, 115, 107, 121]
def Sd69_65_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd69_65_pool6G : List Nat := []
def Sd69_65_xsM : List Nat := roots_d69_65.map (· &&& dom_d69_65)
def Sd69_65_goalM : Nat := goalT &&& dom_d69_65
def Sd69_65_NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def Sd69_65_dictT : Nat → List Nat
  | 0 => [(578721382704613384 * 18446744073709551616 + 0), (720586935495557120 * 18446744073709551616 + 0), (723390690314813440 * 18446744073709551616 + 0), (723401728380111360 * 18446744073709551616 + 0), (720586935663331840 * 18446744073709551616 + 0), (723401685262663680 * 18446744073709551616 + 0), (723401728212336640 * 18446744073709551616 + 0), (723401728347078656 * 18446744073709551616 + 0), (723390690146385920 * 18446744073709551616 + 0), (723401728380764160 * 18446744073709551616 + 0), (11038065953290 * 18446744073709551616 + 0), (168430090 * 18446744073709551616 + 0), (723399520767576072 * 18446744073709551616 + 0)]
  | _ => []
def Sd69_65_wireAt (i : Nat) : Nat := (Sd69_65_dictT (i / 64)).getD (i % 64) 0
def Sd69_65_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 4, 2, 5], [0, 4, 2, 6], [0, 4, 2, 7], [0, 4, 8, 9]]
  | _ => []
def Sd69_65_stT_L4 : Nat → List (List Nat)
  | 0 => [[10, 0, 4, 6], [11, 0, 4, 2], [0, 4, 2, 12, 6], [0, 4, 2, 6, 3], [10, 0, 4, 2, 6], [11, 0, 4, 2, 6], [0, 4, 8, 2, 6], [0, 1, 4, 2, 6], [0, 4, 2, 6]]
  | _ => []
def Sd69_65_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 2, 6]]
  | _ => []
def Sd69_65_stT : Nat → Nat → List (List Nat)
  | 3 => Sd69_65_stT_L3
  | 4 => Sd69_65_stT_L4
  | 5 => Sd69_65_stT_L5
  | _ => fun _ => []
def Sd69_65_SS (s j : Nat) : List Nat := ((Sd69_65_stT s (j / 64)).getD (j % 64) []).map Sd69_65_wireAt
def Sd69_65_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd69_65_SS s j).map (fun w => (w, projBit Sd69_65_r1sG w, projBit Sd69_65_r2sG w))
theorem Sd69_65_SD_eq (s j : Nat) :
    Sd69_65_SD s j = (Sd69_65_SS s j).map (fun w => (w, projBit Sd69_65_r1sG w, projBit Sd69_65_r2sG w)) := rfl
def Sd69_65_htAt (s i : Nat) : Nat := hk 0 (Sd69_65_SS s i)
def Sd69_65_BM : Nat → Nat
  | 3 => 8
  | 4 => 14
  | 5 => 2
  | _ => 1
def Sd69_65_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 2, 4, 5]
  | _ => []
def Sd69_65_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 2, 2, 5, 5, 5, 5, 5, 6, 8, 8]
  | _ => []
def Sd69_65_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd69_65_btT : Nat → Nat → List Nat
  | 3 => Sd69_65_btT_L3
  | 4 => Sd69_65_btT_L4
  | 5 => Sd69_65_btT_L5
  | _ => fun _ => []
def Sd69_65_btAt (s b : Nat) : Nat := (Sd69_65_btT s (b / 64)).getD (b % 64) 0
def Sd69_65_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd69_65_htAt s) (Sd69_65_NN s) h1 4 (Sd69_65_btAt s (h1 % Sd69_65_BM s))
def Sd69_65_idx (s : Nat) (zs : List Nat) : Nat := Sd69_65_idxH s (hk 0 zs)
def Sd69_65_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd69_65_CM : Nat → Nat
  | _ => 1
def Sd69_65_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd69_65_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd69_65_cbAt (s b : Nat) : Nat := (Sd69_65_cbT s (b / 64)).getD (b % 64) 0
def Sd69_65_cpAt (s i : Nat) : Nat := (Sd69_65_cpT s (i / 64)).getD (i % 64) 0
def Sd69_65_cvAt (k : Nat) : Nat :=
  let e := (Sd69_65_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd69_65_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd69_65_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd69_65_cpAt s) (fun k => Sd69_65_checkCutByIdx s ws (Sd69_65_cvAt k)) (h1 / Sd69_65_CM s) 12
    (Sd69_65_cbAt s (h1 % Sd69_65_CM s)) (Sd69_65_cbAt s (h1 % Sd69_65_CM s + 1))
def Sd69_65_cutHit (s : Nat) (ws : List Nat) : Bool := Sd69_65_cutHitH s (hk 0 ws) ws
theorem Sd69_65_cutHitH_sound {u ys} (h : Sd69_65_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d69_65 Sd69_65_goalM u ys := by
  unfold Sd69_65_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd69_65_checkCutByIdx u ys (Sd69_65_cvAt k) = true := hk1
  unfold Sd69_65_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd69_65_cutHit_sound {u ys} (h : Sd69_65_cutHit u ys = true) : ¬ RunD dom_d69_65 Sd69_65_goalM u ys := Sd69_65_cutHitH_sound h
def Sd69_65_symsG : List (List (Nat × Nat)) := []
theorem Sd69_65_symsG_ok : Sd69_65_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d69_65 == dom_d69_65) && (applyMoves ms Sd69_65_goalM == Sd69_65_goalM)) = true := by decide +kernel
def Sd69_65_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (1, 2, (4278255360 * 18446744073709551616 + 4278255360), 24), (0, 1, (57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
set_option maxRecDepth 100000 in
def Sd69_65_xsG : List Nat := [(578721382704613384 * 18446744073709551616 + 0), (720586935663331840 * 18446744073709551616 + 0), (723401728212336640 * 18446744073709551616 + 0)]
def Sd69_65_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd69_65_symsG cz (hk 0 cz)
def Sd69_65_oriC (zs : List Nat) : List Nat := capply dom_d69_65 Sd69_65_goalM (csel (ckeys Sd69_65_xsG Sd69_65_goalM zs) Sd69_65_netG) zs
def Sd69_65_ori (zs : List Nat) : List Nat := Sd69_65_oriP (Sd69_65_oriC zs)
theorem Sd69_65_ori_ok {u ys} (h : RunD dom_d69_65 Sd69_65_goalM u ys) : RunD dom_d69_65 Sd69_65_goalM u (Sd69_65_ori ys) :=
  pickMin_runD 0 (Sd69_65_oriC ys) (capply_runD (csel (ckeys Sd69_65_xsG Sd69_65_goalM ys) Sd69_65_netG) ys h) Sd69_65_symsG (Sd69_65_oriC ys) (hk 0 (Sd69_65_oriC ys)) Sd69_65_symsG_ok (capply_runD (csel (ckeys Sd69_65_xsG Sd69_65_goalM ys) Sd69_65_netG) ys h)
def Sd69_65_Z (s : Nat) := bar dom_d69_65 Sd69_65_goalM Sd69_65_pairsG Sd69_65_r1sG Sd69_65_r2sG Sd69_65_mpG Sd69_65_SD Sd69_65_SS Sd69_65_NN Sd69_65_htAt Sd69_65_idxH Sd69_65_ori 0 Sd69_65_pool6G Sd69_65_cutHitH s
theorem Sd69_65_z0 : ∀ i, 0 ≤ i → i < 0 → Sd69_65_Z 0 i = true := by omega
theorem Sd69_65_z1 : ∀ i, 0 ≤ i → i < 0 → Sd69_65_Z 1 i = true := by omega
theorem Sd69_65_z2 : ∀ i, 0 ≤ i → i < 0 → Sd69_65_Z 2 i = true := by omega
theorem Sd69_65_z3_0 : span (Sd69_65_Z 3) 4 0 = true := by decide +kernel
theorem Sd69_65_z3_1 : span (Sd69_65_Z 3) 1 4 = true := by decide +kernel
theorem Sd69_65_z3 : ∀ i, 0 ≤ i → i < 5 → Sd69_65_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd69_65_z3_0 i (by omega) (by omega) else span_ok Sd69_65_z3_1 i (by omega) (by omega))
theorem Sd69_65_z4_0 : span (Sd69_65_Z 4) 4 0 = true := by decide +kernel
theorem Sd69_65_z4_1 : span (Sd69_65_Z 4) 4 4 = true := by decide +kernel
theorem Sd69_65_z4_2 : span (Sd69_65_Z 4) 1 8 = true := by decide +kernel
theorem Sd69_65_z4 : ∀ i, 0 ≤ i → i < 9 → Sd69_65_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd69_65_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd69_65_z4_1 i (by omega) (by omega) else span_ok Sd69_65_z4_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd69_65_z5 : ∀ i, 0 ≤ i → i < 1 → Sd69_65_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd69_65_Z 5) 1 0 = true)
theorem Sd69_65_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd69_65_NN s, Sd69_65_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd69_65_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd69_65_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd69_65_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd69_65_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd69_65_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd69_65_z5 i (Nat.zero_le i) hi
def Sd69_65_RootG (s : Nat) : Bool :=
  scr dom_d69_65 Sd69_65_goalM s Sd69_65_pool6G Sd69_65_xsM || Sd69_65_cutHit s (Sd69_65_ori Sd69_65_xsM) || found Sd69_65_SS Sd69_65_NN Sd69_65_idx s (Sd69_65_ori Sd69_65_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd69_65_rootChecked : span Sd69_65_RootG 3 3 = true := by decide +kernel
theorem Sd69_65_proper_failG : ∀ zs ∈ Sd69_65_xsM.sublists, zs ≠ Sd69_65_xsM → unorientedCov Sd69_65_pairsG zs = false := by decide +kernel
theorem Sd69_65_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d69_65 Sd69_65_goalM s Sd69_65_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd69_65_rootChecked s hmin (by omega)
  unfold Sd69_65_RootG at hr
  rw [scr_no Sd69_65_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd69_65_cutHit_sound hcut (Sd69_65_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd69_65_SD_eq (by decide +kernel) Sd69_65_ori_ok Sd69_65_cutHitH_sound Sd69_65_checked s hs _ hf.1 (Run.perm hf.2 (Sd69_65_ori_ok h))
theorem Sd69_65_noCircuit : Lower dom_d69_65 roots_d69_65 goalT 6 :=
  noCircuit_gen (cap := 5) (pairs := Sd69_65_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd69_65_proper_failG Sd69_65_noRunFull
theorem low_d69_65 : Lower dom_d69_65 roots_d69_65 goalT 6 := Sd69_65_noCircuit

def dom_d75_65 : Nat := (9570295239278626 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d75_65 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd75_65_pairsG : List (Nat × Nat) := [(69, 85), (69, 101), (81, 85), (81, 113), (97, 101), (97, 113)]
set_option maxRecDepth 100000 in
def Sd75_65_r1sG : List Nat := [69, 69, 81, 81, 97, 97]
set_option maxRecDepth 100000 in
def Sd75_65_r2sG : List Nat := [85, 101, 85, 113, 101, 113]
def Sd75_65_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd75_65_pool6G : List Nat := []
def Sd75_65_xsM : List Nat := roots_d75_65.map (· &&& dom_d75_65)
def Sd75_65_goalM : Nat := goalT &&& dom_d75_65
def Sd75_65_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd75_65_dictT : Nat → List Nat
  | 0 => [(9007336695791648 * 18446744073709551616 + 0), (9570149210390528 * 18446744073709551616 + 0), (9570295237050368 * 18446744073709551616 + 0)]
  | _ => []
def Sd75_65_wireAt (i : Nat) : Nat := (Sd75_65_dictT (i / 64)).getD (i % 64) 0
def Sd75_65_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd75_65_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd75_65_stT : Nat → Nat → List (List Nat)
  | 2 => Sd75_65_stT_L2
  | 3 => Sd75_65_stT_L3
  | _ => fun _ => []
def Sd75_65_SS (s j : Nat) : List Nat := ((Sd75_65_stT s (j / 64)).getD (j % 64) []).map Sd75_65_wireAt
def Sd75_65_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd75_65_SS s j).map (fun w => (w, projBit Sd75_65_r1sG w, projBit Sd75_65_r2sG w))
theorem Sd75_65_SD_eq (s j : Nat) :
    Sd75_65_SD s j = (Sd75_65_SS s j).map (fun w => (w, projBit Sd75_65_r1sG w, projBit Sd75_65_r2sG w)) := rfl
def Sd75_65_htAt (s i : Nat) : Nat := hk 0 (Sd75_65_SS s i)
def Sd75_65_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd75_65_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd75_65_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd75_65_btT : Nat → Nat → List Nat
  | 2 => Sd75_65_btT_L2
  | 3 => Sd75_65_btT_L3
  | _ => fun _ => []
def Sd75_65_btAt (s b : Nat) : Nat := (Sd75_65_btT s (b / 64)).getD (b % 64) 0
def Sd75_65_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd75_65_htAt s) (Sd75_65_NN s) h1 4 (Sd75_65_btAt s (h1 % Sd75_65_BM s))
def Sd75_65_idx (s : Nat) (zs : List Nat) : Nat := Sd75_65_idxH s (hk 0 zs)
def Sd75_65_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd75_65_CM : Nat → Nat
  | _ => 1
def Sd75_65_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd75_65_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd75_65_cbAt (s b : Nat) : Nat := (Sd75_65_cbT s (b / 64)).getD (b % 64) 0
def Sd75_65_cpAt (s i : Nat) : Nat := (Sd75_65_cpT s (i / 64)).getD (i % 64) 0
def Sd75_65_cvAt (k : Nat) : Nat :=
  let e := (Sd75_65_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd75_65_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd75_65_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd75_65_cpAt s) (fun k => Sd75_65_checkCutByIdx s ws (Sd75_65_cvAt k)) (h1 / Sd75_65_CM s) 12
    (Sd75_65_cbAt s (h1 % Sd75_65_CM s)) (Sd75_65_cbAt s (h1 % Sd75_65_CM s + 1))
def Sd75_65_cutHit (s : Nat) (ws : List Nat) : Bool := Sd75_65_cutHitH s (hk 0 ws) ws
theorem Sd75_65_cutHitH_sound {u ys} (h : Sd75_65_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d75_65 Sd75_65_goalM u ys := by
  unfold Sd75_65_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd75_65_checkCutByIdx u ys (Sd75_65_cvAt k) = true := hk1
  unfold Sd75_65_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd75_65_cutHit_sound {u ys} (h : Sd75_65_cutHit u ys = true) : ¬ RunD dom_d75_65 Sd75_65_goalM u ys := Sd75_65_cutHitH_sound h
def Sd75_65_symsG : List (List (Nat × Nat)) := []
theorem Sd75_65_symsG_ok : Sd75_65_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d75_65 == dom_d75_65) && (applyMoves ms Sd75_65_goalM == Sd75_65_goalM)) = true := by decide +kernel
def Sd75_65_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd75_65_xsG : List Nat := [(9007336695791648 * 18446744073709551616 + 0), (9570149210390528 * 18446744073709551616 + 0), (9570295237050368 * 18446744073709551616 + 0)]
def Sd75_65_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd75_65_symsG cz (hk 0 cz)
def Sd75_65_oriC (zs : List Nat) : List Nat := capply dom_d75_65 Sd75_65_goalM (csel (ckeys Sd75_65_xsG Sd75_65_goalM zs) Sd75_65_netG) zs
def Sd75_65_ori (zs : List Nat) : List Nat := Sd75_65_oriP (Sd75_65_oriC zs)
theorem Sd75_65_ori_ok {u ys} (h : RunD dom_d75_65 Sd75_65_goalM u ys) : RunD dom_d75_65 Sd75_65_goalM u (Sd75_65_ori ys) :=
  pickMin_runD 0 (Sd75_65_oriC ys) (capply_runD (csel (ckeys Sd75_65_xsG Sd75_65_goalM ys) Sd75_65_netG) ys h) Sd75_65_symsG (Sd75_65_oriC ys) (hk 0 (Sd75_65_oriC ys)) Sd75_65_symsG_ok (capply_runD (csel (ckeys Sd75_65_xsG Sd75_65_goalM ys) Sd75_65_netG) ys h)
def Sd75_65_Z (s : Nat) := bar dom_d75_65 Sd75_65_goalM Sd75_65_pairsG Sd75_65_r1sG Sd75_65_r2sG Sd75_65_mpG Sd75_65_SD Sd75_65_SS Sd75_65_NN Sd75_65_htAt Sd75_65_idxH Sd75_65_ori 0 Sd75_65_pool6G Sd75_65_cutHitH s
theorem Sd75_65_z0 : ∀ i, 0 ≤ i → i < 0 → Sd75_65_Z 0 i = true := by omega
theorem Sd75_65_z1 : ∀ i, 0 ≤ i → i < 0 → Sd75_65_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_65_z2 : ∀ i, 0 ≤ i → i < 1 → Sd75_65_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd75_65_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_65_z3 : ∀ i, 0 ≤ i → i < 1 → Sd75_65_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd75_65_Z 3) 1 0 = true)
theorem Sd75_65_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd75_65_NN s, Sd75_65_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd75_65_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_65_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_65_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_65_z3 i (Nat.zero_le i) hi
def Sd75_65_RootG (s : Nat) : Bool :=
  scr dom_d75_65 Sd75_65_goalM s Sd75_65_pool6G Sd75_65_xsM || Sd75_65_cutHit s (Sd75_65_ori Sd75_65_xsM) || found Sd75_65_SS Sd75_65_NN Sd75_65_idx s (Sd75_65_ori Sd75_65_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_65_rootChecked : span Sd75_65_RootG 2 2 = true := by decide +kernel
theorem Sd75_65_proper_failG : ∀ zs ∈ Sd75_65_xsM.sublists, zs ≠ Sd75_65_xsM → unorientedCov Sd75_65_pairsG zs = false := by decide +kernel
theorem Sd75_65_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d75_65 Sd75_65_goalM s Sd75_65_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd75_65_rootChecked s hmin (by omega)
  unfold Sd75_65_RootG at hr
  rw [scr_no Sd75_65_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd75_65_cutHit_sound hcut (Sd75_65_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd75_65_SD_eq (by decide +kernel) Sd75_65_ori_ok Sd75_65_cutHitH_sound Sd75_65_checked s hs _ hf.1 (Run.perm hf.2 (Sd75_65_ori_ok h))
theorem Sd75_65_noCircuit : Lower dom_d75_65 roots_d75_65 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd75_65_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd75_65_proper_failG Sd75_65_noRunFull
theorem low_d75_65 : Lower dom_d75_65 roots_d75_65 goalT 4 := Sd75_65_noCircuit

def dom_d73_65 : Nat := (47851476196393130 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d73_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d73_65 : Lower dom_d73_65 roots_d73_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((38281180957114504 * 18446744073709551616 + 0), 81, 83)] (by decide +kernel) (by decide +kernel) low_d75_65

def dom_d65_65 : Nat := (12297829382473034410 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d65_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd65_65_pairsG : List (Nat × Nat) := [(67, 83), (69, 85), (69, 101), (71, 87), (71, 103), (73, 89), (75, 91), (75, 107), (77, 93), (77, 109), (79, 95), (79, 111), (81, 83), (81, 85), (81, 89), (81, 113), (97, 101), (97, 113), (99, 103), (99, 107), (99, 115), (105, 107), (105, 109), (105, 121)]
set_option maxRecDepth 100000 in
def Sd65_65_r1sG : List Nat := [67, 69, 69, 71, 71, 73, 75, 75, 77, 77, 79, 79, 81, 81, 81, 81, 97, 97, 99, 99, 99, 105, 105, 105]
set_option maxRecDepth 100000 in
def Sd65_65_r2sG : List Nat := [83, 85, 101, 87, 103, 89, 91, 107, 93, 109, 95, 111, 83, 85, 89, 113, 101, 113, 103, 107, 115, 107, 109, 121]
def Sd65_65_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd65_65_pool6G : List Nat := []
def Sd65_65_xsM : List Nat := roots_d65_65.map (· &&& dom_d65_65)
def Sd65_65_goalM : Nat := goalT &&& dom_d65_65
def Sd65_65_NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 19
  | 5 => 27
  | 6 => 9
  | 7 => 1
  | _ => 0
def Sd65_65_dictT : Nat → List Nat
  | 0 => [(12297827174826158248 * 18446744073709551616 + 0), (12297829339522706080 * 18446744073709551616 + 0), (12297829382472990720 * 18446744073709551616 + 0), (12297641735351828480 * 18446744073709551616 + 0), (12297829379609722880 * 18446744073709551616 + 0), (9838263505978427528 * 18446744073709551616 + 0), (12297818344238653600 * 18446744073709551616 + 0), (12297828652317452800 * 18446744073709551616 + 0), (12249977906276641280 * 18446744073709551616 + 0), (12297818344373395616 * 18446744073709551616 + 0), (9838263505978392576 * 18446744073709551616 + 0), (11574427654092267680 * 18446744073709551616 + 0), (12297791852476139656 * 18446744073709551616 + 0), (12249977906276641450 * 18446744073709551616 + 0), (12297641734779174912 * 18446744073709551616 + 0), (12297791853048793224 * 18446744073709551616 + 0), (11574427654092270250 * 18446744073709551616 + 0), (12297641732488560640 * 18446744073709551616 + 0), (12297791850185490432 * 18446744073709551616 + 0), (12297829381900372104 * 18446744073709551616 + 0), (12249978052305529378 * 18446744073709551616 + 0), (12297828652326365696 * 18446744073709551616 + 0), (12297829379609766570 * 18446744073709551616 + 0), (187647121205930 * 18446744073709551616 + 0), (47851476196393130 * 18446744073709551616 + 0), (12297829382473025672 * 18446744073709551616 + 0), (187649984473770 * 18446744073709551616 + 0), (43690 * 18446744073709551616 + 0), (12297641735351872170 * 18446744073709551616 + 0), (187647121162240 * 18446744073709551616 + 0), (12297828649465282560 * 18446744073709551616 + 0), (12249977906287782570 * 18446744073709551616 + 0), (37529424241186 * 18446744073709551616 + 0), (9838301035402668714 * 18446744073709551616 + 0), (11141290 * 18446744073709551616 + 0), (2863267840 * 18446744073709551616 + 0), (2863311530 * 18446744073709551616 + 0)]
  | _ => []
def Sd65_65_wireAt (i : Nat) : Nat := (Sd65_65_dictT (i / 64)).getD (i % 64) 0
def Sd65_65_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd65_65_stT_L3 : Nat → List (List Nat)
  | 0 => [[3, 0, 1, 4], [5, 6, 7, 2], [5, 8, 9, 2], [10, 8, 6, 2], [11, 12, 7, 2], [8, 6, 0, 2]]
  | _ => []
def Sd65_65_stT_L4 : Nat → List (List Nat)
  | 0 => [[5, 11, 13, 3, 4], [11, 3, 12, 7, 4], [8, 3, 6, 0, 4], [11, 8, 14, 15, 4], [5, 8, 6, 2], [5, 16, 8, 3, 4], [5, 8, 6, 4, 2], [5, 11, 8, 14, 2], [5, 8, 3, 6, 2], [10, 11, 8, 17, 2], [5, 3, 6, 7, 4], [5, 8, 3, 9, 4], [11, 8, 3, 18, 19], [5, 11, 3, 7, 2], [5, 11, 20, 3, 4], [5, 8, 17, 6, 2], [5, 11, 3, 7, 4], [5, 11, 3, 21, 4], [5, 11, 17, 7, 2]]
  | _ => []
def Sd65_65_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 11, 8, 17, 2], [5, 11, 8, 3, 4, 22], [10, 11, 8, 3, 4, 2], [23, 24, 5, 11, 4], [5, 11, 8, 3, 4, 25], [5, 11, 17, 3, 7, 4], [11, 8, 3, 15, 4, 19], [5, 8, 17, 3, 6, 4], [26, 5, 11, 8, 3, 4], [27, 5, 11, 8, 3, 4], [5, 11, 8, 3, 28, 4], [29, 5, 11, 8, 3, 4], [5, 11, 8, 3, 19, 2], [5, 11, 8, 17, 3, 2], [5, 11, 8, 3, 30, 4], [5, 11, 8, 31, 3, 4], [5, 11, 8, 3, 7, 4], [32, 5, 11, 8, 3, 4], [5, 33, 11, 8, 3, 4], [34, 5, 11, 8, 3, 4], [5, 11, 8, 17, 4, 2], [5, 11, 3, 7, 4], [5, 8, 3, 6, 4], [35, 5, 11, 8, 3, 4], [36, 23, 5, 11, 8], [5, 11, 8, 14, 3, 4], [36, 24, 5, 11, 3]]
  | _ => []
def Sd65_65_stT_L6 : Nat → List (List Nat)
  | 0 => [[23, 5, 11, 8, 3, 4], [23, 5, 11, 8, 4], [36, 5, 11, 8, 3], [5, 11, 8, 17, 3, 4], [5, 11, 8, 3, 4, 19], [5, 11, 8, 3, 4, 2], [5, 11, 8, 3, 15, 4], [36, 5, 11, 8, 3, 4], [24, 5, 11, 3, 4]]
  | _ => []
def Sd65_65_stT_L7 : Nat → List (List Nat)
  | 0 => [[5, 11, 8, 3, 4]]
  | _ => []
def Sd65_65_stT : Nat → Nat → List (List Nat)
  | 2 => Sd65_65_stT_L2
  | 3 => Sd65_65_stT_L3
  | 4 => Sd65_65_stT_L4
  | 5 => Sd65_65_stT_L5
  | 6 => Sd65_65_stT_L6
  | 7 => Sd65_65_stT_L7
  | _ => fun _ => []
def Sd65_65_SS (s j : Nat) : List Nat := ((Sd65_65_stT s (j / 64)).getD (j % 64) []).map Sd65_65_wireAt
def Sd65_65_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd65_65_SS s j).map (fun w => (w, projBit Sd65_65_r1sG w, projBit Sd65_65_r2sG w))
theorem Sd65_65_SD_eq (s j : Nat) :
    Sd65_65_SD s j = (Sd65_65_SS s j).map (fun w => (w, projBit Sd65_65_r1sG w, projBit Sd65_65_r2sG w)) := rfl
def Sd65_65_htAt (s i : Nat) : Nat := hk 0 (Sd65_65_SS s i)
def Sd65_65_BM : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 29
  | 5 => 41
  | 6 => 14
  | 7 => 2
  | _ => 1
def Sd65_65_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd65_65_btT_L3 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 3, 3, 4, 4]
  | _ => []
def Sd65_65_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 6, 7, 8, 10, 10, 10, 11, 14, 14, 14, 14, 14, 14, 16, 16, 16, 18]
  | _ => []
def Sd65_65_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 4, 4, 5, 7, 7, 8, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 13, 14, 16, 16, 16, 18, 18, 19, 22, 22, 23, 24, 25, 25, 25]
  | _ => []
def Sd65_65_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 2, 2, 4, 5, 5, 5, 7, 7, 8]
  | _ => []
def Sd65_65_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd65_65_btT : Nat → Nat → List Nat
  | 2 => Sd65_65_btT_L2
  | 3 => Sd65_65_btT_L3
  | 4 => Sd65_65_btT_L4
  | 5 => Sd65_65_btT_L5
  | 6 => Sd65_65_btT_L6
  | 7 => Sd65_65_btT_L7
  | _ => fun _ => []
def Sd65_65_btAt (s b : Nat) : Nat := (Sd65_65_btT s (b / 64)).getD (b % 64) 0
def Sd65_65_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd65_65_htAt s) (Sd65_65_NN s) h1 4 (Sd65_65_btAt s (h1 % Sd65_65_BM s))
def Sd65_65_idx (s : Nat) (zs : List Nat) : Nat := Sd65_65_idxH s (hk 0 zs)
def Sd65_65_hdT : Nat → List (Nat × Nat)
  | 0 => [(843874816, 0), (2, 0), (0, 0), (790785, 0), (1095533056, 0), (1078755840, 0), (1, 0), (1074565632, 0), (823552, 0), (41216, 0), (528640, 0), (545024, 0), (57600, 0), (790784, 0), (819456, 0), (24832, 0), (807168, 0)]
  | _ => []
def Sd65_65_CM : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 28
  | 6 => 8
  | _ => 1
def Sd65_65_cpT_L3 : Nat → List Nat
  | 0 => [244472085217280]
  | _ => []
def Sd65_65_cpT_L4 : Nat → List Nat
  | 0 => [2430355701761, 14211683975168, 3520388268035, 12284661399558, 14277967872001, 20033702658049, 276089798657, 1062669123586, 6196005830660, 719578005506, 6059630460930, 6372262608896, 14498142486529, 29487936438279, 1961148678144, 6914771058693]
  | _ => []
def Sd65_65_cpT_L5 : Nat → List Nat
  | 0 => [7196342943745, 8620400705548, 2002029117446, 6442410704908, 1740082315275, 6745430556674, 8031705759753, 8084560871434, 8455551909890, 1722904543240, 4984092557313, 6955934679041, 2388113227789, 6746260570120, 7758629175302, 9519204925456, 7346199658497, 7764049264646, 1403791015945, 3168316227590, 7859724812290, 8439545724940, 2475834343430, 7674881114127, 9593467830273, 9884751036422, 1290723917825, 9762363473922, 1850717372428, 703381438465, 9083796520966, 3400926035977, 341572190210, 1262022426633, 3398970507279, 9672016134159, 6840131649548, 7391320277008, 765439574024, 2715419934721, 3153000071182, 4443803484162, 307220840450, 4437918351363, 6290696503297, 522526457857, 1538678063114, 846483816449, 7090672107534, 6274359099401, 9389236355073, 3594814685199, 9400259248136, 2985135833096, 8529113513986]
  | _ => []
def Sd65_65_cpT_L6 : Nat → List Nat
  | 0 => [3069454778370, 6070771777537, 14046106091522, 32886337110018, 7166818582529, 24889394331650, 33389705232385, 5888332201986, 11656531148802, 17899421696002, 20237697810438, 12581851561990, 13063379746818, 1195502731266, 31808127696898]
  | _ => []
def Sd65_65_cpT : Nat → Nat → List Nat
  | 3 => Sd65_65_cpT_L3
  | 4 => Sd65_65_cpT_L4
  | 5 => Sd65_65_cpT_L5
  | 6 => Sd65_65_cpT_L6
  | _ => fun _ => []
def Sd65_65_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd65_65_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 6, 9, 11, 14, 15, 15, 16]
  | _ => []
def Sd65_65_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 9, 12, 16, 16, 18, 22, 25, 26, 28, 29, 31, 32, 36, 38, 38, 41, 42, 45, 46, 47, 49, 49, 51, 53, 55]
  | _ => []
def Sd65_65_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 4, 5, 7, 8, 11, 13, 15]
  | _ => []
def Sd65_65_cbT : Nat → Nat → List Nat
  | 3 => Sd65_65_cbT_L3
  | 4 => Sd65_65_cbT_L4
  | 5 => Sd65_65_cbT_L5
  | 6 => Sd65_65_cbT_L6
  | _ => fun _ => []
def Sd65_65_cbAt (s b : Nat) : Nat := (Sd65_65_cbT s (b / 64)).getD (b % 64) 0
def Sd65_65_cpAt (s i : Nat) : Nat := (Sd65_65_cpT s (i / 64)).getD (i % 64) 0
def Sd65_65_cvAt (k : Nat) : Nat :=
  let e := (Sd65_65_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd65_65_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d69_65 roots_d69_65 6 s ws hint
  | 1 => checkCutEntry dom_d73_65 roots_d73_65 5 s ws hint
  | 2 => checkCutEntry dom_d75_65 roots_d75_65 4 s ws hint
  | _ => false
def Sd65_65_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd65_65_cpAt s) (fun k => Sd65_65_checkCutByIdx s ws (Sd65_65_cvAt k)) (h1 / Sd65_65_CM s) 12
    (Sd65_65_cbAt s (h1 % Sd65_65_CM s)) (Sd65_65_cbAt s (h1 % Sd65_65_CM s + 1))
def Sd65_65_cutHit (s : Nat) (ws : List Nat) : Bool := Sd65_65_cutHitH s (hk 0 ws) ws
theorem Sd65_65_cutHitH_sound {u ys} (h : Sd65_65_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d65_65 Sd65_65_goalM u ys := by
  unfold Sd65_65_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd65_65_checkCutByIdx u ys (Sd65_65_cvAt k) = true := hk1
  unfold Sd65_65_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_65 _ hc
  · contradiction
theorem Sd65_65_cutHit_sound {u ys} (h : Sd65_65_cutHit u ys = true) : ¬ RunD dom_d65_65 Sd65_65_goalM u ys := Sd65_65_cutHitH_sound h
def Sd65_65_symsG : List (List (Nat × Nat)) := []
theorem Sd65_65_symsG_ok : Sd65_65_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d65_65 == dom_d65_65) && (applyMoves ms Sd65_65_goalM == Sd65_65_goalM)) = true := by decide +kernel
def Sd65_65_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
set_option maxRecDepth 100000 in
def Sd65_65_xsG : List Nat := [(9838263505978427528 * 18446744073709551616 + 0), (12249977906276641280 * 18446744073709551616 + 0)]
def Sd65_65_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd65_65_symsG cz (hk 0 cz)
def Sd65_65_oriC (zs : List Nat) : List Nat := capply dom_d65_65 Sd65_65_goalM (csel (ckeys Sd65_65_xsG Sd65_65_goalM zs) Sd65_65_netG) zs
def Sd65_65_ori (zs : List Nat) : List Nat := Sd65_65_oriP (Sd65_65_oriC zs)
theorem Sd65_65_ori_ok {u ys} (h : RunD dom_d65_65 Sd65_65_goalM u ys) : RunD dom_d65_65 Sd65_65_goalM u (Sd65_65_ori ys) :=
  pickMin_runD 0 (Sd65_65_oriC ys) (capply_runD (csel (ckeys Sd65_65_xsG Sd65_65_goalM ys) Sd65_65_netG) ys h) Sd65_65_symsG (Sd65_65_oriC ys) (hk 0 (Sd65_65_oriC ys)) Sd65_65_symsG_ok (capply_runD (csel (ckeys Sd65_65_xsG Sd65_65_goalM ys) Sd65_65_netG) ys h)
def Sd65_65_Z (s : Nat) := bar dom_d65_65 Sd65_65_goalM Sd65_65_pairsG Sd65_65_r1sG Sd65_65_r2sG Sd65_65_mpG Sd65_65_SD Sd65_65_SS Sd65_65_NN Sd65_65_htAt Sd65_65_idxH Sd65_65_ori 0 Sd65_65_pool6G Sd65_65_cutHitH s
theorem Sd65_65_z0 : ∀ i, 0 ≤ i → i < 0 → Sd65_65_Z 0 i = true := by omega
theorem Sd65_65_z1 : ∀ i, 0 ≤ i → i < 0 → Sd65_65_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_65_z2 : ∀ i, 0 ≤ i → i < 1 → Sd65_65_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd65_65_Z 2) 1 0 = true)
theorem Sd65_65_z3_0 : span (Sd65_65_Z 3) 4 0 = true := by decide +kernel
theorem Sd65_65_z3_1 : span (Sd65_65_Z 3) 2 4 = true := by decide +kernel
theorem Sd65_65_z3 : ∀ i, 0 ≤ i → i < 6 → Sd65_65_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd65_65_z3_0 i (by omega) (by omega) else span_ok Sd65_65_z3_1 i (by omega) (by omega))
theorem Sd65_65_z4_0 : span (Sd65_65_Z 4) 4 0 = true := by decide +kernel
theorem Sd65_65_z4_1 : span (Sd65_65_Z 4) 4 4 = true := by decide +kernel
theorem Sd65_65_z4_2 : span (Sd65_65_Z 4) 4 8 = true := by decide +kernel
theorem Sd65_65_z4_3 : span (Sd65_65_Z 4) 4 12 = true := by decide +kernel
theorem Sd65_65_z4_4 : span (Sd65_65_Z 4) 3 16 = true := by decide +kernel
theorem Sd65_65_z4 : ∀ i, 0 ≤ i → i < 19 → Sd65_65_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd65_65_z4_0 i (by omega) (by omega) else span_ok Sd65_65_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd65_65_z4_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd65_65_z4_3 i (by omega) (by omega) else span_ok Sd65_65_z4_4 i (by omega) (by omega))))
theorem Sd65_65_z5_0 : span (Sd65_65_Z 5) 4 0 = true := by decide +kernel
theorem Sd65_65_z5_1 : span (Sd65_65_Z 5) 4 4 = true := by decide +kernel
theorem Sd65_65_z5_2 : span (Sd65_65_Z 5) 4 8 = true := by decide +kernel
theorem Sd65_65_z5_3 : span (Sd65_65_Z 5) 4 12 = true := by decide +kernel
theorem Sd65_65_z5_4 : span (Sd65_65_Z 5) 4 16 = true := by decide +kernel
theorem Sd65_65_z5_5 : span (Sd65_65_Z 5) 4 20 = true := by decide +kernel
theorem Sd65_65_z5_6 : span (Sd65_65_Z 5) 3 24 = true := by decide +kernel
theorem Sd65_65_z5 : ∀ i, 0 ≤ i → i < 27 → Sd65_65_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd65_65_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd65_65_z5_1 i (by omega) (by omega) else span_ok Sd65_65_z5_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd65_65_z5_3 i (by omega) (by omega) else span_ok Sd65_65_z5_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd65_65_z5_5 i (by omega) (by omega) else span_ok Sd65_65_z5_6 i (by omega) (by omega))))
theorem Sd65_65_z6_0 : span (Sd65_65_Z 6) 4 0 = true := by decide +kernel
theorem Sd65_65_z6_1 : span (Sd65_65_Z 6) 4 4 = true := by decide +kernel
theorem Sd65_65_z6_2 : span (Sd65_65_Z 6) 1 8 = true := by decide +kernel
theorem Sd65_65_z6 : ∀ i, 0 ≤ i → i < 9 → Sd65_65_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd65_65_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd65_65_z6_1 i (by omega) (by omega) else span_ok Sd65_65_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_65_z7 : ∀ i, 0 ≤ i → i < 1 → Sd65_65_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd65_65_Z 7) 1 0 = true)
theorem Sd65_65_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd65_65_NN s, Sd65_65_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd65_65_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z7 i (Nat.zero_le i) hi
def Sd65_65_RootG (s : Nat) : Bool :=
  scr dom_d65_65 Sd65_65_goalM s Sd65_65_pool6G Sd65_65_xsM || Sd65_65_cutHit s (Sd65_65_ori Sd65_65_xsM) || found Sd65_65_SS Sd65_65_NN Sd65_65_idx s (Sd65_65_ori Sd65_65_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_65_rootChecked : span Sd65_65_RootG 4 4 = true := by decide +kernel
theorem Sd65_65_proper_failG : ∀ zs ∈ Sd65_65_xsM.sublists, zs ≠ Sd65_65_xsM → unorientedCov Sd65_65_pairsG zs = false := by decide +kernel
theorem Sd65_65_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d65_65 Sd65_65_goalM s Sd65_65_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd65_65_rootChecked s hmin (by omega)
  unfold Sd65_65_RootG at hr
  rw [scr_no Sd65_65_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd65_65_cutHit_sound hcut (Sd65_65_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd65_65_SD_eq (by decide +kernel) Sd65_65_ori_ok Sd65_65_cutHitH_sound Sd65_65_checked s hs _ hf.1 (Run.perm hf.2 (Sd65_65_ori_ok h))
theorem Sd65_65_noCircuit : Lower dom_d65_65 roots_d65_65 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd65_65_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd65_65_proper_failG Sd65_65_noRunFull
theorem low_d65_65 : Lower dom_d65_65 roots_d65_65 goalT 8 := Sd65_65_noCircuit

def dom_d19_17 : Nat := (2459528347070365696 * 18446744073709551616 + 2459528347070365696)
set_option maxRecDepth 100000 in
def roots_d19_17 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d19_17 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (18446462603027742720, 48)]
theorem lowT_d19_17 : Lower dom_d69_65 roots_d69_65 (applyMoves isoMv_d19_17 goalT) 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d69_65
theorem low_d19_17 : Lower dom_d19_17 roots_d19_17 goalT 6 :=
  lower_iso isoMv_d19_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d19_17

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459528347070365696 * 18446744073709551616 + 2459528347070365696), 69, 85)] (by decide +kernel) (by decide +kernel) low_d19_17

def dom_d17_17 : Nat := (12297641735351828480 * 18446744073709551616 + 12297641735351828480)
set_option maxRecDepth 100000 in
def roots_d17_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_17 : Lower dom_d17_17 roots_d17_17 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113388281462784 * 18446744073709551616 + 9838113388281462784), 57, 59)] (by decide +kernel) (by decide +kernel) low_d19_17

def dom_d21_17 : Nat := (723390690314813440 * 18446744073709551616 + 723390690314813440)
set_option maxRecDepth 100000 in
def roots_d21_17 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d21_17 : List (Nat × Nat) := [(18446462603027742720, 48)]
theorem lowT_d21_17 : Lower dom_d69_65 roots_d69_65 (applyMoves isoMv_d21_17 goalT) 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d69_65
theorem low_d21_17 : Lower dom_d21_17 roots_d21_17 goalT 6 :=
  lower_iso isoMv_d21_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d21_17

def dom_d5_1 : Nat := (723401728380766730 * 18446744073709551616 + 723401728380766730)
set_option maxRecDepth 100000 in
def roots_d5_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_1 : Lower dom_d5_1 roots_d5_1 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((723390690314813440 * 18446744073709551616 + 723390690314813440), 67, 83)] (by decide +kernel) (by decide +kernel) low_d21_17

def dom_d11_1 : Nat := (9570295239278626 * 18446744073709551616 + 9570295239278626)
set_option maxRecDepth 100000 in
def roots_d11_1 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_1 : Lower dom_d11_1 roots_d11_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9570295239278626 * 18446744073709551616 + 0), 21, 85)] (by decide +kernel) (by decide +kernel) low_d75_65

def dom_d7_7 : Nat := (9259542123273814144 * 18446744073709551616 + 9259542123273814144)
set_option maxRecDepth 100000 in
def roots_d7_7 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd7_7_pairsG : List (Nat × Nat) := [(15, 47), (23, 87), (31, 63), (31, 95), (39, 47), (39, 103), (55, 63), (55, 119), (71, 87), (71, 103), (79, 95), (79, 111)]
set_option maxRecDepth 100000 in
def Sd7_7_r1sG : List Nat := [15, 23, 31, 31, 39, 39, 55, 55, 71, 71, 79, 79]
set_option maxRecDepth 100000 in
def Sd7_7_r2sG : List Nat := [47, 87, 63, 95, 47, 103, 63, 119, 87, 103, 95, 111]
def Sd7_7_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd7_7_pool6G : List Nat := []
def Sd7_7_xsM : List Nat := roots_d7_7.map (· &&& dom_d7_7)
def Sd7_7_goalM : Nat := goalT &&& dom_d7_7
def Sd7_7_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd7_7_dictT : Nat → List Nat
  | 0 => [(9223512776490647552 * 18446744073709551616 + 9223512776490647552), (9259400836029612032 * 18446744073709551616 + 9259400836029612032), (9259542121117908992 * 18446744073709551616 + 9259542121117908992), (9259542123273814144 * 18446744073709551616 + 0)]
  | _ => []
def Sd7_7_wireAt (i : Nat) : Nat := (Sd7_7_dictT (i / 64)).getD (i % 64) 0
def Sd7_7_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd7_7_stT : Nat → Nat → List (List Nat)
  | 3 => Sd7_7_stT_L3
  | _ => fun _ => []
def Sd7_7_SS (s j : Nat) : List Nat := ((Sd7_7_stT s (j / 64)).getD (j % 64) []).map Sd7_7_wireAt
def Sd7_7_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd7_7_SS s j).map (fun w => (w, projBit Sd7_7_r1sG w, projBit Sd7_7_r2sG w))
theorem Sd7_7_SD_eq (s j : Nat) :
    Sd7_7_SD s j = (Sd7_7_SS s j).map (fun w => (w, projBit Sd7_7_r1sG w, projBit Sd7_7_r2sG w)) := rfl
def Sd7_7_htAt (s i : Nat) : Nat := hk 0 (Sd7_7_SS s i)
def Sd7_7_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd7_7_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd7_7_btT : Nat → Nat → List Nat
  | 3 => Sd7_7_btT_L3
  | _ => fun _ => []
def Sd7_7_btAt (s b : Nat) : Nat := (Sd7_7_btT s (b / 64)).getD (b % 64) 0
def Sd7_7_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd7_7_htAt s) (Sd7_7_NN s) h1 4 (Sd7_7_btAt s (h1 % Sd7_7_BM s))
def Sd7_7_idx (s : Nat) (zs : List Nat) : Nat := Sd7_7_idxH s (hk 0 zs)
def Sd7_7_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd7_7_CM : Nat → Nat
  | _ => 1
def Sd7_7_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd7_7_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd7_7_cbAt (s b : Nat) : Nat := (Sd7_7_cbT s (b / 64)).getD (b % 64) 0
def Sd7_7_cpAt (s i : Nat) : Nat := (Sd7_7_cpT s (i / 64)).getD (i % 64) 0
def Sd7_7_cvAt (k : Nat) : Nat :=
  let e := (Sd7_7_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd7_7_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd7_7_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd7_7_cpAt s) (fun k => Sd7_7_checkCutByIdx s ws (Sd7_7_cvAt k)) (h1 / Sd7_7_CM s) 12
    (Sd7_7_cbAt s (h1 % Sd7_7_CM s)) (Sd7_7_cbAt s (h1 % Sd7_7_CM s + 1))
def Sd7_7_cutHit (s : Nat) (ws : List Nat) : Bool := Sd7_7_cutHitH s (hk 0 ws) ws
theorem Sd7_7_cutHitH_sound {u ys} (h : Sd7_7_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d7_7 Sd7_7_goalM u ys := by
  unfold Sd7_7_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd7_7_checkCutByIdx u ys (Sd7_7_cvAt k) = true := hk1
  unfold Sd7_7_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd7_7_cutHit_sound {u ys} (h : Sd7_7_cutHit u ys = true) : ¬ RunD dom_d7_7 Sd7_7_goalM u ys := Sd7_7_cutHitH_sound h
def Sd7_7_symsG : List (List (Nat × Nat)) := [[((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]]
theorem Sd7_7_symsG_ok : Sd7_7_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d7_7 == dom_d7_7) && (applyMoves ms Sd7_7_goalM == Sd7_7_goalM)) = true := by decide +kernel
def Sd7_7_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd7_7_xsG : List Nat := []
def Sd7_7_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd7_7_symsG cz (hk 0 cz)
def Sd7_7_oriC (zs : List Nat) : List Nat := capply dom_d7_7 Sd7_7_goalM (csel (ckeys Sd7_7_xsG Sd7_7_goalM zs) Sd7_7_netG) zs
def Sd7_7_ori (zs : List Nat) : List Nat := Sd7_7_oriP (Sd7_7_oriC zs)
theorem Sd7_7_ori_ok {u ys} (h : RunD dom_d7_7 Sd7_7_goalM u ys) : RunD dom_d7_7 Sd7_7_goalM u (Sd7_7_ori ys) :=
  pickMin_runD 0 (Sd7_7_oriC ys) (capply_runD (csel (ckeys Sd7_7_xsG Sd7_7_goalM ys) Sd7_7_netG) ys h) Sd7_7_symsG (Sd7_7_oriC ys) (hk 0 (Sd7_7_oriC ys)) Sd7_7_symsG_ok (capply_runD (csel (ckeys Sd7_7_xsG Sd7_7_goalM ys) Sd7_7_netG) ys h)
def Sd7_7_Z (s : Nat) := bar dom_d7_7 Sd7_7_goalM Sd7_7_pairsG Sd7_7_r1sG Sd7_7_r2sG Sd7_7_mpG Sd7_7_SD Sd7_7_SS Sd7_7_NN Sd7_7_htAt Sd7_7_idxH Sd7_7_ori 0 Sd7_7_pool6G Sd7_7_cutHitH s
theorem Sd7_7_z0 : ∀ i, 0 ≤ i → i < 0 → Sd7_7_Z 0 i = true := by omega
theorem Sd7_7_z1 : ∀ i, 0 ≤ i → i < 0 → Sd7_7_Z 1 i = true := by omega
theorem Sd7_7_z2 : ∀ i, 0 ≤ i → i < 0 → Sd7_7_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_7_z3 : ∀ i, 0 ≤ i → i < 1 → Sd7_7_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd7_7_Z 3) 1 0 = true)
theorem Sd7_7_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd7_7_NN s, Sd7_7_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd7_7_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_7_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_7_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_7_z3 i (Nat.zero_le i) hi
def Sd7_7_RootG (s : Nat) : Bool :=
  scr dom_d7_7 Sd7_7_goalM s Sd7_7_pool6G Sd7_7_xsM || Sd7_7_cutHit s (Sd7_7_ori Sd7_7_xsM) || found Sd7_7_SS Sd7_7_NN Sd7_7_idx s (Sd7_7_ori Sd7_7_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_7_rootChecked : span Sd7_7_RootG 1 3 = true := by decide +kernel
theorem Sd7_7_proper_failG : ∀ zs ∈ Sd7_7_xsM.sublists, zs ≠ Sd7_7_xsM → unorientedCov Sd7_7_pairsG zs = false := by decide +kernel
theorem Sd7_7_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d7_7 Sd7_7_goalM s Sd7_7_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd7_7_rootChecked s hmin (by omega)
  unfold Sd7_7_RootG at hr
  rw [scr_no Sd7_7_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd7_7_cutHit_sound hcut (Sd7_7_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd7_7_SD_eq (by decide +kernel) Sd7_7_ori_ok Sd7_7_cutHitH_sound Sd7_7_checked s hs _ hf.1 (Run.perm hf.2 (Sd7_7_ori_ok h))
theorem Sd7_7_noCircuit : Lower dom_d7_7 roots_d7_7 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd7_7_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd7_7_proper_failG Sd7_7_noRunFull
theorem low_d7_7 : Lower dom_d7_7 roots_d7_7 goalT 4 := Sd7_7_noCircuit

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 99, 103)] (by decide +kernel) (by decide +kernel) low_d7_7

def dom_d35_33 : Nat := (2459565875921944576 * 18446744073709551616 + 2459565875921944576)
set_option maxRecDepth 100000 in
def roots_d35_33 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd35_33_pairsG : List (Nat × Nat) := [(37, 45), (37, 101), (41, 45), (49, 113), (53, 61), (53, 117), (57, 61), (57, 121), (97, 101), (97, 113), (105, 109), (105, 121)]
set_option maxRecDepth 100000 in
def Sd35_33_r1sG : List Nat := [37, 37, 41, 49, 53, 53, 57, 57, 97, 97, 105, 105]
set_option maxRecDepth 100000 in
def Sd35_33_r2sG : List Nat := [45, 101, 45, 113, 61, 117, 61, 121, 101, 113, 109, 121]
def Sd35_33_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd35_33_pool6G : List Nat := []
def Sd35_33_xsM : List Nat := roots_d35_33.map (· &&& dom_d35_33)
def Sd35_33_goalM : Nat := goalT &&& dom_d35_33
def Sd35_33_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd35_33_dictT : Nat → List Nat
  | 0 => [(2314885530279477248 * 18446744073709551616 + 2314885530279477248), (2449995580684894208 * 18446744073709551616 + 2449995580684894208), (2459528346497712128 * 18446744073709551616 + 2459528346497712128), (2459565875921944576 * 18446744073709551616 + 0)]
  | _ => []
def Sd35_33_wireAt (i : Nat) : Nat := (Sd35_33_dictT (i / 64)).getD (i % 64) 0
def Sd35_33_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd35_33_stT : Nat → Nat → List (List Nat)
  | 3 => Sd35_33_stT_L3
  | _ => fun _ => []
def Sd35_33_SS (s j : Nat) : List Nat := ((Sd35_33_stT s (j / 64)).getD (j % 64) []).map Sd35_33_wireAt
def Sd35_33_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd35_33_SS s j).map (fun w => (w, projBit Sd35_33_r1sG w, projBit Sd35_33_r2sG w))
theorem Sd35_33_SD_eq (s j : Nat) :
    Sd35_33_SD s j = (Sd35_33_SS s j).map (fun w => (w, projBit Sd35_33_r1sG w, projBit Sd35_33_r2sG w)) := rfl
def Sd35_33_htAt (s i : Nat) : Nat := hk 0 (Sd35_33_SS s i)
def Sd35_33_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd35_33_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd35_33_btT : Nat → Nat → List Nat
  | 3 => Sd35_33_btT_L3
  | _ => fun _ => []
def Sd35_33_btAt (s b : Nat) : Nat := (Sd35_33_btT s (b / 64)).getD (b % 64) 0
def Sd35_33_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd35_33_htAt s) (Sd35_33_NN s) h1 4 (Sd35_33_btAt s (h1 % Sd35_33_BM s))
def Sd35_33_idx (s : Nat) (zs : List Nat) : Nat := Sd35_33_idxH s (hk 0 zs)
def Sd35_33_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd35_33_CM : Nat → Nat
  | _ => 1
def Sd35_33_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd35_33_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd35_33_cbAt (s b : Nat) : Nat := (Sd35_33_cbT s (b / 64)).getD (b % 64) 0
def Sd35_33_cpAt (s i : Nat) : Nat := (Sd35_33_cpT s (i / 64)).getD (i % 64) 0
def Sd35_33_cvAt (k : Nat) : Nat :=
  let e := (Sd35_33_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd35_33_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd35_33_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd35_33_cpAt s) (fun k => Sd35_33_checkCutByIdx s ws (Sd35_33_cvAt k)) (h1 / Sd35_33_CM s) 12
    (Sd35_33_cbAt s (h1 % Sd35_33_CM s)) (Sd35_33_cbAt s (h1 % Sd35_33_CM s + 1))
def Sd35_33_cutHit (s : Nat) (ws : List Nat) : Bool := Sd35_33_cutHitH s (hk 0 ws) ws
theorem Sd35_33_cutHitH_sound {u ys} (h : Sd35_33_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d35_33 Sd35_33_goalM u ys := by
  unfold Sd35_33_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd35_33_checkCutByIdx u ys (Sd35_33_cvAt k) = true := hk1
  unfold Sd35_33_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd35_33_cutHit_sound {u ys} (h : Sd35_33_cutHit u ys = true) : ¬ RunD dom_d35_33 Sd35_33_goalM u ys := Sd35_33_cutHitH_sound h
def Sd35_33_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
theorem Sd35_33_symsG_ok : Sd35_33_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d35_33 == dom_d35_33) && (applyMoves ms Sd35_33_goalM == Sd35_33_goalM)) = true := by decide +kernel
def Sd35_33_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd35_33_xsG : List Nat := []
def Sd35_33_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd35_33_symsG cz (hk 0 cz)
def Sd35_33_oriC (zs : List Nat) : List Nat := capply dom_d35_33 Sd35_33_goalM (csel (ckeys Sd35_33_xsG Sd35_33_goalM zs) Sd35_33_netG) zs
def Sd35_33_ori (zs : List Nat) : List Nat := Sd35_33_oriP (Sd35_33_oriC zs)
theorem Sd35_33_ori_ok {u ys} (h : RunD dom_d35_33 Sd35_33_goalM u ys) : RunD dom_d35_33 Sd35_33_goalM u (Sd35_33_ori ys) :=
  pickMin_runD 0 (Sd35_33_oriC ys) (capply_runD (csel (ckeys Sd35_33_xsG Sd35_33_goalM ys) Sd35_33_netG) ys h) Sd35_33_symsG (Sd35_33_oriC ys) (hk 0 (Sd35_33_oriC ys)) Sd35_33_symsG_ok (capply_runD (csel (ckeys Sd35_33_xsG Sd35_33_goalM ys) Sd35_33_netG) ys h)
def Sd35_33_Z (s : Nat) := bar dom_d35_33 Sd35_33_goalM Sd35_33_pairsG Sd35_33_r1sG Sd35_33_r2sG Sd35_33_mpG Sd35_33_SD Sd35_33_SS Sd35_33_NN Sd35_33_htAt Sd35_33_idxH Sd35_33_ori 0 Sd35_33_pool6G Sd35_33_cutHitH s
theorem Sd35_33_z0 : ∀ i, 0 ≤ i → i < 0 → Sd35_33_Z 0 i = true := by omega
theorem Sd35_33_z1 : ∀ i, 0 ≤ i → i < 0 → Sd35_33_Z 1 i = true := by omega
theorem Sd35_33_z2 : ∀ i, 0 ≤ i → i < 0 → Sd35_33_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_33_z3 : ∀ i, 0 ≤ i → i < 1 → Sd35_33_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd35_33_Z 3) 1 0 = true)
theorem Sd35_33_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd35_33_NN s, Sd35_33_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd35_33_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_33_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_33_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_33_z3 i (Nat.zero_le i) hi
def Sd35_33_RootG (s : Nat) : Bool :=
  scr dom_d35_33 Sd35_33_goalM s Sd35_33_pool6G Sd35_33_xsM || Sd35_33_cutHit s (Sd35_33_ori Sd35_33_xsM) || found Sd35_33_SS Sd35_33_NN Sd35_33_idx s (Sd35_33_ori Sd35_33_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_33_rootChecked : span Sd35_33_RootG 1 3 = true := by decide +kernel
theorem Sd35_33_proper_failG : ∀ zs ∈ Sd35_33_xsM.sublists, zs ≠ Sd35_33_xsM → unorientedCov Sd35_33_pairsG zs = false := by decide +kernel
theorem Sd35_33_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d35_33 Sd35_33_goalM s Sd35_33_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd35_33_rootChecked s hmin (by omega)
  unfold Sd35_33_RootG at hr
  rw [scr_no Sd35_33_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd35_33_cutHit_sound hcut (Sd35_33_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd35_33_SD_eq (by decide +kernel) Sd35_33_ori_ok Sd35_33_cutHitH_sound Sd35_33_checked s hs _ hf.1 (Run.perm hf.2 (Sd35_33_ori_ok h))
theorem Sd35_33_noCircuit : Lower dom_d35_33 roots_d35_33 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd35_33_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd35_33_proper_failG Sd35_33_noRunFull
theorem low_d35_33 : Lower dom_d35_33 roots_d35_33 goalT 4 := Sd35_33_noCircuit

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_33 : Lower dom_d33_33 roots_d33_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263503687778304 * 18446744073709551616 + 9838263503687778304), 41, 43)] (by decide +kernel) (by decide +kernel) low_d35_33

def dom_d49_33 : Nat := (187647121162240 * 18446744073709551616 + 187647121162240)
set_option maxRecDepth 100000 in
def roots_d49_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d49_33 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (14757395258967641292, 62), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d49_33 : Lower dom_d35_33 roots_d35_33 (applyMoves isoMv_d49_33 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d35_33
theorem low_d49_33 : Lower dom_d49_33 roots_d49_33 goalT 4 :=
  lower_iso isoMv_d49_33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d49_33

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(11, 43), (13, 45), (15, 47), (19, 83), (21, 85), (23, 87), (25, 89), (27, 59), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (35, 43), (37, 45), (37, 101), (39, 47), (39, 103), (41, 43), (41, 45), (49, 113), (51, 59), (51, 115), (53, 61), (53, 117), (55, 63), (55, 119), (57, 59), (57, 61), (57, 121), (67, 83), (69, 85), (69, 101), (71, 87), (71, 103), (73, 89), (75, 91), (75, 107), (77, 93), (77, 109), (79, 95), (79, 111), (81, 83), (81, 85), (81, 89), (81, 113), (97, 101), (97, 113), (99, 103), (99, 107), (99, 115), (105, 107), (105, 109), (105, 121)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [11, 13, 15, 19, 21, 23, 25, 27, 27, 29, 29, 31, 31, 35, 37, 37, 39, 39, 41, 41, 49, 51, 51, 53, 53, 55, 55, 57, 57, 57, 67, 69, 69, 71, 71, 73, 75, 75, 77, 77, 79, 79, 81, 81, 81, 81, 97, 97, 99, 99, 99, 105, 105, 105]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [43, 45, 47, 83, 85, 87, 89, 59, 91, 61, 93, 63, 95, 43, 45, 101, 47, 103, 43, 45, 113, 59, 115, 61, 117, 63, 119, 59, 61, 121, 83, 85, 101, 87, 103, 89, 91, 107, 93, 109, 95, 111, 83, 85, 89, 113, 101, 113, 103, 107, 115, 107, 109, 121]
def Sd1_1_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 77
  | 7 => 104
  | 8 => 17
  | 9 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(12105860519154985128 * 18446744073709551616 + 12105860519154985128), (12295014589755599520 * 18446744073709551616 + 12295014589755599520), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 0), (12150897202623457448 * 18446744073709551616 + 12150897202623457448), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12249977906287782570 * 18446744073709551616 + 12249977906287782570), (11574427654092267680 * 18446744073709551616 + 11574427654092267680), (9838263505978427528 * 18446744073709551616 + 9838263505978427528), (12249977903435612330 * 18446744073709551616 + 12249977903435612330), (12153149036796881064 * 18446744073709551616 + 12153149036796881064), (12295014586892943360 * 18446744073709551616 + 12295014586892943360), (12297829382461893120 * 18446744073709551616 + 12297829382461893120), (12249977906287651496 * 18446744073709551616 + 12249977906287651496), (12150897199793831936 * 18446744073709551616 + 12150897199793831936), (12153149033967255552 * 18446744073709551616 + 12153149033967255552), (12297829381900372104 * 18446744073709551616 + 12297829381900372104), (12297266423918537216 * 18446744073709551616 + 12297266423918537216), (12105860519143974912 * 18446744073709551616 + 12105860519143974912), (12297829382439348392 * 18446744073709551616 + 12297829382439348392), (12295014589587824800 * 18446744073709551616 + 12295014589587824800), (2863311530 * 18446744073709551616 + 2863311530), (11574427654260697770 * 18446744073709551616 + 11574427654260697770), (144680348505778858 * 18446744073709551616 + 144680348505778858), (11574427654260042400 * 18446744073709551616 + 11574427654260042400), (47851476195737760 * 18446744073709551616 + 47851476195737760), (12297266423929547432 * 18446744073709551616 + 12297266423929547432), (12288259087233755784 * 18446744073709551616 + 12288259087233755784), (47851476185251840 * 18446744073709551616 + 47851476185251840), (12297829382428338176 * 18446744073709551616 + 12297829382428338176), (12153149036785870848 * 18446744073709551616 + 12153149036785870848), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12297828652317452800 * 18446744073709551616 + 12297828652317452800), (2852170240 * 18446744073709551616 + 2852170240), (47851476196393130 * 18446744073709551616 + 47851476196393130), (2814792717434890 * 18446744073709551616 + 2814792717434890), (9847833801215477896 * 18446744073709551616 + 9847833801215477896), (2459565876494606882 * 18446744073709551616 + 2459565876494606882), (12297266421066366976 * 18446744073709551616 + 12297266421066366976), (723401728380766730 * 18446744073709551616 + 723401728380766730), (11141290 * 18446744073709551616 + 11141290), (12250540864820128258 * 18446744073709551616 + 12250540864820128258), (144680345676153346 * 18446744073709551616 + 144680345676153346), (47288517652906152 * 18446744073709551616 + 47288517652906152), (2829625512 * 18446744073709551616 + 2829625512), (187647121205930 * 18446744073709551616 + 187647121205930), (12249977906287782400 * 18446744073709551616 + 12249977906287782400), (12249977906278869538 * 18446744073709551616 + 12249977906278869538), (9799982325030226056 * 18446744073709551616 + 9799982325030226056), (12249977906277296650 * 18446744073709551616 + 12249977906277296650), (9838263506548861576 * 18446744073709551616 + 9838263506548861576), (2814795580091050 * 18446744073709551616 + 2814795580091050), (730155581610 * 18446744073709551616 + 730155581610), (12297829379643408898 * 18446744073709551616 + 12297829379643408898), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (12297829382470806152 * 18446744073709551616 + 12297829382470806152), (12249977906108866560 * 18446744073709551616 + 12249977906108866560), (12297829382304604320 * 18446744073709551616 + 12297829382304604320), (168430090 * 18446744073709551616 + 168430090), (47850746051952640 * 18446744073709551616 + 47850746051952640), (12297641735340687360 * 18446744073709551616 + 12297641735340687360), (9838263506551089834 * 18446744073709551616 + 9838263506551089834), (187649984473770 * 18446744073709551616 + 187649984473770)]
  | 1 => [(2863267840 * 18446744073709551616 + 2863267840), (12297829382472379040 * 18446744073709551616 + 12297829382472379040), (12297829382461849600 * 18446744073709551616 + 12297829382461849600), (572662306 * 18446744073709551616 + 572662306), (12249790989299875840 * 18446744073709551616 + 12249790989299875840)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd1_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 6, 7, 2, 3, 4], [8, 0, 6, 2, 3, 4], [9, 8, 10, 2, 4], [11, 6, 12, 2, 13, 4], [11, 7, 1, 2, 3, 4], [8, 11, 14, 2, 3, 4], [15, 11, 6, 2, 3, 4]]
  | _ => []
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[8, 16, 6, 2, 3, 17, 4], [8, 11, 6, 18, 2, 3, 4], [8, 19, 6, 2, 3, 20, 4], [11, 6, 21, 2, 3, 4], [22, 23, 11, 6, 2, 3, 4], [24, 8, 11, 6, 2, 3, 4], [22, 9, 25, 6, 2, 4], [19, 11, 1, 2, 3, 4], [8, 16, 6, 2, 17, 4], [26, 9, 8, 6, 2, 3, 4], [9, 16, 6, 1, 2, 3, 4], [8, 16, 6, 27, 2, 3, 4], [22, 23, 11, 6, 2, 4], [8, 16, 6, 28, 2, 3, 4], [29, 8, 11, 6, 2, 3, 4], [8, 11, 6, 2, 3, 30, 4], [8, 31, 11, 6, 2, 3, 4], [9, 8, 32, 2, 33, 3, 4], [22, 11, 6, 1, 2, 3, 4], [11, 32, 1, 2, 3, 4], [34, 9, 8, 7, 2, 4], [35, 11, 1, 2, 3, 4], [36, 11, 6, 2, 3, 4], [9, 8, 6, 18, 2, 3, 4], [37, 8, 6, 2, 3, 4], [8, 19, 27, 2, 3, 4], [22, 35, 38, 8, 2, 4], [8, 11, 6, 39, 2, 3, 4], [8, 11, 6, 7, 2, 3, 4], [22, 11, 6, 1, 2, 4], [22, 35, 40, 9, 2, 4], [8, 16, 11, 6, 2, 13, 4], [24, 9, 8, 6, 2, 3, 4], [29, 37, 8, 6, 2, 3, 4], [41, 9, 8, 32, 2, 4], [35, 40, 38, 2, 3, 4], [9, 8, 6, 12, 2, 13, 4], [8, 11, 6, 42, 2, 3, 4], [43, 6, 1, 2, 3, 4], [8, 16, 6, 2, 3, 20, 4], [9, 8, 7, 1, 2, 3, 4], [11, 6, 12, 1, 2, 3, 4], [22, 40, 38, 6, 2, 4], [35, 37, 8, 2, 3, 4], [44, 8, 11, 6, 2, 3, 4], [45, 8, 11, 6, 2, 3, 4], [8, 19, 11, 2, 3, 13, 4], [9, 8, 6, 39, 2, 3, 4], [9, 8, 31, 6, 2, 3, 4], [22, 46, 35, 9, 8, 4], [22, 35, 8, 11, 2, 4], [9, 8, 6, 47, 2, 3, 4], [8, 11, 32, 27, 2, 3, 4], [11, 6, 12, 2, 3, 4], [40, 9, 32, 2, 13, 4], [9, 8, 6, 48, 2, 3, 4], [49, 8, 6, 7, 2, 3, 4], [35, 43, 8, 2, 3, 4], [11, 6, 1, 2, 3, 13, 4], [41, 8, 11, 6, 2, 3, 4], [16, 11, 6, 1, 2, 3, 4], [9, 8, 6, 50, 2, 3, 4], [8, 11, 32, 2, 3, 13, 4], [9, 8, 6, 7, 2, 3, 4]]
  | 1 => [[9, 8, 16, 6, 2, 13, 4], [8, 16, 6, 2, 20, 4], [22, 43, 8, 6, 2, 4], [9, 8, 6, 42, 2, 3, 4], [23, 11, 6, 2, 3, 4], [22, 51, 8, 6, 2, 4], [52, 9, 8, 6, 2, 3, 4], [53, 9, 8, 6, 2, 3, 4], [8, 11, 6, 2, 3, 54, 4], [9, 11, 6, 12, 2, 3, 4], [46, 9, 8, 32, 13, 4], [9, 8, 7, 28, 2, 3, 4], [8, 11, 32, 2, 13, 4]]
  | _ => []
def Sd1_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[9, 8, 32, 1, 2, 3, 4], [9, 8, 6, 55, 2, 33, 3, 4], [9, 8, 6, 2, 3, 56, 4], [22, 35, 9, 8, 6, 2, 3, 4], [9, 8, 57, 6, 2, 3, 58, 4], [41, 9, 8, 6, 2, 3, 4], [9, 8, 11, 6, 2, 3, 13, 4], [35, 9, 8, 2, 3, 13, 4], [22, 9, 8, 23, 6, 2, 3, 4], [46, 35, 9, 8, 3, 4], [59, 9, 8, 6, 2, 3, 4], [22, 9, 8, 11, 6, 2, 3, 4], [22, 9, 8, 6, 7, 2, 3, 4], [60, 35, 9, 8, 2, 3, 4], [22, 46, 9, 8, 6, 3, 4], [22, 35, 9, 8, 2, 3, 4], [9, 8, 6, 61, 2, 3, 4], [9, 8, 23, 6, 2, 3, 4], [35, 38, 8, 2, 3, 4], [35, 9, 8, 6, 2, 3, 58, 4], [22, 9, 8, 6, 2, 17, 4], [9, 8, 6, 7, 2, 3, 4], [22, 38, 8, 6, 2, 3, 4], [34, 22, 9, 8, 6, 2, 4], [22, 9, 62, 8, 6, 2, 4], [22, 9, 8, 6, 55, 2, 4], [60, 9, 8, 6, 2, 3, 4], [22, 9, 8, 32, 6, 2, 3, 4], [35, 9, 8, 6, 55, 2, 3, 4], [35, 9, 8, 2, 3, 58, 4], [63, 9, 8, 6, 2, 3, 4], [35, 40, 9, 2, 3, 4], [22, 9, 8, 6, 28, 2, 3, 4], [9, 8, 32, 2, 3, 13, 4], [9, 8, 6, 12, 2, 3, 4], [9, 8, 16, 6, 2, 3, 4], [38, 8, 6, 2, 3, 58, 4], [22, 40, 9, 6, 2, 3, 4], [9, 8, 32, 6, 2, 3, 58, 4], [9, 8, 6, 2, 33, 3, 4], [22, 35, 9, 8, 6, 2, 4], [9, 8, 6, 27, 2, 3, 4], [43, 9, 8, 6, 2, 3, 4], [64, 9, 8, 6, 2, 3, 4], [35, 8, 11, 2, 3, 4], [40, 9, 6, 28, 2, 3, 4], [9, 8, 32, 6, 55, 2, 3, 4], [22, 9, 8, 6, 7, 2, 4], [22, 9, 8, 6, 2, 13, 4], [22, 8, 11, 6, 2, 3, 4], [22, 46, 9, 8, 6, 4], [22, 35, 9, 8, 2, 4], [40, 9, 6, 2, 3, 17, 4], [36, 9, 8, 6, 2, 3, 4], [46, 35, 9, 8, 6, 3, 4], [22, 38, 8, 6, 2, 4], [29, 35, 9, 8, 2, 3, 4], [8, 16, 11, 6, 2, 3, 4], [22, 9, 8, 32, 6, 2, 4], [9, 8, 6, 2, 3, 65, 4], [8, 11, 6, 28, 2, 3, 4], [35, 9, 8, 1, 2, 3, 4], [46, 9, 8, 6, 3, 13, 4], [22, 9, 8, 6, 1, 2, 3, 4]]
  | 1 => [[22, 9, 8, 6, 2, 58, 4], [29, 9, 8, 6, 2, 3, 4], [22, 9, 8, 6, 28, 2, 4], [9, 8, 32, 2, 13, 4], [8, 11, 6, 2, 3, 17, 4], [8, 11, 6, 27, 2, 3, 4], [22, 40, 9, 6, 2, 4], [43, 8, 11, 6, 2, 3, 4], [38, 8, 6, 2, 3, 13, 4], [8, 19, 11, 6, 2, 3, 4], [35, 40, 9, 6, 2, 3, 4], [64, 22, 9, 8, 6, 2, 4], [9, 8, 6, 2, 3, 20, 4], [46, 9, 8, 32, 6, 3, 4], [43, 8, 6, 2, 3, 4], [40, 9, 6, 2, 3, 13, 4], [22, 8, 11, 6, 2, 4], [11, 6, 1, 2, 3, 4], [40, 38, 6, 2, 3, 4], [9, 8, 6, 21, 2, 3, 4], [35, 9, 8, 11, 2, 3, 4], [35, 8, 11, 6, 2, 3, 4], [9, 8, 6, 2, 3, 66, 4], [40, 9, 32, 6, 2, 3, 4], [8, 11, 6, 2, 3, 13, 4], [22, 9, 8, 6, 1, 2, 4], [8, 11, 6, 2, 3, 20, 4], [9, 8, 16, 11, 6, 2, 3, 4], [8, 11, 32, 6, 2, 3, 4], [35, 9, 8, 2, 3, 17, 4], [9, 8, 6, 1, 2, 3, 13, 4], [35, 9, 8, 55, 2, 3, 4], [38, 8, 6, 1, 2, 3, 4], [67, 9, 8, 6, 2, 3, 4], [9, 62, 8, 6, 2, 3, 4], [22, 9, 8, 23, 6, 2, 4], [22, 9, 8, 11, 6, 2, 4], [9, 8, 6, 12, 1, 2, 3, 4], [9, 11, 6, 1, 2, 3, 4], [22, 9, 8, 68, 6, 2, 4]]
  | _ => []
def Sd1_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[8, 11, 6, 2, 3, 4], [9, 8, 68, 6, 2, 3, 4], [9, 8, 6, 2, 3, 13, 4], [9, 8, 6, 55, 2, 3, 4], [22, 9, 8, 6, 2, 3, 4], [40, 9, 6, 2, 3, 4], [22, 9, 8, 6, 2, 4], [38, 8, 6, 2, 3, 4], [35, 9, 8, 2, 3, 4], [9, 8, 6, 2, 3, 58, 4], [35, 9, 8, 6, 2, 3, 4], [9, 8, 6, 2, 3, 17, 4], [9, 8, 11, 6, 2, 3, 4], [9, 8, 6, 28, 2, 3, 4], [46, 9, 8, 6, 3, 4], [9, 8, 6, 1, 2, 3, 4], [9, 8, 32, 6, 2, 3, 4]]
  | _ => []
def Sd1_1_stT_L9 : Nat → List (List Nat)
  | 0 => [[9, 8, 6, 2, 3, 4]]
  | _ => []
def Sd1_1_stT : Nat → Nat → List (List Nat)
  | 4 => Sd1_1_stT_L4
  | 5 => Sd1_1_stT_L5
  | 6 => Sd1_1_stT_L6
  | 7 => Sd1_1_stT_L7
  | 8 => Sd1_1_stT_L8
  | 9 => Sd1_1_stT_L9
  | _ => fun _ => []
def Sd1_1_SS (s j : Nat) : List Nat := ((Sd1_1_stT s (j / 64)).getD (j % 64) []).map Sd1_1_wireAt
def Sd1_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w))
theorem Sd1_1_SD_eq (s j : Nat) :
    Sd1_1_SD s j = (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w)) := rfl
def Sd1_1_htAt (s i : Nat) : Nat := hk 0 (Sd1_1_SS s i)
def Sd1_1_BM : Nat → Nat
  | 4 => 2
  | 5 => 11
  | 6 => 116
  | 7 => 157
  | 8 => 26
  | 9 => 2
  | _ => 1
def Sd1_1_btT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 2, 3, 3, 4, 4, 5, 5]
  | _ => []
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 8, 9, 10, 10, 11, 11, 11, 11, 11, 12, 14, 14, 15, 15, 15, 16, 16, 16, 18, 18, 20, 20, 21, 21, 22, 22, 22, 24, 24, 24, 24, 25, 26, 27, 28, 28, 28, 28, 31, 33, 35, 36, 36, 37, 38, 38]
  | 1 => [39, 39, 39, 40, 40, 40, 40, 41, 42, 44, 45, 45, 45, 46, 47, 49, 50, 50, 50, 51, 52, 52, 54, 54, 54, 55, 56, 59, 59, 60, 60, 61, 61, 62, 63, 64, 65, 66, 66, 66, 66, 68, 70, 70, 71, 71, 72, 73, 73, 75, 75, 76]
  | _ => []
def Sd1_1_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 6, 6, 6, 7, 7, 8, 10, 11, 13, 15, 16, 17, 18, 21, 22, 22, 23, 24, 27, 27, 27, 27, 28, 28, 28, 30, 30, 31, 32, 34, 35, 38, 38, 38, 38, 38, 38, 39, 39, 39, 41, 41, 42, 43, 43, 44, 44, 46, 46, 47, 50, 51, 52, 53, 53, 53, 54, 54, 56, 56]
  | 1 => [56, 57, 58, 58, 59, 60, 62, 62, 63, 64, 66, 68, 69, 71, 72, 74, 74, 74, 74, 74, 75, 77, 78, 78, 78, 79, 79, 79, 79, 79, 80, 80, 81, 81, 81, 81, 81, 82, 85, 86, 86, 86, 86, 86, 88, 88, 88, 88, 88, 89, 89, 90, 91, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 93]
  | 2 => [93, 94, 94, 94, 95, 95, 96, 96, 96, 96, 96, 96, 97, 97, 98, 99, 99, 100, 100, 101, 102, 102, 102, 102, 103, 103, 103, 103, 104]
  | _ => []
def Sd1_1_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 3, 3, 3, 3, 3, 4, 6, 6, 6, 6, 7, 7, 7, 8, 11, 12, 14, 14, 15, 15, 16, 16]
  | _ => []
def Sd1_1_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_1_btT : Nat → Nat → List Nat
  | 4 => Sd1_1_btT_L4
  | 5 => Sd1_1_btT_L5
  | 6 => Sd1_1_btT_L6
  | 7 => Sd1_1_btT_L7
  | 8 => Sd1_1_btT_L8
  | 9 => Sd1_1_btT_L9
  | _ => fun _ => []
def Sd1_1_btAt (s b : Nat) : Nat := (Sd1_1_btT s (b / 64)).getD (b % 64) 0
def Sd1_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_1_htAt s) (Sd1_1_NN s) h1 4 (Sd1_1_btAt s (h1 % Sd1_1_BM s))
def Sd1_1_idx (s : Nat) (zs : List Nat) : Nat := Sd1_1_idxH s (hk 0 zs)
def Sd1_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (8, 0), (266498, 0), (3, 0), (4, 0), (1671849841408, 0), (827081219, 0), (558109184, 0), (1104964489984, 0), (541590022, 0), (540934, 0), (915717493506, 0), (1203148952320, 0), (571851674368, 0), (7, 0), (1190863835904, 0), (279529464576, 0), (0, 0), (640571151104, 0), (272892422, 0), (640571151106, 0), (572338213632, 0), (803075, 0), (864127554306, 0), (382872920832, 0), (1139273896704, 0), (262406, 0), (1112572416, 0), (108531852032, 0), (524549, 0), (810287619, 0), (790785, 0), (107995013888, 0), (272892419, 0), (58794496, 0), (266496, 0), (889233920, 0), (786691, 0), (541331970, 0), (807171, 0), (6, 0), (41222, 0), (57601, 0), (1157894656, 0), (2, 0), (827081217, 0), (625025536, 0), (42000896, 0), (272671232, 0), (843874818, 0), (57603, 0), (541331968, 0), (545030, 0), (9, 0), (786689, 0), (823554, 0), (1107563008, 0), (1364230656, 0), (73984, 0), (621023744, 0), (1078202880, 0), (41221, 0), (1162367488, 0), (41216, 0)]
  | 1 => [(558109186, 0), (8453, 0), (266497, 0), (528646, 0), (893653506, 0), (1162641920, 0), (41218, 0), (42017280, 0), (558924288, 0), (1393594880, 0), (790787, 0), (620831232, 0), (24835, 0), (1162088960, 0), (625218048, 0), (92541440, 0), (10, 0), (1069312, 0), (93360640, 0), (266501, 0), (272704000, 0), (8449, 0), (24838, 0), (356590080, 0), (807169, 0), (8451, 0), (545029, 0), (92819968, 0), (528640, 0), (266499, 0), (24837, 0), (57602, 0), (93327872, 0), (819458, 0), (843321858, 0), (1111757312, 0), (8454, 0), (1158173184, 0), (1097984, 0), (524550, 0), (272671234, 0), (1157669376, 0), (8413696, 0), (93372928, 0), (262403, 0), (839127554, 0), (24833, 0), (528645, 0), (809767426, 0), (88154624, 0), (819456, 0), (1162351104, 0), (93344256, 0), (1381024256, 0), (266502, 0), (625218050, 0), (92541442, 0), (889266688, 0), (1085696, 0), (545024, 0), (8448, 0), (272687618, 0), (889459202, 0), (8462848, 0)]
  | 2 => [(24832, 0), (5, 0), (8430080, 0), (25240064, 0), (621023746, 0), (25207296, 0), (1081600, 0), (57600, 0), (1052928, 0), (807170, 0), (540929, 0), (803073, 0), (819459, 0), (8450, 0), (540931, 0), (41217, 0), (545026, 0), (528642, 0), (790786, 0), (819457, 0), (24834, 0), (11, 0), (41219, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 4 => 2
  | 5 => 50
  | 6 => 345
  | 7 => 381
  | 8 => 15
  | _ => 1
def Sd1_1_cpT_L4 : Nat → List Nat
  | 0 => [15135716212737, 9243871674368, 73631164858370]
  | _ => []
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [5069523845124, 5446961987612, 753975361545, 1229893468161, 1322348118030, 2007456284675, 4851151011852, 5498187350019, 90448986112, 3430334005263, 4157072867332, 2237106356226, 2979424698394, 5293755334657, 1216979927058, 1439502958613, 624822321153, 949642067982, 2316433424409, 5068300419104, 523629690887, 4465478270976, 5258781851681, 2133276819480, 3146336108545, 280567152644, 285450698755, 339918127109, 1956428840963, 4614568673292, 2276816322560, 3996202827794, 796148498443, 2103046373390, 2882570878997, 3469577158660, 3450659667971, 4244081279004, 4788204208128, 2277779505157, 3294347722755, 3345367695376, 3484013690883, 3712204931076, 844509151244, 1297011507208, 3062360637461, 3365422170113, 541434314760, 2718457462784, 864378224653, 1040324952080, 4450486124545, 1026494365700, 1362017320980, 143712190467, 516356833286, 510146314242, 1019801960463, 2235961704448, 3045172838404, 4619086987293, 4963363389443, 257436418049]
  | 1 => [5144191107087, 360044888070, 871564181518, 1747770802183, 4787127255071, 31139823618, 379164033024, 4726965403673, 1355766431763, 4275479052302, 285116268544, 1182961696785, 5271127982102, 1832234123268, 2142486986768, 4410740178944, 2759473364993, 4442967506948, 1585670782994, 1859479928854, 4592297771021, 4221301161988, 767338217482, 3019967954951, 3791100051460, 3878158401563, 5446420791326, 2525414817792, 2092779896855, 3760401809416, 4772087529485, 469967503361, 3795145130009, 4692912963614]
  | _ => []
def Sd1_1_cpT_L6_g0 : Nat → List Nat
  | 0 => [402497863766, 437310062635, 508575678467, 736382484507, 813843742734, 206990213134, 809879797865, 562504663041, 761556172842, 308848689238, 552604336172, 769275658244, 56440127532, 281870532611, 357232607236, 373909356624, 731809316994, 719755608108, 498176294955, 113139384375, 745780740096, 125356277761, 253212426240, 258731868240, 155147698176, 748581421135, 786044158002, 120365973521, 449732345911, 269008306190, 361151856643, 112614768644, 761925730308, 317558947901, 437787164716, 572972269681, 22775529507, 160619561035, 465625350175, 714350592046, 141659209742, 423636369482, 735000789027, 42727178290, 597354807353, 740886052948, 19156238376, 165833801729, 337116397570, 706767945732, 257304821803, 274369019988, 360152760327, 474506002432, 684778455169, 210363351067, 358314213379, 500645298230, 679629946887, 114222235648, 504612782122, 252688138326, 475613102083, 15631319077]
  | 1 => [215652368391, 715696439313, 498664013869, 581374181469, 746292379709, 159054757892, 618472144984, 102074351620, 19092799492, 381807165490, 528992174124, 744010350668, 327082180608, 670483939429, 143029305414, 629131509767, 680406089772, 271179907075, 349497851997, 501627158528, 661806841960, 336030334979, 101114183724, 387568762884, 143598616611, 114802950179, 428810436630, 620928630788, 11816665124, 269085376516, 537719144501, 760880496717, 105362686016, 161960165452, 197435719697, 209910824961, 756063600675, 799170625591, 322825420853, 711944765485, 764323037187, 60999729207, 581095850094, 712657207337, 17672437762, 162189672465, 589549469699, 540096528497, 111046492174, 333699022883, 527917777008, 518662651957, 612152049671, 696682807297, 752392339508, 296615608351, 471336288257, 624865509379, 16625696806, 243384385578, 668160360452, 722678120462, 419541942294, 587038523436]
  | 2 => [193931313153, 410134380646, 482378907743, 609375617123, 22108045355, 203318231100, 398641725482, 717151469572, 535617470467, 660272840759, 685682917452, 406841262084, 543532515442, 93585211442, 352010698756, 135914520603, 255486394370, 24039981101, 136354201644, 217273270272, 423024263190, 471785734251, 566555508820, 752207593605, 111534997543, 579081469952, 671831687231, 710499827762, 578230288406, 284287959054, 477441687555, 702217977860, 243769147447, 658558418992, 330578722816, 496026779757, 659370213419, 449462403160, 758990897283, 805072928785, 499183517696, 623979659387, 80469622787, 525251051521, 708377116694, 21230977066, 435287162981, 475979055154, 665341722708, 398391705651, 603161624696, 640668139534, 198824689748, 548227973235, 633032409166, 680866873388, 134819020827, 535811850277, 667268677759, 166515376206, 287353143300, 496153395222, 528302211142, 569024512042]
  | 3 => [627585384565, 695477862474, 500708802649, 622654521398, 132145479681, 520708947971, 548741316662, 621406519418, 699695431731, 351759695872, 378844151861, 347185348703, 445494722608, 59689598980, 60411084854, 51214024708, 778394337321, 775498760193, 209892147259, 409690505233, 520270446606, 579598942286, 767496355847, 3436576802, 561199841280, 94837669890, 402457427974, 147721879623, 368064987139, 617792077945, 207580692565, 551593574516, 729440976950, 647519404035, 743813283972, 525127581723, 160506904650, 128324665346, 375026810965, 809248817205, 809133015040, 346031652908, 374442360885, 777271967748, 719374188545, 106172121131, 130729377860, 345678479437, 395069554787, 455489945603, 149985689672, 358770212960, 669218177028, 340861583377, 528497246215, 706975956996, 208151314481, 42258923560, 134188892199, 560107487349, 106175135809, 443525824552, 500095582211, 122618249220]
  | 4 => [362522148961, 640093257854, 174283358260, 398503116852, 571667841028, 209663492150, 499454705664, 458844667906, 803385835520, 252958343172, 45543129088, 311241343061, 639604621315, 179645055057, 303629271040, 521215803468, 798508384291, 346437582942, 62334763065, 293228970069, 458266509316, 458701865053, 784243359823, 151353491514, 144244146229, 512495386701, 52655161345, 317726326863, 485423906923, 714723295282, 118803267588, 453254840375, 745948446810, 148858208256, 356684398599, 486335971372, 551503790190, 157631643721, 586123509856, 776004108310, 22356754454, 186861027392, 244168196139, 344964989008, 500474773521, 361406988292, 83981500416, 271164178480, 213168619564, 419313746010, 665436225563, 499179389004, 18850381863, 90953875515, 673683734604, 224148848729, 493480181802, 541827858498, 731160444945, 225466122254, 599712923766, 682634575941, 217830391886, 143244525629]
  | 5 => [523257774080, 622317600820, 212978237484, 410685800524, 413383720964, 443461533791, 752094871555, 280275845194, 20764164100, 377219776513, 566410149975, 69513248772, 309233320027, 117592358929, 308166262828, 447687622745, 95485886486, 688285483121, 555628560384, 221987012622, 302587248701, 336393469993, 558516404228, 680294875264, 258307915867, 633412583468, 756714897480, 771290955897, 34807480368, 127899009025, 581444829250, 105068429326, 164396925006, 639276744783, 140979339333, 243759775808, 259044737068, 586645700643, 422838992949, 764881010722, 276796735562, 64403734530, 372618035243, 381376331856, 401574133767, 776449228817, 550505218049, 567137206322, 776272019591, 794943160327, 9022996515, 552511602737, 393615376406, 543256412199, 622620639236, 41321168896, 204157353987, 517595136042, 709127045204, 804681875530, 223208013912, 481941061646, 692187365379, 122013810715]
  | 6 => [382241669184, 544064536673, 342332735492, 708472471677, 376604459012, 589407059972, 160508280867, 469851504684, 244905738262, 516420599834, 268550668292, 611304800256, 786668257416, 126932221956, 690993496113, 128014680081, 417632616462, 509573922823, 302384939070, 391968653319, 661584674865, 109865336835, 368248094724, 455884865642, 766505058370, 29094576130, 138684923908, 275376177244, 518574899203, 787869532293, 491990745128, 352040583257, 75809161274, 205142491143, 383306366993, 504857690188, 694220357680, 700720480283, 625388879876, 183992844338, 563810402381, 777906618372, 800742572112, 227703324720, 525284802671, 728528257028, 316403023874, 612381818965, 653573423111, 205973684228, 753688051716, 135669743623, 373619163177, 412700573799, 696147312770, 8074035204, 377859145738, 412435087426, 813632454660, 279969988649, 736040583209, 531301466207, 754777260166, 15776808963]
  | 7 => [115834617860, 293320458240, 444421570587, 474450821120, 606657249323, 702930616447, 52587331636, 85668462594, 560331292732, 721186914349, 694351429696, 257431699456, 258199781431, 99807264803, 226358591573, 93814259772, 184510906451, 653830979666, 49039212595, 94537908285, 296203845685, 400999841893, 32315211823, 425946316846, 716657197171, 54239166517, 492692242540, 605029007465, 661322596455, 273016225868, 117065383940, 141160349697, 276285685815, 48539238442, 540715646993, 710406963227, 29077602350, 316096380932, 508212674574, 129329070084, 549721342008, 575797460992, 42794025001, 183383818311, 602337116246, 694593192016, 729124962318, 794644971520, 376130109444, 224074727503, 491592876082, 528440295480, 714841260035, 769941438540, 155196915778, 171443683345, 509725966340, 176809246724, 61923262520, 388972216357, 499432685569, 413312548959, 463948742701, 792102305796]
  | _ => []
def Sd1_1_cpT_L6_g1 : Nat → List Nat
  | 0 => [635575140431, 306613977161, 23506255916, 128054394919, 640791347300, 253231759450, 634054705156, 111427059719, 169058107471, 516702666855, 179866173522, 219964112897, 260378656795, 311436509190, 416913621014, 737154826242, 624281255939, 632928141437, 589460930563, 607657656334, 764664807424, 600618827895, 608955727876, 198973325316, 302894481497, 35983785987, 799501647875, 172077481998, 100425531454, 333070270557, 143397027844, 495284650060, 552217149482, 188739551236, 385081016324, 413081141352, 480651313205, 811926749211, 398871625828, 494473511005, 522296426531, 176042147912, 214101262422, 600271683590, 96067584022, 11125456910, 16965107726, 776226799675, 405245853748, 528341336116, 293066506244, 479500435509, 522358816878, 621155385379, 668414377984, 221320708135, 570253246517, 309709766715, 584781791259, 668583198836, 311427989508, 815360311376, 430698463337, 532836515920]
  | 1 => [652077826051, 60763930651, 163142893645, 575821512708, 737783840812, 293243519032, 541961682997, 124617293891, 39580270594, 584546582532, 628004159605, 698862993495, 777921495093, 168251621379, 342793584657, 457929130034, 723328893059, 340819771409, 664700125292, 801391378555, 142220787778, 626980028469, 653355581476, 309501493255, 581077893124, 629679718484, 672506773547, 362655973474, 565520367617, 702287380480, 287469862981, 661516976131, 794847150128, 451549790211, 205989740587, 450972614701, 309504311346, 793759645743, 465888018476, 537964838915, 246120579101, 430833270821, 53784739844, 35523199025, 653139378193, 727749623808, 211985956881, 461244596303, 580157046826, 119645274178, 175206236240, 382500667393, 565602353158, 718577139756, 750165295197, 20827799555, 289804845060, 50442928142, 217057656919, 521489088516, 622025506860, 342513483793, 647851671552, 229137776643]
  | 2 => [267978145799, 715268948032, 624234594428, 107545165838, 313820184598, 457351430194, 761237209105, 659036831800, 751829778552, 390541017091, 632864636972, 576729972763, 659299696650, 744421982307, 549919522820, 110561919035, 161915797521, 70243844145, 109058457614, 220373123151, 20896481321, 38627442692, 225589329985, 279576510534, 292665163793, 296602697764, 101500649501, 417289207835, 570162348054, 622925578246, 686178435074, 761866944526, 1711603734, 321952809004, 391434797060, 526248443918, 117707440194, 104687796287, 154055475207, 229023678474, 233387196420, 250574864398, 427630592007, 439165059082, 212871479372, 287825461275, 491546804330, 462807302171]
  | _ => []
def Sd1_1_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L6_g0 (c % 8)
  | 1 => Sd1_1_cpT_L6_g1 (c % 8)
  | _ => []
def Sd1_1_cpT_L7_g0 : Nat → List Nat
  | 0 => [54436691970, 127250989109, 128872939523, 347660419214, 360619835487, 410291077254, 515163029507, 383565496320, 121050431576, 204375851050, 220795371654, 572381790356, 691578929275, 210366169091, 252682502179, 591710322832, 703698567314, 230668107834, 236760727681, 421909692474, 475384709244, 656306667642, 28049932291, 128413532255, 441569116307, 5301796974, 280605360220, 391876247698, 294910754874, 434191335466, 513114374214, 554052091959, 581154701315, 118272098396, 549580374020, 494824652835, 720549314682, 363707433074, 615792181251, 84981973102, 456524562454, 103648067728, 717558448186, 426665181188, 608933249068, 688267198609, 242229772343, 148772814848, 81937301562, 219006435442, 582105694243, 214166405160, 298917756932, 309060698240, 643548315662, 417265483926, 435144491142, 518484394047, 578543026300, 391656439948, 277018705924, 496947560550, 686379892737, 102860521525]
  | 1 => [156353232896, 426679402570, 597201715323, 555370676319, 547917529164, 103254589490, 288236765265, 711701299302, 568302698625, 237422444588, 721293541420, 452500717691, 509499408512, 32939900928, 502990504017, 577716617216, 599860314201, 447660687363, 111329673340, 247960698938, 277032927271, 659722141698, 734158389251, 28711649417, 89710067847, 292213555295, 515480158355, 465493622913, 718592016426, 226866823308, 621642711103, 667088584707, 669535830051, 686674739222, 99123986568, 506835107844, 162261827642, 306769362975, 33914683427, 220362113087, 256782827521, 18156027907, 133501747204, 243859849330, 353503412282, 585195323396, 590173831218, 650024321158, 223041159171, 313877725320, 60007252063, 161900199940, 519517962350, 658867552380, 129365966888, 404438581283, 435115851839, 22859218944, 226504474682, 365785055274, 394327752767, 642959999052, 556612976781, 563748864040]
  | 2 => [108242665615, 154429358143, 205275332701, 58256130177, 172489441284, 646467616769, 55231971331, 723110199420, 164231250042, 117352955959, 117656584192, 471154819116, 67670048768, 206681800801, 242913837158, 398649589804, 473266847748, 515431465045, 27430420543, 121808879750, 238894710894, 280105582632, 477354131579, 166711001198, 188908175364, 244790657165, 328706424902, 123381219329, 424698970147, 488139653164, 34203041873, 262618415162, 362860249091, 495390097452, 98212839526, 385086128128, 578378334354, 159489261660, 279428857993, 93372809256, 328433336324, 670569398272, 688256974970, 699616460870, 701967237183, 477372153914, 279579590660, 3093299295, 114239209507, 486964396127, 558408794262, 604886466560, 559552659456, 599712661574, 305480794147, 449932886019, 454714785868, 428731858999, 567822712906, 11984633858, 96889733248, 689060839500, 178481856547, 281151012906]
  | 3 => [546916204680, 728884379651, 179554418746, 287890341958, 305948983300, 317762437120, 682003726465, 90316079104, 279593812057, 324356341764, 400130310179, 15397158956, 211554205766, 706789572696, 656803037188, 42508550144, 418176237607, 734350803078, 262647578716, 628281507921, 623441477635, 289581563921, 430631026688, 574455808135, 586637377536, 521767551026, 123066253414, 134774456360, 160522829824, 583869726856, 307368886276, 648737521667, 705107853375, 24494145571, 429754810503, 731317141554, 8572370984, 248891441296, 283964866653, 424914780200, 660517421059, 8584691770, 438941777922, 111637037073, 322693496908, 439168729224, 617812787239, 523401429045, 253810507871, 560406855743, 713757229060, 49250304000, 166792134780, 434223251578, 644299685892, 679449067575, 37780979835, 266636296227, 473730711556, 32463585280, 194212134970, 543066161266, 289522253946, 526147911808]
  | 4 => [342972104796, 374596501548, 271988752401, 408965873722, 466764562449, 653134921809, 690817859708, 534213689436, 194592374865, 281611075588, 165885706243, 240717529233, 538641039363, 496242786344, 84550942723, 473744932867, 407214751836, 431292743821, 546495332352, 602663157818, 209891819583, 212744732714, 454608224391, 608919552114, 43467800620, 486053773312, 682062119035, 143523844, 243563167744, 340114341928, 464022143112, 576944078982, 629306228864, 515105357828, 585260269631, 659363921920, 420737122393, 248042815492, 333879509055, 673466482783, 13670678638, 733917544511, 98011054156, 103482392646, 155244298257, 602888667202, 34433073156, 146189516835, 216963219602, 527181480021, 314375667834, 664977539089, 666944339968, 441347473443, 474392428614, 667674673297, 360943255587, 662910861362, 699241594882, 204849217586, 229490753612, 633383026732, 185404227679, 360105050113]
  | 5 => [543531008000, 552375419014, 715552391242, 35093938304, 91459813380, 336578084908, 174374518869, 436784136316, 627516571706, 681608151164, 702463606788, 463836807244, 424672231561, 164722114560, 385659437170, 114735579136, 140267356210, 493308477444, 323820716036, 351724240988, 582876135563, 492839370769, 709630754944, 142200864808, 365229834376, 422272565350, 565905915943, 186493239313, 544505790499, 625443864578, 678957875258, 40427520135, 607376179348, 702477828189, 16712073330, 170992271374, 213561770065, 645850791950, 100848893952, 461884424236, 235559452818, 533450326016, 418560737394, 442381041664, 534256877626, 594155077676, 619153719419, 356797579334, 54660694140, 212070957073, 295553859732, 479883821119, 614888243203, 439379820548, 565823078403, 361090777202, 541360717866, 725109637190, 15035072647, 77292437539, 628247691264, 97845772288, 85912977463, 137381609472]
  | 6 => [335182823487, 24448991368, 145687117887, 374922412124, 460744097796, 89574080512, 202018783313, 391591493770, 589676150876, 115397296273, 594585059451, 624830316579, 399053881439, 630935257123, 80409985163, 522575740930, 136442937394, 387303276561, 697028182138, 393455009792, 406316318783, 625085775938, 689072963619, 486234259491, 559110291514, 104841674845, 481394229251, 187943419962, 432329064451, 71861076018, 210753421314, 501773369348, 264865841254, 623011495940, 613581979770, 203027120168, 90815529102, 360036237375, 568466800729, 708312301612, 56155045969, 108655476799, 2801598592, 593592582278, 111163211779, 671308120068, 352126894084, 492664193027, 499601506344, 217555337344, 344004493449, 193499365379, 244104626305, 641644036170, 120888688732, 400978608172, 282092830724, 366114504704, 472954437674, 483291168904, 697834078225, 559841411072, 245556576259, 301074808876]
  | 7 => [240297181286, 318306975744, 21334196309, 88473862285, 269817741347, 310488727556, 511087673379, 611566485580, 733095788547, 609814708225, 31586386001, 431726854148, 370654183424, 696750899334, 23838457859, 270797897875, 122619625538, 482055946388, 627904807050, 342782836885, 402307940466, 596407812231, 62087102495, 160842252292, 219497365585, 330647601247, 137052356666, 403907543040, 534569091112, 584589967364, 594626150539, 7011696725, 605821730952, 175826468986, 714967154780, 38295961734, 543983009793, 718068187158, 727059857471, 172005916672, 229537546374, 487742177324, 30536695866, 90808188932, 131573547078, 132754898979, 119537139770, 475056832515, 471053238274, 473983156304, 102538608774, 174687256576, 456175255674, 493264896004, 635802222715, 241819189387, 264016363524, 492656852996, 616142864508, 181076091, 1041104988, 414094786563, 505466257522, 571839152263]
  | _ => []
def Sd1_1_cpT_L7_g1 : Nat → List Nat
  | 0 => [665235357699, 190498996224, 656780623907, 547382886529, 603128332390, 283720613892, 150980067372, 340470005804, 354687778820, 581253070984, 474647429178, 511618056330, 218057801742, 378807910440, 702491197503, 403341508746, 487547338880, 674820849761, 602339868815, 397255507970, 5968035898, 21498363907, 145442865156, 175191818342, 282624983042, 732773154964, 378811711532, 526783545486, 611753787392, 38252904562, 342846341248, 431606595706, 732991914094, 362998530145, 180281212972, 181092286527, 659242549311, 675313221632, 36468752426, 252571353181, 386699886595, 50534547594, 104330297348, 71514521635, 146605408391, 189695131777, 628344619142, 462107312216, 636835790914, 397787463684, 703828918276, 80505602171, 309396832270, 583440007212, 585790783602, 271747186811, 505292390488, 507111211155, 531741343747, 163403137028, 281514344550, 454978043905, 40048656464, 696262131716]
  | 1 => [196283531403, 422545391620, 483536207916, 298400415775, 72803549265, 144748249211, 284028829762, 650033430642, 397801685014, 159750357045, 391657422848, 149130969090, 175754575916, 402746900515, 710349881384, 383367708725, 171713888300, 191197020174, 607238357036, 647972716546, 62418256001, 458736140412, 719763800065, 736435306639, 353189560400, 367699755136, 99873718415, 165266653184, 548838899716, 258045902883, 610028552196, 644810866692, 80486072422, 253205872643, 717030490256, 109287636992, 144478765109, 31788630151, 206502821892, 297587245190, 384672661606, 429663125633, 230525763694, 4928897087, 69089820676, 406241148986, 570117324853, 511357878417, 521237102721, 700909879354, 70246269062, 175961866321, 179432325151, 266152575034, 608351486015, 626783813635, 83646218363, 405208170640, 708794056784, 282547912851, 310205939822, 285000007814, 257612120156, 516288741380]
  | 2 => [206517043342, 405989949580, 73837117471, 327495909416, 406847553536, 434167480444, 501835825215, 1754005548, 34808332385, 225431846912, 300247416924, 439997104132, 524141723652, 622470234248, 197279154179, 381004546101, 165850513532, 357554257924, 392325562448, 88778866827, 272782065706, 606128242823, 38792331268, 47185199162, 108087214143, 159141527592, 41629384739, 676341219386, 282899316771, 698420625496, 472823758970, 95082905644, 440011325443, 464997187686, 549500616801, 5962465390, 42609541249, 508151267345, 656238772326, 694145450037, 8166375498, 706841935914, 716214632583, 256286392401, 362742612012, 477267165247, 652887261219, 129404502092, 175519170563, 93715366002, 169053847556, 447527977041, 591048540163, 416287621120, 529239834726, 725628551304, 668520415379, 154031816841, 538832076844, 538944995350, 544498974773, 50920292396, 320529039441, 448685735980]
  | 3 => [507767881838, 121153781883, 150343516218, 459809619999, 485486362704, 583273087098, 57759694983, 245372354604, 623503802368, 737531920534, 61438361697, 63785140227, 112455909499, 534429564931, 249001279623, 554621468716, 575982076026, 617741090930, 67173613704, 48218767402, 188411740223, 258415198344, 327209648251, 533715025924, 379653324863, 389154603052, 10729554048, 261282922639, 628318601251, 171660804146, 358215974956, 473857327192, 517602803715, 86157164614, 306517311491, 131416260744, 319194529832, 386267086992, 270696841216, 706780659715, 252654387263, 554992009350, 597299363879, 391934967918, 108768723066, 142840692828, 666906067072, 130988507202, 645800329345, 658819317760, 81001971716, 85723447436, 374151512193, 580988960905, 636273688714, 514575761412, 586287153156]
  | _ => []
def Sd1_1_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L7_g0 (c % 8)
  | 1 => Sd1_1_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_1_cpT_L8 : Nat → List Nat
  | 0 => [10598044336172, 16400996499473, 4024866439171, 4822260908035, 7390740807680, 680126513169, 1660580397073, 7952808083473, 1237708046353, 540644999212, 1686833135616, 613664161809, 7132582903825, 7603310952448, 11490534817792, 1388382388224, 12587327881233, 272532242435, 3723778588716, 5235838615569, 6321044783121, 3943205765137, 4280801689617, 11178581032977, 14568490139692, 15452490366979, 15769719603217, 6908862201900]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 4 => Sd1_1_cpT_L4
  | 5 => Sd1_1_cpT_L5
  | 6 => Sd1_1_cpT_L6
  | 7 => Sd1_1_cpT_L7
  | 8 => Sd1_1_cpT_L8
  | _ => fun _ => []
def Sd1_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3]
  | _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 7, 8, 11, 14, 16, 17, 20, 23, 25, 25, 29, 29, 30, 32, 36, 39, 39, 40, 42, 44, 47, 48, 50, 53, 54, 55, 57, 63, 65, 66, 69, 72, 72, 74, 77, 78, 80, 82, 85, 85, 86, 91, 92, 94, 95, 96, 98]
  | _ => []
def Sd1_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 5, 7, 7, 9, 12, 15, 15, 17, 18, 19, 19, 21, 24, 27, 27, 29, 31, 33, 36, 39, 40, 41, 43, 46, 46, 46, 50, 54, 55, 59, 60, 61, 61, 63, 66, 66, 66, 66, 69, 71, 72, 75, 76, 78, 81, 85, 86, 88, 88, 89, 92, 94, 95, 95, 96, 96, 102, 105, 108, 111, 112, 115]
  | 1 => [119, 119, 122, 122, 123, 126, 128, 130, 132, 136, 139, 141, 143, 145, 151, 152, 156, 157, 160, 162, 164, 165, 168, 170, 173, 175, 177, 178, 179, 180, 183, 184, 186, 187, 192, 194, 196, 197, 201, 202, 203, 205, 207, 207, 209, 210, 215, 215, 217, 219, 219, 220, 222, 225, 227, 228, 229, 231, 231, 232, 233, 236, 237, 242]
  | 2 => [245, 248, 249, 249, 252, 254, 255, 258, 261, 262, 263, 265, 266, 269, 272, 272, 273, 274, 277, 279, 279, 280, 282, 286, 289, 293, 294, 296, 301, 302, 304, 307, 307, 308, 311, 315, 318, 319, 319, 322, 325, 327, 328, 328, 331, 333, 334, 336, 338, 339, 344, 348, 351, 354, 358, 360, 361, 366, 366, 370, 372, 373, 373, 375]
  | 3 => [375, 376, 376, 378, 378, 378, 379, 380, 383, 386, 388, 390, 392, 394, 397, 399, 402, 405, 409, 414, 415, 416, 417, 422, 423, 425, 427, 430, 433, 435, 439, 440, 440, 443, 445, 447, 452, 454, 455, 458, 459, 461, 463, 466, 470, 473, 473, 477, 478, 481, 484, 485, 487, 487, 490, 495, 495, 496, 496, 497, 502, 505, 506, 506]
  | 4 => [508, 509, 509, 512, 513, 514, 517, 519, 522, 525, 528, 530, 530, 530, 533, 535, 536, 536, 537, 537, 539, 540, 542, 544, 545, 546, 550, 553, 556, 557, 560, 562, 567, 569, 572, 574, 577, 577, 577, 581, 583, 584, 589, 593, 596, 597, 599, 603, 606, 609, 610, 612, 614, 616, 618, 619, 622, 625, 631, 632, 633, 637, 637, 639]
  | 5 => [642, 643, 644, 647, 649, 651, 653, 654, 655, 655, 657, 660, 661, 665, 666, 669, 672, 676, 677, 680, 680, 684, 687, 687, 687, 688]
  | _ => []
def Sd1_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 4, 7, 8, 9, 13, 17, 19, 19, 20, 20, 22, 24, 25, 28, 29, 33, 35, 36, 37, 39, 41, 43, 46, 47, 48, 49, 50, 51, 55, 55, 59, 60, 63, 65, 67, 68, 69, 72, 73, 73, 75, 77, 81, 82, 87, 88, 88, 88, 91, 93, 98, 98, 100, 102, 105, 110, 112, 114, 118, 121, 121, 123, 126]
  | 1 => [128, 131, 134, 136, 137, 140, 146, 151, 155, 158, 158, 161, 162, 165, 167, 173, 174, 175, 175, 180, 182, 185, 185, 187, 189, 190, 190, 194, 199, 203, 203, 206, 207, 210, 212, 212, 213, 215, 216, 217, 218, 218, 222, 223, 225, 228, 231, 233, 235, 239, 240, 243, 246, 246, 247, 248, 248, 251, 254, 256, 256, 256, 258, 263]
  | 2 => [264, 266, 266, 269, 270, 272, 273, 276, 277, 277, 280, 283, 284, 284, 288, 289, 292, 293, 296, 298, 302, 302, 302, 306, 307, 309, 310, 312, 314, 314, 314, 315, 315, 318, 323, 326, 331, 332, 333, 335, 338, 339, 341, 343, 347, 348, 349, 351, 354, 358, 359, 359, 360, 362, 367, 368, 372, 373, 375, 378, 381, 381, 382, 385]
  | 3 => [386, 386, 389, 392, 392, 392, 392, 393, 393, 393, 396, 397, 398, 398, 399, 400, 403, 403, 407, 409, 410, 411, 413, 416, 416, 418, 419, 420, 424, 424, 426, 428, 430, 433, 433, 433, 434, 435, 438, 440, 440, 440, 445, 446, 448, 449, 450, 453, 457, 458, 460, 462, 463, 464, 465, 467, 469, 470, 474, 479, 479, 481, 483, 487]
  | 4 => [487, 490, 490, 494, 494, 496, 498, 503, 506, 506, 507, 509, 511, 513, 515, 517, 518, 522, 524, 527, 530, 531, 532, 538, 540, 541, 542, 545, 546, 546, 550, 552, 553, 555, 559, 561, 561, 563, 563, 564, 567, 571, 574, 574, 576, 579, 580, 582, 584, 585, 587, 591, 592, 593, 596, 600, 602, 605, 606, 608, 611, 613, 618, 619]
  | 5 => [620, 623, 626, 632, 634, 635, 637, 637, 638, 640, 642, 647, 649, 652, 654, 655, 656, 656, 659, 662, 665, 666, 668, 670, 671, 673, 674, 675, 680, 680, 683, 687, 689, 693, 696, 697, 698, 700, 701, 705, 709, 710, 714, 718, 722, 722, 723, 723, 728, 728, 730, 733, 737, 739, 742, 744, 747, 748, 751, 754, 759, 761]
  | _ => []
def Sd1_1_cbT_L8 : Nat → List Nat
  | 0 => [0, 2, 5, 7, 7, 8, 9, 11, 13, 15, 17, 19, 21, 22, 27, 28]
  | _ => []
def Sd1_1_cbT : Nat → Nat → List Nat
  | 4 => Sd1_1_cbT_L4
  | 5 => Sd1_1_cbT_L5
  | 6 => Sd1_1_cbT_L6
  | 7 => Sd1_1_cbT_L7
  | 8 => Sd1_1_cbT_L8
  | _ => fun _ => []
def Sd1_1_cbAt (s b : Nat) : Nat := (Sd1_1_cbT s (b / 64)).getD (b % 64) 0
def Sd1_1_cpAt (s i : Nat) : Nat := (Sd1_1_cpT s (i / 64)).getD (i % 64) 0
def Sd1_1_cvAt (k : Nat) : Nat :=
  let e := (Sd1_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d65_65 roots_d65_65 8 s ws hint
  | 1 => checkCutEntry dom_d3_1 roots_d3_1 7 s ws hint
  | 2 => checkCutEntry dom_d17_17 roots_d17_17 7 s ws hint
  | 3 => checkCutEntry dom_d5_1 roots_d5_1 7 s ws hint
  | 4 => checkCutEntry dom_d11_1 roots_d11_1 5 s ws hint
  | 5 => checkCutEntry dom_d19_17 roots_d19_17 6 s ws hint
  | 6 => checkCutEntry dom_d21_17 roots_d21_17 6 s ws hint
  | 7 => checkCutEntry dom_d3_3 roots_d3_3 5 s ws hint
  | 8 => checkCutEntry dom_d7_7 roots_d7_7 4 s ws hint
  | 9 => checkCutEntry dom_d33_33 roots_d33_33 5 s ws hint
  | 10 => checkCutEntry dom_d49_33 roots_d49_33 4 s ws hint
  | 11 => checkCutEntry dom_d35_33 roots_d35_33 4 s ws hint
  | _ => false
def Sd1_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd1_1_cpAt s) (fun k => Sd1_1_checkCutByIdx s ws (Sd1_1_cvAt k)) (h1 / Sd1_1_CM s) 12
    (Sd1_1_cbAt s (h1 % Sd1_1_CM s)) (Sd1_1_cbAt s (h1 % Sd1_1_CM s + 1))
def Sd1_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd1_1_cutHitH s (hk 0 ws) ws
theorem Sd1_1_cutHitH_sound {u ys} (h : Sd1_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := by
  unfold Sd1_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd1_1_checkCutByIdx u ys (Sd1_1_cvAt k) = true := hk1
  unfold Sd1_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_33 _ hc
  · contradiction
theorem Sd1_1_cutHit_sound {u ys} (h : Sd1_1_cutHit u ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := Sd1_1_cutHitH_sound h
def Sd1_1_symsG : List (List (Nat × Nat)) := []
theorem Sd1_1_symsG_ok : Sd1_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_1 == dom_d1_1) && (applyMoves ms Sd1_1_goalM == Sd1_1_goalM)) = true := by decide +kernel
def Sd1_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd1_1_xsG : List Nat := []
def Sd1_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd1_1_symsG cz (hk 0 cz)
def Sd1_1_oriC (zs : List Nat) : List Nat := capply dom_d1_1 Sd1_1_goalM (csel (ckeys Sd1_1_xsG Sd1_1_goalM zs) Sd1_1_netG) zs
def Sd1_1_ori (zs : List Nat) : List Nat := Sd1_1_oriP (Sd1_1_oriC zs)
theorem Sd1_1_ori_ok {u ys} (h : RunD dom_d1_1 Sd1_1_goalM u ys) : RunD dom_d1_1 Sd1_1_goalM u (Sd1_1_ori ys) :=
  pickMin_runD 0 (Sd1_1_oriC ys) (capply_runD (csel (ckeys Sd1_1_xsG Sd1_1_goalM ys) Sd1_1_netG) ys h) Sd1_1_symsG (Sd1_1_oriC ys) (hk 0 (Sd1_1_oriC ys)) Sd1_1_symsG_ok (capply_runD (csel (ckeys Sd1_1_xsG Sd1_1_goalM ys) Sd1_1_netG) ys h)
def Sd1_1_Z (s : Nat) := bar dom_d1_1 Sd1_1_goalM Sd1_1_pairsG Sd1_1_r1sG Sd1_1_r2sG Sd1_1_mpG Sd1_1_SD Sd1_1_SS Sd1_1_NN Sd1_1_htAt Sd1_1_idxH Sd1_1_ori 0 Sd1_1_pool6G Sd1_1_cutHitH s
theorem Sd1_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 0 i = true := by omega
theorem Sd1_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 1 i = true := by omega
theorem Sd1_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 2 i = true := by omega
theorem Sd1_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 1 → Sd1_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 4) 1 0 = true)
theorem Sd1_1_z5_0 : span (Sd1_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_1_z5_1 : span (Sd1_1_Z 5) 3 4 = true := by decide +kernel
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 7 → Sd1_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_1_z5_0 i (by omega) (by omega) else span_ok Sd1_1_z5_1 i (by omega) (by omega))
theorem Sd1_1_z6_0 : span (Sd1_1_Z 6) 4 0 = true := by decide +kernel
theorem Sd1_1_z6_1 : span (Sd1_1_Z 6) 4 4 = true := by decide +kernel
theorem Sd1_1_z6_2 : span (Sd1_1_Z 6) 4 8 = true := by decide +kernel
theorem Sd1_1_z6_3 : span (Sd1_1_Z 6) 4 12 = true := by decide +kernel
theorem Sd1_1_z6_4 : span (Sd1_1_Z 6) 4 16 = true := by decide +kernel
theorem Sd1_1_z6_5 : span (Sd1_1_Z 6) 4 20 = true := by decide +kernel
theorem Sd1_1_z6_6 : span (Sd1_1_Z 6) 4 24 = true := by decide +kernel
theorem Sd1_1_z6_7 : span (Sd1_1_Z 6) 4 28 = true := by decide +kernel
theorem Sd1_1_z6_8 : span (Sd1_1_Z 6) 4 32 = true := by decide +kernel
theorem Sd1_1_z6_9 : span (Sd1_1_Z 6) 4 36 = true := by decide +kernel
theorem Sd1_1_z6_10 : span (Sd1_1_Z 6) 4 40 = true := by decide +kernel
theorem Sd1_1_z6_11 : span (Sd1_1_Z 6) 4 44 = true := by decide +kernel
theorem Sd1_1_z6_12 : span (Sd1_1_Z 6) 4 48 = true := by decide +kernel
theorem Sd1_1_z6_13 : span (Sd1_1_Z 6) 4 52 = true := by decide +kernel
theorem Sd1_1_z6_14 : span (Sd1_1_Z 6) 4 56 = true := by decide +kernel
theorem Sd1_1_z6_15 : span (Sd1_1_Z 6) 4 60 = true := by decide +kernel
theorem Sd1_1_z6_16 : span (Sd1_1_Z 6) 4 64 = true := by decide +kernel
theorem Sd1_1_z6_17 : span (Sd1_1_Z 6) 4 68 = true := by decide +kernel
theorem Sd1_1_z6_18 : span (Sd1_1_Z 6) 4 72 = true := by decide +kernel
theorem Sd1_1_z6_19 : span (Sd1_1_Z 6) 1 76 = true := by decide +kernel
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 77 → Sd1_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 40 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_1_z6_0 i (by omega) (by omega) else span_ok Sd1_1_z6_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_1_z6_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_1_z6_3 i (by omega) (by omega) else span_ok Sd1_1_z6_4 i (by omega) (by omega)))) else (if h2 : i < 28 then (if h3 : i < 24 then span_ok Sd1_1_z6_5 i (by omega) (by omega) else span_ok Sd1_1_z6_6 i (by omega) (by omega)) else (if h3 : i < 32 then span_ok Sd1_1_z6_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_1_z6_8 i (by omega) (by omega) else span_ok Sd1_1_z6_9 i (by omega) (by omega))))) else (if h1 : i < 60 then (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd1_1_z6_10 i (by omega) (by omega) else span_ok Sd1_1_z6_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd1_1_z6_12 i (by omega) (by omega) else (if h4 : i < 56 then span_ok Sd1_1_z6_13 i (by omega) (by omega) else span_ok Sd1_1_z6_14 i (by omega) (by omega)))) else (if h2 : i < 68 then (if h3 : i < 64 then span_ok Sd1_1_z6_15 i (by omega) (by omega) else span_ok Sd1_1_z6_16 i (by omega) (by omega)) else (if h3 : i < 72 then span_ok Sd1_1_z6_17 i (by omega) (by omega) else (if h4 : i < 76 then span_ok Sd1_1_z6_18 i (by omega) (by omega) else span_ok Sd1_1_z6_19 i (by omega) (by omega))))))
theorem Sd1_1_z7_0 : span (Sd1_1_Z 7) 4 0 = true := by decide +kernel
theorem Sd1_1_z7_1 : span (Sd1_1_Z 7) 4 4 = true := by decide +kernel
theorem Sd1_1_z7_2 : span (Sd1_1_Z 7) 4 8 = true := by decide +kernel
theorem Sd1_1_z7_3 : span (Sd1_1_Z 7) 4 12 = true := by decide +kernel
theorem Sd1_1_z7_4 : span (Sd1_1_Z 7) 4 16 = true := by decide +kernel
theorem Sd1_1_z7_5 : span (Sd1_1_Z 7) 4 20 = true := by decide +kernel
theorem Sd1_1_z7_6 : span (Sd1_1_Z 7) 4 24 = true := by decide +kernel
theorem Sd1_1_z7_7 : span (Sd1_1_Z 7) 4 28 = true := by decide +kernel
theorem Sd1_1_z7_8 : span (Sd1_1_Z 7) 4 32 = true := by decide +kernel
theorem Sd1_1_z7_9 : span (Sd1_1_Z 7) 4 36 = true := by decide +kernel
theorem Sd1_1_z7_10 : span (Sd1_1_Z 7) 4 40 = true := by decide +kernel
theorem Sd1_1_z7_11 : span (Sd1_1_Z 7) 4 44 = true := by decide +kernel
theorem Sd1_1_z7_12 : span (Sd1_1_Z 7) 4 48 = true := by decide +kernel
theorem Sd1_1_z7_13 : span (Sd1_1_Z 7) 4 52 = true := by decide +kernel
theorem Sd1_1_z7_14 : span (Sd1_1_Z 7) 4 56 = true := by decide +kernel
theorem Sd1_1_z7_15 : span (Sd1_1_Z 7) 4 60 = true := by decide +kernel
theorem Sd1_1_z7_16 : span (Sd1_1_Z 7) 4 64 = true := by decide +kernel
theorem Sd1_1_z7_17 : span (Sd1_1_Z 7) 4 68 = true := by decide +kernel
theorem Sd1_1_z7_18 : span (Sd1_1_Z 7) 4 72 = true := by decide +kernel
theorem Sd1_1_z7_19 : span (Sd1_1_Z 7) 4 76 = true := by decide +kernel
theorem Sd1_1_z7_20 : span (Sd1_1_Z 7) 4 80 = true := by decide +kernel
theorem Sd1_1_z7_21 : span (Sd1_1_Z 7) 4 84 = true := by decide +kernel
theorem Sd1_1_z7_22 : span (Sd1_1_Z 7) 4 88 = true := by decide +kernel
theorem Sd1_1_z7_23 : span (Sd1_1_Z 7) 4 92 = true := by decide +kernel
theorem Sd1_1_z7_24 : span (Sd1_1_Z 7) 4 96 = true := by decide +kernel
theorem Sd1_1_z7_25 : span (Sd1_1_Z 7) 4 100 = true := by decide +kernel
theorem Sd1_1_z7 : ∀ i, 0 ≤ i → i < 104 → Sd1_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 52 then (if h1 : i < 24 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok Sd1_1_z7_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok Sd1_1_z7_1 i (by omega) (by omega) else span_ok Sd1_1_z7_2 i (by omega) (by omega))) else (if h3 : i < 16 then span_ok Sd1_1_z7_3 i (by omega) (by omega) else (if h4 : i < 20 then span_ok Sd1_1_z7_4 i (by omega) (by omega) else span_ok Sd1_1_z7_5 i (by omega) (by omega)))) else (if h2 : i < 36 then (if h3 : i < 28 then span_ok Sd1_1_z7_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok Sd1_1_z7_7 i (by omega) (by omega) else span_ok Sd1_1_z7_8 i (by omega) (by omega))) else (if h3 : i < 44 then (if h4 : i < 40 then span_ok Sd1_1_z7_9 i (by omega) (by omega) else span_ok Sd1_1_z7_10 i (by omega) (by omega)) else (if h4 : i < 48 then span_ok Sd1_1_z7_11 i (by omega) (by omega) else span_ok Sd1_1_z7_12 i (by omega) (by omega))))) else (if h1 : i < 76 then (if h2 : i < 64 then (if h3 : i < 56 then span_ok Sd1_1_z7_13 i (by omega) (by omega) else (if h4 : i < 60 then span_ok Sd1_1_z7_14 i (by omega) (by omega) else span_ok Sd1_1_z7_15 i (by omega) (by omega))) else (if h3 : i < 68 then span_ok Sd1_1_z7_16 i (by omega) (by omega) else (if h4 : i < 72 then span_ok Sd1_1_z7_17 i (by omega) (by omega) else span_ok Sd1_1_z7_18 i (by omega) (by omega)))) else (if h2 : i < 88 then (if h3 : i < 80 then span_ok Sd1_1_z7_19 i (by omega) (by omega) else (if h4 : i < 84 then span_ok Sd1_1_z7_20 i (by omega) (by omega) else span_ok Sd1_1_z7_21 i (by omega) (by omega))) else (if h3 : i < 96 then (if h4 : i < 92 then span_ok Sd1_1_z7_22 i (by omega) (by omega) else span_ok Sd1_1_z7_23 i (by omega) (by omega)) else (if h4 : i < 100 then span_ok Sd1_1_z7_24 i (by omega) (by omega) else span_ok Sd1_1_z7_25 i (by omega) (by omega))))))
theorem Sd1_1_z8_0 : span (Sd1_1_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_1_z8_1 : span (Sd1_1_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_1_z8_2 : span (Sd1_1_Z 8) 4 8 = true := by decide +kernel
theorem Sd1_1_z8_3 : span (Sd1_1_Z 8) 4 12 = true := by decide +kernel
theorem Sd1_1_z8_4 : span (Sd1_1_Z 8) 1 16 = true := by decide +kernel
theorem Sd1_1_z8 : ∀ i, 0 ≤ i → i < 17 → Sd1_1_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_1_z8_0 i (by omega) (by omega) else span_ok Sd1_1_z8_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_1_z8_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd1_1_z8_3 i (by omega) (by omega) else span_ok Sd1_1_z8_4 i (by omega) (by omega))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z9 : ∀ i, 0 ≤ i → i < 1 → Sd1_1_Z 9 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 9) 1 0 = true)
theorem Sd1_1_checked (s : Nat) (hs : s ≤ 9) : ∀ i < Sd1_1_NN s, Sd1_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd1_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z8 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z9 i (Nat.zero_le i) hi
def Sd1_1_RootG (s : Nat) : Bool :=
  scr dom_d1_1 Sd1_1_goalM s Sd1_1_pool6G Sd1_1_xsM || Sd1_1_cutHit s (Sd1_1_ori Sd1_1_xsM) || found Sd1_1_SS Sd1_1_NN Sd1_1_idx s (Sd1_1_ori Sd1_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_rootChecked : span Sd1_1_RootG 5 5 = true := by decide +kernel
theorem Sd1_1_proper_failG : ∀ zs ∈ Sd1_1_xsM.sublists, zs ≠ Sd1_1_xsM → unorientedCov Sd1_1_pairsG zs = false := by decide +kernel
theorem Sd1_1_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_d1_1 Sd1_1_goalM s Sd1_1_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_1_rootChecked s hmin (by omega)
  unfold Sd1_1_RootG at hr
  rw [scr_no Sd1_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_1_cutHit_sound hcut (Sd1_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_1_SD_eq (by decide +kernel) Sd1_1_ori_ok Sd1_1_cutHitH_sound Sd1_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_1_ori_ok h))
theorem Sd1_1_noCircuit : Lower dom_d1_1 roots_d1_1 goalT 10 :=
  noCircuit_gen (cap := 9) (pairs := Sd1_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_1_proper_failG Sd1_1_noRunFull
theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 10 := Sd1_1_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 84, 85)] (by decide +kernel) (by decide +kernel) low_d1_1

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_127_bits : ∀ r : Fin 128, roots_127.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_127_lt : ∀ r : Fin 128, dom_127.testBit r.val = true := by decide +kernel
theorem lower_to_circuitN (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_127 T)
    (hlow : Lower dom_127 roots_127 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = T &&& dom_127 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_127_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_127_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_127.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have hrw : dom_127 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le hrw (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = T &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

theorem hTN : ∀ r : Fin 128, goalT.testBit r.val = fn (pt7 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 11 ≤ t :=
  lower_to_circuitN fn goalT 11 hTN (by unfold IsConst; decide +kernel) low_127

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 14]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112724__k11_aux

theorem PEqualNP.Outside.V_meta_112724__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304885263036296164769877849014272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304885263036296164769877849014272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112724__k11_aux.upper, PEqualNP.Outside.V_meta_112724__k11_aux.lower⟩
