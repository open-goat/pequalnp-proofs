import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112178__k11_aux

def tabT : ℕ := 0xffffffffffffffa0 * 2 ^ 64 + 0xfffffce000000000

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

def dom_d23_2 : Nat := (4415226381316 * 18446744073709551616 + 4415226381316)
set_option maxRecDepth 100000 in
def roots_d23_2 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd23_2_pairsG : List (Nat × Nat) := [(10, 42), (10, 74), (34, 42), (34, 98), (66, 74), (66, 98)]
set_option maxRecDepth 100000 in
def Sd23_2_r1sG : List Nat := [10, 10, 34, 34, 66, 66]
set_option maxRecDepth 100000 in
def Sd23_2_r2sG : List Nat := [42, 74, 42, 98, 74, 98]
def Sd23_2_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd23_2_pool6G : List Nat := []
def Sd23_2_xsM : List Nat := roots_d23_2.map (· &&& dom_d23_2)
def Sd23_2_goalM : Nat := goalT &&& dom_d23_2
def Sd23_2_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd23_2_dictT : Nat → List Nat
  | 0 => [(4398046512128 * 18446744073709551616 + 4398046512128), (4415226380288 * 18446744073709551616 + 4415226380288), (4415226381316 * 18446744073709551616 + 0)]
  | _ => []
def Sd23_2_wireAt (i : Nat) : Nat := (Sd23_2_dictT (i / 64)).getD (i % 64) 0
def Sd23_2_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_2_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_2_stT : Nat → Nat → List (List Nat)
  | 2 => Sd23_2_stT_L2
  | 3 => Sd23_2_stT_L3
  | _ => fun _ => []
def Sd23_2_SS (s j : Nat) : List Nat := ((Sd23_2_stT s (j / 64)).getD (j % 64) []).map Sd23_2_wireAt
def Sd23_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd23_2_SS s j).map (fun w => (w, projBit Sd23_2_r1sG w, projBit Sd23_2_r2sG w))
theorem Sd23_2_SD_eq (s j : Nat) :
    Sd23_2_SD s j = (Sd23_2_SS s j).map (fun w => (w, projBit Sd23_2_r1sG w, projBit Sd23_2_r2sG w)) := rfl
def Sd23_2_htAt (s i : Nat) : Nat := hk 0 (Sd23_2_SS s i)
def Sd23_2_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd23_2_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_2_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_2_btT : Nat → Nat → List Nat
  | 2 => Sd23_2_btT_L2
  | 3 => Sd23_2_btT_L3
  | _ => fun _ => []
def Sd23_2_btAt (s b : Nat) : Nat := (Sd23_2_btT s (b / 64)).getD (b % 64) 0
def Sd23_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd23_2_htAt s) (Sd23_2_NN s) h1 4 (Sd23_2_btAt s (h1 % Sd23_2_BM s))
def Sd23_2_idx (s : Nat) (zs : List Nat) : Nat := Sd23_2_idxH s (hk 0 zs)
def Sd23_2_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd23_2_CM : Nat → Nat
  | _ => 1
def Sd23_2_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_2_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_2_cbAt (s b : Nat) : Nat := (Sd23_2_cbT s (b / 64)).getD (b % 64) 0
def Sd23_2_cpAt (s i : Nat) : Nat := (Sd23_2_cpT s (i / 64)).getD (i % 64) 0
def Sd23_2_cvAt (k : Nat) : Nat :=
  let e := (Sd23_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd23_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd23_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd23_2_cpAt s) (fun k => Sd23_2_checkCutByIdx s ws (Sd23_2_cvAt k)) (h1 / Sd23_2_CM s) 12
    (Sd23_2_cbAt s (h1 % Sd23_2_CM s)) (Sd23_2_cbAt s (h1 % Sd23_2_CM s + 1))
def Sd23_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd23_2_cutHitH s (hk 0 ws) ws
theorem Sd23_2_cutHitH_sound {u ys} (h : Sd23_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d23_2 Sd23_2_goalM u ys := by
  unfold Sd23_2_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd23_2_checkCutByIdx u ys (Sd23_2_cvAt k) = true := hk1
  unfold Sd23_2_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd23_2_cutHit_sound {u ys} (h : Sd23_2_cutHit u ys = true) : ¬ RunD dom_d23_2 Sd23_2_goalM u ys := Sd23_2_cutHitH_sound h
def Sd23_2_symsG : List (List (Nat × Nat)) := []
theorem Sd23_2_symsG_ok : Sd23_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d23_2 == dom_d23_2) && (applyMoves ms Sd23_2_goalM == Sd23_2_goalM)) = true := by decide +kernel
def Sd23_2_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24), (1, 2, 18446744069414584320, 32), (0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd23_2_xsG : List Nat := [(4398046512128 * 18446744073709551616 + 4398046512128), (4415226380288 * 18446744073709551616 + 4415226380288), (4415226381316 * 18446744073709551616 + 0)]
def Sd23_2_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd23_2_symsG cz (hk 0 cz)
def Sd23_2_oriC (zs : List Nat) : List Nat := capply dom_d23_2 Sd23_2_goalM (csel (ckeys Sd23_2_xsG Sd23_2_goalM zs) Sd23_2_netG) zs
def Sd23_2_ori (zs : List Nat) : List Nat := Sd23_2_oriP (Sd23_2_oriC zs)
theorem Sd23_2_ori_ok {u ys} (h : RunD dom_d23_2 Sd23_2_goalM u ys) : RunD dom_d23_2 Sd23_2_goalM u (Sd23_2_ori ys) :=
  pickMin_runD 0 (Sd23_2_oriC ys) (capply_runD (csel (ckeys Sd23_2_xsG Sd23_2_goalM ys) Sd23_2_netG) ys h) Sd23_2_symsG (Sd23_2_oriC ys) (hk 0 (Sd23_2_oriC ys)) Sd23_2_symsG_ok (capply_runD (csel (ckeys Sd23_2_xsG Sd23_2_goalM ys) Sd23_2_netG) ys h)
def Sd23_2_Z (s : Nat) := bar dom_d23_2 Sd23_2_goalM Sd23_2_pairsG Sd23_2_r1sG Sd23_2_r2sG Sd23_2_mpG Sd23_2_SD Sd23_2_SS Sd23_2_NN Sd23_2_htAt Sd23_2_idxH Sd23_2_ori 0 Sd23_2_pool6G Sd23_2_cutHitH s
theorem Sd23_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd23_2_Z 0 i = true := by omega
theorem Sd23_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd23_2_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_2_z2 : ∀ i, 0 ≤ i → i < 1 → Sd23_2_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd23_2_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_2_z3 : ∀ i, 0 ≤ i → i < 1 → Sd23_2_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd23_2_Z 3) 1 0 = true)
theorem Sd23_2_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd23_2_NN s, Sd23_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd23_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_2_z3 i (Nat.zero_le i) hi
def Sd23_2_RootG (s : Nat) : Bool :=
  scr dom_d23_2 Sd23_2_goalM s Sd23_2_pool6G Sd23_2_xsM || Sd23_2_cutHit s (Sd23_2_ori Sd23_2_xsM) || found Sd23_2_SS Sd23_2_NN Sd23_2_idx s (Sd23_2_ori Sd23_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_2_rootChecked : span Sd23_2_RootG 2 2 = true := by decide +kernel
theorem Sd23_2_proper_failG : ∀ zs ∈ Sd23_2_xsM.sublists, zs ≠ Sd23_2_xsM → unorientedCov Sd23_2_pairsG zs = false := by decide +kernel
theorem Sd23_2_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d23_2 Sd23_2_goalM s Sd23_2_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd23_2_rootChecked s hmin (by omega)
  unfold Sd23_2_RootG at hr
  rw [scr_no Sd23_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd23_2_cutHit_sound hcut (Sd23_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd23_2_SD_eq (by decide +kernel) Sd23_2_ori_ok Sd23_2_cutHitH_sound Sd23_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd23_2_ori_ok h))
theorem Sd23_2_noCircuit : Lower dom_d23_2 roots_d23_2 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd23_2_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd23_2_proper_failG Sd23_2_noRunFull
theorem low_d23_2 : Lower dom_d23_2 roots_d23_2 goalT 4 := Sd23_2_noCircuit

def dom_d21_0 : Nat := (5519032976645 * 18446744073709551616 + 5519032976645)
set_option maxRecDepth 100000 in
def roots_d21_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_0 : Lower dom_d21_0 roots_d21_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4415226381316 * 18446744073709551616 + 4415226381316), 40, 42)] (by decide +kernel) (by decide +kernel) low_d23_2

def dom_d19_2 : Nat := (75058848482372 * 18446744073709551616 + 75058848482372)
set_option maxRecDepth 100000 in
def roots_d19_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_2 : Lower dom_d19_2 roots_d19_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((70643622101056 * 18446744073709551616 + 70643622101056), 34, 38)] (by decide +kernel) (by decide +kernel) low_d23_2

def dom_d23_4 : Nat := (17660905525264 * 18446744073709551616 + 17660905525264)
set_option maxRecDepth 100000 in
def roots_d23_4 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_4 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d23_4 : Lower dom_d23_2 roots_d23_2 (applyMoves isoMv_d23_4 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d23_2
theorem low_d23_4 : Lower dom_d23_4 roots_d23_4 goalT 4 :=
  lower_iso isoMv_d23_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_4

def dom_d19_0 : Nat := (18764712120593 * 18446744073709551616 + 18764712120593)
set_option maxRecDepth 100000 in
def roots_d19_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_0 : Lower dom_d19_0 roots_d19_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((17660905525264 * 18446744073709551616 + 17660905525264), 40, 44)] (by decide +kernel) (by decide +kernel) low_d23_4

def dom_d21_4 : Nat := (88304527626320 * 18446744073709551616 + 88304527626320)
set_option maxRecDepth 100000 in
def roots_d21_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_4 : Lower dom_d21_4 roots_d21_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((70643622101056 * 18446744073709551616 + 70643622101056), 36, 38)] (by decide +kernel) (by decide +kernel) low_d23_4

def dom_d113_32 : Nat := 93823560581120
set_option maxRecDepth 100000 in
def roots_d113_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def isoMv_d113_32 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (14757395258967641292, 62), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30)]
theorem lowT_d113_32 : Lower dom_d23_2 roots_d23_2 (applyMoves isoMv_d113_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d23_2
theorem low_d113_32 : Lower dom_d113_32 roots_d113_32 goalT 4 :=
  lower_iso isoMv_d113_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d113_32

def dom_d49_32 : Nat := (93823560581120 * 18446744073709551616 + 93823560581120)
set_option maxRecDepth 100000 in
def roots_d49_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_32 : Lower dom_d49_32 roots_d49_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((93823560581120 * 18446744073709551616 + 0), 32, 96)] (by decide +kernel) (by decide +kernel) low_d113_32

def dom_d81_0 : Nat := 93823560602965
set_option maxRecDepth 100000 in
def roots_d81_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d81_0 : Lower dom_d81_0 roots_d81_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(93823560581120, 6, 38)] (by decide +kernel) (by decide +kernel) low_d113_32

def dom_d17_0 : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
set_option maxRecDepth 100000 in
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_0_pairsG : List (Nat × Nat) := [(6, 38), (8, 72), (10, 42), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (32, 96), (34, 38), (34, 42), (34, 98), (36, 38), (36, 44), (36, 100), (40, 42), (40, 44), (40, 104), (64, 72), (64, 96), (66, 74), (66, 98), (68, 76), (68, 100), (70, 78), (70, 102)]
set_option maxRecDepth 100000 in
def Sd17_0_r1sG : List Nat := [6, 8, 10, 10, 12, 12, 14, 14, 32, 34, 34, 34, 36, 36, 36, 40, 40, 40, 64, 64, 66, 66, 68, 68, 70, 70]
set_option maxRecDepth 100000 in
def Sd17_0_r2sG : List Nat := [38, 72, 42, 74, 44, 76, 46, 78, 96, 38, 42, 98, 38, 44, 100, 42, 44, 104, 72, 96, 74, 98, 76, 100, 78, 102]
def Sd17_0_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd17_0_pool6G : List Nat := []
def Sd17_0_xsM : List Nat := roots_d17_0.map (· &&& dom_d17_0)
def Sd17_0_goalM : Nat := goalT &&& dom_d17_0
def Sd17_0_NN : Nat → Nat
  | 5 => 15
  | 6 => 10
  | 7 => 1
  | _ => 0
def Sd17_0_dictT : Nat → List Nat
  | 0 => [365072220245, (75058848482372 * 18446744073709551616 + 75058848482372), (88304527626320 * 18446744073709551616 + 88304527626320), (93458488382720 * 18446744073709551616 + 93458488382720), (93823560581120 * 18446744073709551616 + 93823560581120), (93823560602965 * 18446744073709551616 + 0), (21845 * 18446744073709551616 + 21845), (365072220245 * 18446744073709551616 + 365072220245), (93823560602965 * 18446744073709551616 + 75058848482372), (365072242005 * 18446744073709551616 + 365072242005), 93823560602965, (18764712120593 * 18446744073709551616 + 18764712120593), (75058848464896 * 18446744073709551616 + 75058848464896), (365072220160 * 18446744073709551616 + 365072220160), (93823560602965 * 18446744073709551616 + 365072220245), (93823560602965 * 18446744073709551616 + 93458488382720), (93458488360960 * 18446744073709551616 + 93458488360960)]
  | _ => []
def Sd17_0_wireAt (i : Nat) : Nat := (Sd17_0_dictT (i / 64)).getD (i % 64) 0
def Sd17_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 7, 1, 2, 5], [7, 1, 2, 4, 5], [7, 2, 3, 4, 5, 8], [9, 1, 2, 3, 4, 5], [10, 11, 2, 3, 4], [7, 12, 2, 4, 5], [6, 11, 2, 3, 5], [7, 1, 2, 3, 4, 5], [7, 2, 4, 5, 8], [7, 12, 2, 3, 4, 5], [13, 1, 2, 3, 4, 5], [7, 11, 2, 4, 5], [1, 2, 3, 4, 5, 14], [10, 7, 1, 2, 4]]
  | _ => []
def Sd17_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5, 15], [1, 2, 16, 3, 4, 5], [12, 2, 3, 4, 5], [11, 2, 3, 4, 5], [7, 1, 2, 4, 5], [7, 1, 2, 3, 4, 5], [6, 1, 2, 3, 5], [1, 2, 3, 4, 5], [2, 3, 4, 5, 8], [10, 1, 2, 3, 4]]
  | _ => []
def Sd17_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd17_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd17_0_stT_L5
  | 6 => Sd17_0_stT_L6
  | 7 => Sd17_0_stT_L7
  | _ => fun _ => []
def Sd17_0_SS (s j : Nat) : List Nat := ((Sd17_0_stT s (j / 64)).getD (j % 64) []).map Sd17_0_wireAt
def Sd17_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_0_SS s j).map (fun w => (w, projBit Sd17_0_r1sG w, projBit Sd17_0_r2sG w))
theorem Sd17_0_SD_eq (s j : Nat) :
    Sd17_0_SD s j = (Sd17_0_SS s j).map (fun w => (w, projBit Sd17_0_r1sG w, projBit Sd17_0_r2sG w)) := rfl
def Sd17_0_htAt (s i : Nat) : Nat := hk 0 (Sd17_0_SS s i)
def Sd17_0_BM : Nat → Nat
  | 5 => 23
  | 6 => 16
  | 7 => 2
  | _ => 1
def Sd17_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 4, 5, 5, 6, 6, 6, 7, 8, 8, 9, 9, 9, 9, 9, 10, 12, 14, 15, 15]
  | _ => []
def Sd17_0_btT_L6 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 6, 6, 7, 8, 9, 9, 9, 9, 10, 10, 10, 10]
  | _ => []
def Sd17_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_0_btT : Nat → Nat → List Nat
  | 5 => Sd17_0_btT_L5
  | 6 => Sd17_0_btT_L6
  | 7 => Sd17_0_btT_L7
  | _ => fun _ => []
def Sd17_0_btAt (s b : Nat) : Nat := (Sd17_0_btT s (b / 64)).getD (b % 64) 0
def Sd17_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_0_htAt s) (Sd17_0_NN s) h1 4 (Sd17_0_btAt s (h1 % Sd17_0_BM s))
def Sd17_0_idx (s : Nat) (zs : List Nat) : Nat := Sd17_0_idxH s (hk 0 zs)
def Sd17_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(790784, 0), (524544, 0), (0, 0), (786693, 0), (3, 0), (1, 0), (4, 0), (7, 0), (823556, 0), (5, 0), (2, 0), (524546, 0), (790787, 0), (790786, 0), (6, 0), (790788, 0), (524547, 0), (819461, 0)]
  | _ => []
def Sd17_0_CM : Nat → Nat
  | 4 => 2
  | 5 => 54
  | 6 => 8
  | _ => 1
def Sd17_0_cpT_L4 : Nat → List Nat
  | 0 => [134621940088834, 24807169261568, 60897242382337]
  | _ => []
def Sd17_0_cpT_L5 : Nat → List Nat
  | 0 => [249127960583, 1481687236610, 4010116644870, 140721324037, 2255453421578, 896140836868, 1426154520588, 280868683778, 1393128964107, 2674798755845, 4517624807433, 1863402651652, 2762823893008, 3372338970633, 3554722447370, 3789638205449, 86487859203, 2023006601228, 2644352368649, 4942766669826, 877720764418, 4686327185417, 5126307577863, 3359675973648, 3496683044869, 734300209158, 4467372851214, 5172437581829, 1035626938370, 1809393123334, 1078890397705, 1423030353921, 2626494332933, 72398602243, 112387751940, 1206074277894, 2285471203338, 3008072581127, 1862786744326, 2415559770118, 4344741953542, 4883088474122, 382669029383, 2428186263562, 4647054737415, 4985997754370, 5041274945547, 1719338401798, 3224986255362, 4402951421956, 2021716721673, 2256978247693, 3962318028809, 2817032192009, 2282910908423, 2512071098374, 2808132075526, 3995676704778, 4610130378767, 4820051623943, 3464844541958, 3539440304134, 4183403528197, 3271940374545]
  | 1 => [1187366633474, 3484420472847, 2339134636038, 4821089845254, 2115714154509, 3948228771849, 4558123237385, 875552899072, 2598585040910, 2802942935049, 641794572295, 5146104102918, 2212222271489, 4214554230797, 3680067715085, 3121925849090, 274835636229, 1461067251722, 200961818630, 1404229451781, 3484008775684, 4449882734598, 1002601644040, 2373675712517, 1839189196805, 2759662501897, 1466409943049, 2373299732492, 4096331874318, 1228013895682, 2969625952270, 3118065844225, 3339179458569, 3709969104912, 4031012798466, 1383354662922, 2673447206927, 2903473127430, 4167158726663, 918783983621, 1016604262409, 1528161370118]
  | _ => []
def Sd17_0_cpT_L6 : Nat → List Nat
  | 0 => [8289094205444, 21072999809026, 33363675054082, 16022311403530, 19014967492617, 1855140855818, 1895863615492, 34736202973193, 10315089641478, 12414527406090, 15789159022598, 21768657371141, 23387700854790, 5924615159812, 18919865057289]
  | _ => []
def Sd17_0_cpT : Nat → Nat → List Nat
  | 4 => Sd17_0_cpT_L4
  | 5 => Sd17_0_cpT_L5
  | 6 => Sd17_0_cpT_L6
  | _ => fun _ => []
def Sd17_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3]
  | _ => []
def Sd17_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 5, 6, 7, 11, 16, 20, 23, 25, 28, 28, 28, 29, 30, 30, 33, 38, 40, 41, 42, 42, 44, 47, 48, 49, 50, 53, 54, 56, 60, 63, 63, 64, 66, 67, 68, 71, 74, 76, 78, 79, 80, 82, 83, 86, 88, 89, 90, 91, 93, 94, 99, 103, 106]
  | _ => []
def Sd17_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 5, 8, 9, 13, 15]
  | _ => []
def Sd17_0_cbT : Nat → Nat → List Nat
  | 4 => Sd17_0_cbT_L4
  | 5 => Sd17_0_cbT_L5
  | 6 => Sd17_0_cbT_L6
  | _ => fun _ => []
def Sd17_0_cbAt (s b : Nat) : Nat := (Sd17_0_cbT s (b / 64)).getD (b % 64) 0
def Sd17_0_cpAt (s i : Nat) : Nat := (Sd17_0_cpT s (i / 64)).getD (i % 64) 0
def Sd17_0_cvAt (k : Nat) : Nat :=
  let e := (Sd17_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d21_0 roots_d21_0 5 s ws hint
  | 1 => checkCutEntry dom_d19_2 roots_d19_2 5 s ws hint
  | 2 => checkCutEntry dom_d19_0 roots_d19_0 5 s ws hint
  | 3 => checkCutEntry dom_d21_4 roots_d21_4 5 s ws hint
  | 4 => checkCutEntry dom_d49_32 roots_d49_32 5 s ws hint
  | 5 => checkCutEntry dom_d81_0 roots_d81_0 5 s ws hint
  | 6 => checkCutEntry dom_d23_4 roots_d23_4 4 s ws hint
  | 7 => checkCutEntry dom_d113_32 roots_d113_32 4 s ws hint
  | _ => false
def Sd17_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd17_0_cpAt s) (fun k => Sd17_0_checkCutByIdx s ws (Sd17_0_cvAt k)) (h1 / Sd17_0_CM s) 12
    (Sd17_0_cbAt s (h1 % Sd17_0_CM s)) (Sd17_0_cbAt s (h1 % Sd17_0_CM s + 1))
def Sd17_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd17_0_cutHitH s (hk 0 ws) ws
theorem Sd17_0_cutHitH_sound {u ys} (h : Sd17_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d17_0 Sd17_0_goalM u ys := by
  unfold Sd17_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd17_0_checkCutByIdx u ys (Sd17_0_cvAt k) = true := hk1
  unfold Sd17_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d113_32 _ hc
  · contradiction
theorem Sd17_0_cutHit_sound {u ys} (h : Sd17_0_cutHit u ys = true) : ¬ RunD dom_d17_0 Sd17_0_goalM u ys := Sd17_0_cutHitH_sound h
def Sd17_0_symsG : List (List (Nat × Nat)) := []
theorem Sd17_0_symsG_ok : Sd17_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_0 == dom_d17_0) && (applyMoves ms Sd17_0_goalM == Sd17_0_goalM)) = true := by decide +kernel
def Sd17_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
set_option maxRecDepth 100000 in
def Sd17_0_xsG : List Nat := [(75058848482372 * 18446744073709551616 + 75058848482372), (88304527626320 * 18446744073709551616 + 88304527626320)]
def Sd17_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_0_symsG cz (hk 0 cz)
def Sd17_0_oriC (zs : List Nat) : List Nat := capply dom_d17_0 Sd17_0_goalM (csel (ckeys Sd17_0_xsG Sd17_0_goalM zs) Sd17_0_netG) zs
def Sd17_0_ori (zs : List Nat) : List Nat := Sd17_0_oriP (Sd17_0_oriC zs)
theorem Sd17_0_ori_ok {u ys} (h : RunD dom_d17_0 Sd17_0_goalM u ys) : RunD dom_d17_0 Sd17_0_goalM u (Sd17_0_ori ys) :=
  pickMin_runD 0 (Sd17_0_oriC ys) (capply_runD (csel (ckeys Sd17_0_xsG Sd17_0_goalM ys) Sd17_0_netG) ys h) Sd17_0_symsG (Sd17_0_oriC ys) (hk 0 (Sd17_0_oriC ys)) Sd17_0_symsG_ok (capply_runD (csel (ckeys Sd17_0_xsG Sd17_0_goalM ys) Sd17_0_netG) ys h)
def Sd17_0_Z (s : Nat) := bar dom_d17_0 Sd17_0_goalM Sd17_0_pairsG Sd17_0_r1sG Sd17_0_r2sG Sd17_0_mpG Sd17_0_SD Sd17_0_SS Sd17_0_NN Sd17_0_htAt Sd17_0_idxH Sd17_0_ori 0 Sd17_0_pool6G Sd17_0_cutHitH s
theorem Sd17_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_0_Z 0 i = true := by omega
theorem Sd17_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_0_Z 1 i = true := by omega
theorem Sd17_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd17_0_Z 2 i = true := by omega
theorem Sd17_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd17_0_Z 3 i = true := by omega
theorem Sd17_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd17_0_Z 4 i = true := by omega
theorem Sd17_0_z5_0 : span (Sd17_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd17_0_z5_1 : span (Sd17_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd17_0_z5_2 : span (Sd17_0_Z 5) 4 8 = true := by decide +kernel
theorem Sd17_0_z5_3 : span (Sd17_0_Z 5) 3 12 = true := by decide +kernel
theorem Sd17_0_z5 : ∀ i, 0 ≤ i → i < 15 → Sd17_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd17_0_z5_0 i (by omega) (by omega) else span_ok Sd17_0_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd17_0_z5_2 i (by omega) (by omega) else span_ok Sd17_0_z5_3 i (by omega) (by omega)))
theorem Sd17_0_z6_0 : span (Sd17_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd17_0_z6_1 : span (Sd17_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd17_0_z6_2 : span (Sd17_0_Z 6) 2 8 = true := by decide +kernel
theorem Sd17_0_z6 : ∀ i, 0 ≤ i → i < 10 → Sd17_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd17_0_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd17_0_z6_1 i (by omega) (by omega) else span_ok Sd17_0_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_0_z7 : ∀ i, 0 ≤ i → i < 1 → Sd17_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd17_0_Z 7) 1 0 = true)
theorem Sd17_0_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd17_0_NN s, Sd17_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z7 i (Nat.zero_le i) hi
def Sd17_0_RootG (s : Nat) : Bool :=
  scr dom_d17_0 Sd17_0_goalM s Sd17_0_pool6G Sd17_0_xsM || Sd17_0_cutHit s (Sd17_0_ori Sd17_0_xsM) || found Sd17_0_SS Sd17_0_NN Sd17_0_idx s (Sd17_0_ori Sd17_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_0_rootChecked : span Sd17_0_RootG 4 4 = true := by decide +kernel
theorem Sd17_0_proper_failG : ∀ zs ∈ Sd17_0_xsM.sublists, zs ≠ Sd17_0_xsM → unorientedCov Sd17_0_pairsG zs = false := by decide +kernel
theorem Sd17_0_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d17_0 Sd17_0_goalM s Sd17_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_0_rootChecked s hmin (by omega)
  unfold Sd17_0_RootG at hr
  rw [scr_no Sd17_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_0_cutHit_sound hcut (Sd17_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_0_SD_eq (by decide +kernel) Sd17_0_ori_ok Sd17_0_cutHitH_sound Sd17_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_0_ori_ok h))
theorem Sd17_0_noCircuit : Lower dom_d17_0 roots_d17_0 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd17_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd17_0_proper_failG Sd17_0_noRunFull
theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 8 := Sd17_0_noCircuit

def dom_d15_0 : Nat := (281479271743489 * 18446744073709551616 + 281479271743489)
set_option maxRecDepth 100000 in
def roots_d15_0 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_0_pairsG : List (Nat × Nat) := [(16, 48), (16, 80), (32, 48), (32, 96), (64, 80), (64, 96)]
set_option maxRecDepth 100000 in
def Sd15_0_r1sG : List Nat := [16, 16, 32, 32, 64, 64]
set_option maxRecDepth 100000 in
def Sd15_0_r2sG : List Nat := [48, 80, 48, 96, 80, 96]
def Sd15_0_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_0_pool6G : List Nat := []
def Sd15_0_xsM : List Nat := roots_d15_0.map (· &&& dom_d15_0)
def Sd15_0_goalM : Nat := goalT &&& dom_d15_0
def Sd15_0_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_0_dictT : Nat → List Nat
  | 0 => [(281474976776192 * 18446744073709551616 + 281474976776192), (281479271677952 * 18446744073709551616 + 281479271677952), (281479271743489 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_0_wireAt (i : Nat) : Nat := (Sd15_0_dictT (i / 64)).getD (i % 64) 0
def Sd15_0_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_0_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_0_stT_L2
  | 3 => Sd15_0_stT_L3
  | _ => fun _ => []
def Sd15_0_SS (s j : Nat) : List Nat := ((Sd15_0_stT s (j / 64)).getD (j % 64) []).map Sd15_0_wireAt
def Sd15_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_0_SS s j).map (fun w => (w, projBit Sd15_0_r1sG w, projBit Sd15_0_r2sG w))
theorem Sd15_0_SD_eq (s j : Nat) :
    Sd15_0_SD s j = (Sd15_0_SS s j).map (fun w => (w, projBit Sd15_0_r1sG w, projBit Sd15_0_r2sG w)) := rfl
def Sd15_0_htAt (s i : Nat) : Nat := hk 0 (Sd15_0_SS s i)
def Sd15_0_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_0_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_0_btT : Nat → Nat → List Nat
  | 2 => Sd15_0_btT_L2
  | 3 => Sd15_0_btT_L3
  | _ => fun _ => []
def Sd15_0_btAt (s b : Nat) : Nat := (Sd15_0_btT s (b / 64)).getD (b % 64) 0
def Sd15_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_0_htAt s) (Sd15_0_NN s) h1 4 (Sd15_0_btAt s (h1 % Sd15_0_BM s))
def Sd15_0_idx (s : Nat) (zs : List Nat) : Nat := Sd15_0_idxH s (hk 0 zs)
def Sd15_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_0_CM : Nat → Nat
  | _ => 1
def Sd15_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_0_cbAt (s b : Nat) : Nat := (Sd15_0_cbT s (b / 64)).getD (b % 64) 0
def Sd15_0_cpAt (s i : Nat) : Nat := (Sd15_0_cpT s (i / 64)).getD (i % 64) 0
def Sd15_0_cvAt (k : Nat) : Nat :=
  let e := (Sd15_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_0_cpAt s) (fun k => Sd15_0_checkCutByIdx s ws (Sd15_0_cvAt k)) (h1 / Sd15_0_CM s) 12
    (Sd15_0_cbAt s (h1 % Sd15_0_CM s)) (Sd15_0_cbAt s (h1 % Sd15_0_CM s + 1))
def Sd15_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_0_cutHitH s (hk 0 ws) ws
theorem Sd15_0_cutHitH_sound {u ys} (h : Sd15_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_0 Sd15_0_goalM u ys := by
  unfold Sd15_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_0_checkCutByIdx u ys (Sd15_0_cvAt k) = true := hk1
  unfold Sd15_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_0_cutHit_sound {u ys} (h : Sd15_0_cutHit u ys = true) : ¬ RunD dom_d15_0 Sd15_0_goalM u ys := Sd15_0_cutHitH_sound h
def Sd15_0_symsG : List (List (Nat × Nat)) := []
theorem Sd15_0_symsG_ok : Sd15_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_0 == dom_d15_0) && (applyMoves ms Sd15_0_goalM == Sd15_0_goalM)) = true := by decide +kernel
def Sd15_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_0_xsG : List Nat := [(281474976776192 * 18446744073709551616 + 281474976776192), (281479271677952 * 18446744073709551616 + 281479271677952), (281479271743489 * 18446744073709551616 + 0)]
def Sd15_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_0_symsG cz (hk 0 cz)
def Sd15_0_oriC (zs : List Nat) : List Nat := capply dom_d15_0 Sd15_0_goalM (csel (ckeys Sd15_0_xsG Sd15_0_goalM zs) Sd15_0_netG) zs
def Sd15_0_ori (zs : List Nat) : List Nat := Sd15_0_oriP (Sd15_0_oriC zs)
theorem Sd15_0_ori_ok {u ys} (h : RunD dom_d15_0 Sd15_0_goalM u ys) : RunD dom_d15_0 Sd15_0_goalM u (Sd15_0_ori ys) :=
  pickMin_runD 0 (Sd15_0_oriC ys) (capply_runD (csel (ckeys Sd15_0_xsG Sd15_0_goalM ys) Sd15_0_netG) ys h) Sd15_0_symsG (Sd15_0_oriC ys) (hk 0 (Sd15_0_oriC ys)) Sd15_0_symsG_ok (capply_runD (csel (ckeys Sd15_0_xsG Sd15_0_goalM ys) Sd15_0_netG) ys h)
def Sd15_0_Z (s : Nat) := bar dom_d15_0 Sd15_0_goalM Sd15_0_pairsG Sd15_0_r1sG Sd15_0_r2sG Sd15_0_mpG Sd15_0_SD Sd15_0_SS Sd15_0_NN Sd15_0_htAt Sd15_0_idxH Sd15_0_ori 0 Sd15_0_pool6G Sd15_0_cutHitH s
theorem Sd15_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_0_Z 0 i = true := by omega
theorem Sd15_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_0_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_0_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_0_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_0_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_0_Z 3) 1 0 = true)
theorem Sd15_0_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_0_NN s, Sd15_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_0_z3 i (Nat.zero_le i) hi
def Sd15_0_RootG (s : Nat) : Bool :=
  scr dom_d15_0 Sd15_0_goalM s Sd15_0_pool6G Sd15_0_xsM || Sd15_0_cutHit s (Sd15_0_ori Sd15_0_xsM) || found Sd15_0_SS Sd15_0_NN Sd15_0_idx s (Sd15_0_ori Sd15_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_0_rootChecked : span Sd15_0_RootG 2 2 = true := by decide +kernel
theorem Sd15_0_proper_failG : ∀ zs ∈ Sd15_0_xsM.sublists, zs ≠ Sd15_0_xsM → unorientedCov Sd15_0_pairsG zs = false := by decide +kernel
theorem Sd15_0_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_0 Sd15_0_goalM s Sd15_0_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_0_rootChecked s hmin (by omega)
  unfold Sd15_0_RootG at hr
  rw [scr_no Sd15_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_0_cutHit_sound hcut (Sd15_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_0_SD_eq (by decide +kernel) Sd15_0_ori_ok Sd15_0_cutHitH_sound Sd15_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_0_ori_ok h))
theorem Sd15_0_noCircuit : Lower dom_d15_0 roots_d15_0 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_0_proper_failG Sd15_0_noRunFull
theorem low_d15_0 : Lower dom_d15_0 roots_d15_0 goalT 4 := Sd15_0_noCircuit

def dom_d7_0 : Nat := (72340172838076673 * 18446744073709551616 + 72340172838076673)
set_option maxRecDepth 100000 in
def roots_d7_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_0 : Lower dom_d7_0 roots_d7_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((72058693566333184 * 18446744073709551616 + 72058693566333184), 64, 72)] (by decide +kernel) (by decide +kernel) low_d15_0

def dom_d15_2 : Nat := (1125917086973956 * 18446744073709551616 + 1125917086973956)
set_option maxRecDepth 100000 in
def roots_d15_2 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_2 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d15_2 : Lower dom_d23_2 roots_d23_2 (applyMoves isoMv_d15_2 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d23_2
theorem low_d15_2 : Lower dom_d15_2 roots_d15_2 goalT 4 :=
  lower_iso isoMv_d15_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_2

def dom_d7_2 : Nat := (289360691352306692 * 18446744073709551616 + 289360691352306692)
set_option maxRecDepth 100000 in
def roots_d7_2 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_2 : Lower dom_d7_2 roots_d7_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((288234774265332736 * 18446744073709551616 + 288234774265332736), 34, 42)] (by decide +kernel) (by decide +kernel) low_d15_2

def dom_d5_0 : Nat := (361700864190383365 * 18446744073709551616 + 361700864190383365)
set_option maxRecDepth 100000 in
def roots_d5_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_0_pairsG : List (Nat × Nat) := [(8, 72), (10, 42), (10, 74), (16, 48), (16, 80), (18, 50), (18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (32, 48), (32, 96), (34, 42), (34, 50), (34, 98), (40, 42), (40, 56), (40, 104), (64, 72), (64, 80), (64, 96), (66, 74), (66, 82), (66, 98)]
set_option maxRecDepth 100000 in
def Sd5_0_r1sG : List Nat := [8, 10, 10, 16, 16, 18, 18, 24, 24, 26, 26, 32, 32, 34, 34, 34, 40, 40, 40, 64, 64, 64, 66, 66, 66]
set_option maxRecDepth 100000 in
def Sd5_0_r2sG : List Nat := [72, 42, 74, 48, 80, 50, 82, 56, 88, 58, 90, 48, 96, 42, 50, 98, 42, 56, 104, 72, 80, 96, 74, 82, 98]
def Sd5_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd5_0_pool6G : List Nat := []
def Sd5_0_xsM : List Nat := roots_d5_0.map (· &&& dom_d5_0)
def Sd5_0_goalM : Nat := goalT &&& dom_d5_0
def Sd5_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd5_0_dictT : Nat → List Nat
  | 0 => [(289360691352306692 * 18446744073709551616 + 289360691352306692), (360293467831665920 * 18446744073709551616 + 360293467831665920), (361700864190382080 * 18446744073709551616 + 361695345157406720), (361700864190383365 * 18446744073709551616 + 361700864106168320), (361695345157406720 * 18446744073709551616 + 361695345157406720), (361700864106168320 * 18446744073709551616 + 361700864106168320), (361700864190055680 * 18446744073709551616 + 360293467831665920), (361700864190383365 * 18446744073709551616 + 0), (361700864106168320 * 18446744073709551616 + 0), 361700864190383365, (84215045 * 18446744073709551616 + 84215045)]
  | _ => []
def Sd5_0_wireAt (i : Nat) : Nat := (Sd5_0_dictT (i / 64)).getD (i % 64) 0
def Sd5_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd5_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6, 7], [0, 1, 4, 8, 3], [0, 1, 5, 2, 7]]
  | _ => []
def Sd5_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 5, 7, 3], [9, 0, 1, 4, 5, 7], [10, 0, 1, 4, 5, 7], [0, 1, 4, 8, 5, 7], [9, 0, 1, 4, 5], [10, 0, 1, 4, 7]]
  | _ => []
def Sd5_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 5, 7]]
  | _ => []
def Sd5_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd5_0_stT_L3
  | 4 => Sd5_0_stT_L4
  | 5 => Sd5_0_stT_L5
  | 6 => Sd5_0_stT_L6
  | _ => fun _ => []
def Sd5_0_SS (s j : Nat) : List Nat := ((Sd5_0_stT s (j / 64)).getD (j % 64) []).map Sd5_0_wireAt
def Sd5_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd5_0_SS s j).map (fun w => (w, projBit Sd5_0_r1sG w, projBit Sd5_0_r2sG w))
theorem Sd5_0_SD_eq (s j : Nat) :
    Sd5_0_SD s j = (Sd5_0_SS s j).map (fun w => (w, projBit Sd5_0_r1sG w, projBit Sd5_0_r2sG w)) := rfl
def Sd5_0_htAt (s i : Nat) : Nat := hk 0 (Sd5_0_SS s i)
def Sd5_0_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd5_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2]
  | _ => []
def Sd5_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 3, 3, 3, 5, 5, 6]
  | _ => []
def Sd5_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_0_btT : Nat → Nat → List Nat
  | 3 => Sd5_0_btT_L3
  | 4 => Sd5_0_btT_L4
  | 5 => Sd5_0_btT_L5
  | 6 => Sd5_0_btT_L6
  | _ => fun _ => []
def Sd5_0_btAt (s b : Nat) : Nat := (Sd5_0_btT s (b / 64)).getD (b % 64) 0
def Sd5_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_0_htAt s) (Sd5_0_NN s) h1 4 (Sd5_0_btAt s (h1 % Sd5_0_BM s))
def Sd5_0_idx (s : Nat) (zs : List Nat) : Nat := Sd5_0_idxH s (hk 0 zs)
def Sd5_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (3, 0), (2, 0)]
  | _ => []
def Sd5_0_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd5_0_cpT_L4 : Nat → List Nat
  | 0 => [45217153351680, 45948903358464, 30035434864641, 69754609401857, 70062306754563, 23071483232256, 66876508995586]
  | _ => []
def Sd5_0_cpT_L5 : Nat → List Nat
  | 0 => [692973993986, 3354456817665, 8483288580097, 11071606489090, 3398812434432, 5816092327938, 5767870808064, 2520118788099, 17533921460226, 4983095099395, 5596979986432, 11333532254211, 12067666001920, 7973547868163, 10627754295299, 16724404994048, 17062204604416, 6570915069955, 7110373212162, 9423591374850, 9665496023040, 704273514496, 13167627796480, 13211983413248, 14257891049475, 3752601190400, 1255959429123, 5621965783042, 9283189538816, 17444511023104]
  | _ => []
def Sd5_0_cpT : Nat → Nat → List Nat
  | 4 => Sd5_0_cpT_L4
  | 5 => Sd5_0_cpT_L5
  | _ => fun _ => []
def Sd5_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 5, 7]
  | _ => []
def Sd5_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 4, 6, 6, 7, 9, 13, 17, 19, 21, 23, 24, 25, 25, 26, 27, 30]
  | _ => []
def Sd5_0_cbT : Nat → Nat → List Nat
  | 4 => Sd5_0_cbT_L4
  | 5 => Sd5_0_cbT_L5
  | _ => fun _ => []
def Sd5_0_cbAt (s b : Nat) : Nat := (Sd5_0_cbT s (b / 64)).getD (b % 64) 0
def Sd5_0_cpAt (s i : Nat) : Nat := (Sd5_0_cpT s (i / 64)).getD (i % 64) 0
def Sd5_0_cvAt (k : Nat) : Nat :=
  let e := (Sd5_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd5_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 1 => checkCutEntry dom_d7_2 roots_d7_2 5 s ws hint
  | 2 => checkCutEntry dom_d15_0 roots_d15_0 4 s ws hint
  | 3 => checkCutEntry dom_d21_0 roots_d21_0 5 s ws hint
  | _ => false
def Sd5_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd5_0_cpAt s) (fun k => Sd5_0_checkCutByIdx s ws (Sd5_0_cvAt k)) (h1 / Sd5_0_CM s) 12
    (Sd5_0_cbAt s (h1 % Sd5_0_CM s)) (Sd5_0_cbAt s (h1 % Sd5_0_CM s + 1))
def Sd5_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd5_0_cutHitH s (hk 0 ws) ws
theorem Sd5_0_cutHitH_sound {u ys} (h : Sd5_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d5_0 Sd5_0_goalM u ys := by
  unfold Sd5_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd5_0_checkCutByIdx u ys (Sd5_0_cvAt k) = true := hk1
  unfold Sd5_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_0 _ hc
  · contradiction
theorem Sd5_0_cutHit_sound {u ys} (h : Sd5_0_cutHit u ys = true) : ¬ RunD dom_d5_0 Sd5_0_goalM u ys := Sd5_0_cutHitH_sound h
def Sd5_0_symsG : List (List (Nat × Nat)) := []
theorem Sd5_0_symsG_ok : Sd5_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_0 == dom_d5_0) && (applyMoves ms Sd5_0_goalM == Sd5_0_goalM)) = true := by decide +kernel
def Sd5_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd5_0_xsG : List Nat := []
def Sd5_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_0_symsG cz (hk 0 cz)
def Sd5_0_oriC (zs : List Nat) : List Nat := capply dom_d5_0 Sd5_0_goalM (csel (ckeys Sd5_0_xsG Sd5_0_goalM zs) Sd5_0_netG) zs
def Sd5_0_ori (zs : List Nat) : List Nat := Sd5_0_oriP (Sd5_0_oriC zs)
theorem Sd5_0_ori_ok {u ys} (h : RunD dom_d5_0 Sd5_0_goalM u ys) : RunD dom_d5_0 Sd5_0_goalM u (Sd5_0_ori ys) :=
  pickMin_runD 0 (Sd5_0_oriC ys) (capply_runD (csel (ckeys Sd5_0_xsG Sd5_0_goalM ys) Sd5_0_netG) ys h) Sd5_0_symsG (Sd5_0_oriC ys) (hk 0 (Sd5_0_oriC ys)) Sd5_0_symsG_ok (capply_runD (csel (ckeys Sd5_0_xsG Sd5_0_goalM ys) Sd5_0_netG) ys h)
def Sd5_0_Z (s : Nat) := bar dom_d5_0 Sd5_0_goalM Sd5_0_pairsG Sd5_0_r1sG Sd5_0_r2sG Sd5_0_mpG Sd5_0_SD Sd5_0_SS Sd5_0_NN Sd5_0_htAt Sd5_0_idxH Sd5_0_ori 0 Sd5_0_pool6G Sd5_0_cutHitH s
theorem Sd5_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_0_Z 0 i = true := by omega
theorem Sd5_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_0_Z 1 i = true := by omega
theorem Sd5_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd5_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd5_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd5_0_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_0_z4 : ∀ i, 0 ≤ i → i < 3 → Sd5_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd5_0_Z 4) 3 0 = true)
theorem Sd5_0_z5_0 : span (Sd5_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_0_z5_1 : span (Sd5_0_Z 5) 2 4 = true := by decide +kernel
theorem Sd5_0_z5 : ∀ i, 0 ≤ i → i < 6 → Sd5_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_0_z5_0 i (by omega) (by omega) else span_ok Sd5_0_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd5_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd5_0_Z 6) 1 0 = true)
theorem Sd5_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd5_0_NN s, Sd5_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd5_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z6 i (Nat.zero_le i) hi
def Sd5_0_RootG (s : Nat) : Bool :=
  scr dom_d5_0 Sd5_0_goalM s Sd5_0_pool6G Sd5_0_xsM || Sd5_0_cutHit s (Sd5_0_ori Sd5_0_xsM) || found Sd5_0_SS Sd5_0_NN Sd5_0_idx s (Sd5_0_ori Sd5_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_0_rootChecked : span Sd5_0_RootG 3 4 = true := by decide +kernel
theorem Sd5_0_proper_failG : ∀ zs ∈ Sd5_0_xsM.sublists, zs ≠ Sd5_0_xsM → unorientedCov Sd5_0_pairsG zs = false := by decide +kernel
theorem Sd5_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d5_0 Sd5_0_goalM s Sd5_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd5_0_rootChecked s hmin (by omega)
  unfold Sd5_0_RootG at hr
  rw [scr_no Sd5_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd5_0_cutHit_sound hcut (Sd5_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd5_0_SD_eq (by decide +kernel) Sd5_0_ori_ok Sd5_0_cutHitH_sound Sd5_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd5_0_ori_ok h))
theorem Sd5_0_noCircuit : Lower dom_d5_0 roots_d5_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd5_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd5_0_proper_failG Sd5_0_noRunFull
theorem low_d5_0 : Lower dom_d5_0 roots_d5_0 goalT 7 := Sd5_0_noCircuit

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d3_0 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d3_0 : Lower dom_d5_0 roots_d5_0 (applyMoves isoMv_d3_0 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d5_0
theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 7 :=
  lower_iso isoMv_d3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d3_0

def dom_d15_4 : Nat := (4503668347895824 * 18446744073709551616 + 4503668347895824)
set_option maxRecDepth 100000 in
def roots_d15_4 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_4 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d15_4 : Lower dom_d23_2 roots_d23_2 (applyMoves isoMv_d15_4 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d23_2
theorem low_d15_4 : Lower dom_d15_4 roots_d15_4 goalT 4 :=
  lower_iso isoMv_d15_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_4

def dom_d13_4 : Nat := (22518341739479120 * 18446744073709551616 + 22518341739479120)
set_option maxRecDepth 100000 in
def roots_d13_4 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_4 : Lower dom_d13_4 roots_d13_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18014673391583296 * 18446744073709551616 + 18014673391583296), 36, 38)] (by decide +kernel) (by decide +kernel) low_d15_4

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((6148820866244280320 * 18446744073709551616 + 6148820866244280320), 32, 48)] (by decide +kernel) (by decide +kernel) low_d49_32

def dom_d97_32 : Nat := 6148914689804861440
set_option maxRecDepth 100000 in
def roots_d97_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d97_32 : Lower dom_d97_32 roots_d97_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(6148820866244280320, 32, 48)] (by decide +kernel) (by decide +kernel) low_d113_32

def dom_d11_2 : Nat := (19140590478557252 * 18446744073709551616 + 19140590478557252)
set_option maxRecDepth 100000 in
def roots_d11_2 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_2 : Lower dom_d11_2 roots_d11_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18014673391583296 * 18446744073709551616 + 18014673391583296), 34, 38)] (by decide +kernel) (by decide +kernel) low_d15_2

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(6, 38), (8, 72), (10, 42), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (16, 48), (16, 80), (18, 50), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (32, 96), (34, 38), (34, 42), (34, 50), (34, 98), (36, 38), (36, 44), (36, 52), (36, 100), (40, 42), (40, 44), (40, 56), (40, 104), (64, 72), (64, 80), (64, 96), (66, 74), (66, 82), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [6, 8, 10, 10, 12, 12, 14, 14, 16, 16, 18, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 32, 34, 34, 34, 34, 36, 36, 36, 36, 40, 40, 40, 40, 64, 64, 64, 66, 66, 66, 68, 68, 68, 70, 70, 70]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [38, 72, 42, 74, 44, 76, 46, 78, 48, 80, 50, 82, 52, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 48, 96, 38, 42, 50, 98, 38, 44, 52, 100, 42, 44, 56, 104, 72, 80, 96, 74, 82, 98, 76, 84, 100, 78, 86, 102]
def Sd1_0_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 5 => 9
  | 6 => 73
  | 7 => 89
  | 8 => 19
  | 9 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(4919131752989213764 * 18446744073709551616 + 4919131752989213764), (5787213827046133840 * 18446744073709551616 + 5787213827046133840), (6124988953138320640 * 18446744073709551616 + 23925738098196565), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (6148914691236517205 * 18446744073709551616 + 6124988953138320640), 361700865537824085, (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148914691236517205 * 18446744073709551616 + 4919131752989213764), (6076574518398440532 * 18446744073709551616 + 6076574518398440532), (6148914691236495360 * 18446744073709551616 + 6148820867675914240), (6148914691236517205 * 18446744073709551616 + 6148914689804861440), (23925738098196565 * 18446744073709551616 + 23925738098196565), (6148914691236517205 * 18446744073709551616 + 5787213825698693120), (361700864190383365 * 18446744073709551616 + 361700864190383365), (6144129543616877892 * 18446744073709551616 + 6144129543616877892), (6148914689804861440 * 18446744073709551616 + 0), (5570645 * 18446744073709551616 + 23925738098196565), (6148914691230946560 * 18446744073709551616 + 6124988953138320640), (6148914691236517205 * 18446744073709551616 + 0), 23925738092625920, (1431655765 * 18446744073709551616 + 361700865537824085), (6148914689804861440 * 18446744073709551616 + 5787213825698693120), (6148914691230946560 * 18446744073709551616 + 6147507294872556800), (6148914690950186052 * 18446744073709551616 + 6076574518128952388), 361700864190383365, 23925738098196565, (6124988953138320640 * 18446744073709551616 + 0), (6148914691236517205 * 18446744073709551616 + 5787213827046133840), 6148914691236517205, (1229782938247303441 * 18446744073709551616 + 1229782938247303441), (1431655765 * 18446744073709551616 + 1431655765), (4919131751843889152 * 18446744073709551616 + 4919131751843889152), (6148914689804861440 * 18446744073709551616 + 4919131751843889152), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), 23925739524281685, (6148914691236517205 * 18446744073709551616 + 4629771061636907072), (6148914691236517205 * 18446744073709551616 + 361700864106168320), (361700864106168320 * 18446744073709551616 + 361700864106168320), (6148914691235403076 * 18446744073709551616 + 6144129543616877892), 4919131752989213764, (23925738098196565 * 18446744073709551616 + 23925738092625920), (6148914691236517205 * 18446744073709551616 + 23925738092625920), (23925738092625920 * 18446744073709551616 + 23925738092625920), (6148914691236517205 * 18446744073709551616 + 4919131751843889152), (1431655765 * 18446744073709551616 + 23925739524281685), (4919131753275544917 * 18446744073709551616 + 4919131753275544917), (6148914691236517205 * 18446744073709551616 + 6147507294872556800), (6124988951712235520 * 18446744073709551616 + 6124988951712235520), (6148914689804861440 * 18446744073709551616 + 6124988951712235520), (23925738098196565 * 18446744073709551616 + 0), (6124988953138320640 * 18446744073709551616 + 6124988951712235520), (6148914691230946560 * 18446744073709551616 + 6148914691230946560), (6144129543616877892 * 18446744073709551616 + 4919131752989213764), (6148914326164296960 * 18446744073709551616 + 6148820867675914240), (6124988953143891285 * 18446744073709551616 + 6124988953143891285), (6148914691230946560 * 18446744073709551616 + 6148914689804861440), 6124988953138320640, (6148914691236517205 * 18446744073709551616 + 6124988951712235520), (6148914690950186052 * 18446744073709551616 + 4919131752989213764), (6148914691152302160 * 18446744073709551616 + 6148914691152302160)]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 7, 3, 4, 8], [0, 1, 9, 7, 10, 11], [12, 0, 1, 10, 11], [6, 7, 3, 4, 8, 13], [0, 1, 2, 3, 4], [14, 0, 7, 10, 11], [12, 0, 1, 7, 10, 11], [0, 1, 7, 15, 10, 11]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 7, 15, 3, 16, 11], [17, 0, 1, 3, 4, 18, 19], [20, 0, 1, 7, 3, 4, 19], [12, 0, 1, 7, 3, 16, 11], [21, 0, 7, 3, 4, 19], [0, 7, 3, 22, 4, 23, 19], [0, 7, 3, 22, 4, 24, 19], [25, 7, 3, 4, 19, 8], [26, 0, 1, 27, 3, 4], [0, 1, 7, 15, 4, 10, 19], [12, 3, 4, 19, 8, 28], [12, 0, 1, 7, 4, 10, 19], [12, 0, 1, 4, 10, 19], [29, 14, 30, 7, 3, 4], [14, 0, 3, 4, 18, 19], [21, 0, 1, 7, 3, 4, 19], [31, 12, 0, 3, 19, 28], [0, 7, 3, 4, 13, 5], [12, 0, 1, 3, 16, 11], [31, 14, 32, 7, 3, 19], [14, 7, 3, 33, 4, 19], [29, 31, 14, 0, 7, 3], [12, 0, 1, 3, 4, 18, 19], [31, 12, 0, 34, 3, 19], [35, 0, 1, 7, 3, 4, 19], [7, 3, 4, 19, 36, 8, 28], [31, 12, 14, 0, 3, 19], [0, 7, 3, 4, 19, 37], [29, 38, 0, 7, 3, 4], [0, 1, 9, 7, 3, 16, 11], [26, 0, 7, 3, 4, 19, 28], [25, 31, 0, 7, 3, 19], [6, 0, 7, 3, 4, 19, 13], [0, 1, 3, 4, 18, 39, 19], [40, 29, 14, 7, 3, 4], [41, 0, 1, 7, 3, 4, 19], [41, 0, 1, 3, 4, 19], [0, 1, 15, 3, 4, 18, 19], [29, 14, 32, 7, 3, 4], [12, 0, 3, 22, 4, 19], [0, 1, 7, 3, 4, 19, 42], [43, 0, 1, 7, 3, 19, 11], [26, 0, 34, 7, 3, 4, 19], [14, 7, 3, 4, 19, 44], [0, 1, 9, 7, 4, 10, 19], [12, 0, 3, 4, 19, 13], [29, 31, 12, 0, 1, 3], [31, 14, 7, 3, 19, 8], [29, 12, 0, 34, 3, 4], [45, 0, 1, 7, 3, 4, 19], [17, 0, 1, 7, 3, 4, 19], [31, 14, 46, 7, 3, 19], [17, 0, 1, 3, 4, 19], [25, 29, 0, 7, 3, 4], [0, 1, 9, 3, 4, 18, 19], [21, 0, 7, 3, 22, 4, 19], [29, 12, 0, 3, 4, 28], [21, 0, 7, 3, 4, 19, 28], [26, 0, 1, 27, 3, 4, 5], [38, 7, 3, 4, 19, 8], [31, 12, 46, 1, 3, 19], [14, 0, 7, 4, 10, 19], [7, 3, 4, 8, 13], [0, 1, 7, 10, 11]]
  | 1 => [[40, 29, 12, 1, 3, 4], [0, 7, 3, 4, 19, 13, 47], [29, 14, 7, 3, 4, 8], [26, 0, 1, 7, 3, 4, 19], [14, 0, 7, 3, 16, 11], [29, 12, 14, 0, 3, 4], [6, 0, 7, 3, 4, 19], [31, 38, 0, 7, 3, 19], [31, 14, 30, 7, 3, 19]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[31, 14, 0, 7, 3, 19], [31, 0, 1, 48, 7, 3, 19], [0, 7, 3, 4, 19, 13], [29, 14, 0, 7, 3, 4, 19], [0, 1, 7, 3, 49, 4, 19, 5], [0, 1, 9, 7, 3, 4, 19, 11], [26, 0, 1, 7, 3, 4, 19], [31, 0, 1, 7, 15, 3, 4, 19], [46, 1, 7, 3, 4, 19], [31, 12, 0, 1, 7, 3, 19], [50, 12, 0, 1, 3, 4, 19], [29, 12, 0, 1, 7, 3, 4, 19], [0, 1, 51, 3, 4, 19], [1, 7, 3, 4, 19, 8, 28], [0, 1, 7, 15, 3, 4, 19, 11], [12, 0, 1, 3, 4, 52, 19], [31, 0, 34, 7, 3, 19], [1, 7, 53, 3, 4, 19], [14, 7, 3, 4, 19, 8], [0, 1, 7, 3, 16, 11], [0, 1, 27, 3, 4, 5], [29, 0, 1, 7, 3, 4, 28], [14, 32, 7, 3, 4, 19], [0, 7, 3, 22, 4, 19], [40, 29, 1, 7, 3, 4], [14, 0, 7, 3, 4, 52, 19], [29, 0, 1, 7, 3, 4, 5], [29, 14, 0, 7, 3, 4], [0, 1, 48, 3, 52, 19], [29, 0, 1, 48, 7, 3, 4], [31, 46, 1, 7, 3, 19], [0, 1, 3, 4, 18, 19], [12, 0, 1, 3, 16, 4, 19], [0, 1, 7, 4, 10, 19], [31, 0, 1, 9, 7, 3, 19], [32, 34, 7, 3, 4, 19], [14, 0, 7, 3, 16, 4, 19], [29, 0, 1, 9, 7, 3, 4, 19], [14, 30, 7, 3, 4, 19], [29, 12, 0, 1, 3, 4], [12, 0, 1, 3, 4, 19, 5], [12, 14, 0, 3, 4, 19], [43, 12, 0, 1, 3, 4, 19], [14, 0, 7, 3, 4, 19, 11], [31, 0, 7, 3, 19, 28], [12, 0, 1, 7, 3, 16, 4, 19], [0, 1, 7, 3, 22, 4, 19], [31, 0, 1, 7, 15, 3, 19], [29, 0, 1, 7, 15, 3, 4, 19], [31, 12, 0, 1, 3, 4, 19], [14, 0, 7, 3, 4, 19, 5], [26, 0, 1, 7, 3, 4, 19, 5], [0, 1, 7, 54, 4, 19], [31, 0, 1, 7, 55, 3, 19], [0, 1, 7, 3, 49, 4, 19], [0, 1, 7, 55, 3, 4, 19], [31, 14, 0, 7, 3, 4, 19], [29, 12, 0, 1, 7, 3, 4], [34, 7, 3, 4, 19, 8], [12, 0, 1, 3, 4, 19, 11], [0, 7, 3, 22, 4, 19, 28], [31, 0, 46, 1, 7, 3, 19], [29, 0, 34, 7, 3, 4], [0, 34, 7, 3, 4, 19, 5]]
  | 1 => [[31, 12, 0, 1, 7, 3, 4, 19], [31, 0, 1, 7, 3, 19, 28], [0, 1, 7, 3, 4, 18, 19], [0, 1, 7, 3, 56, 19], [0, 1, 9, 7, 3, 16, 4, 19], [29, 31, 0, 1, 7, 3], [12, 0, 1, 7, 3, 4, 19, 11], [43, 0, 1, 7, 3, 4, 19], [0, 1, 7, 15, 3, 16, 4, 19], [12, 0, 34, 3, 4, 19], [29, 0, 1, 9, 7, 3, 4], [12, 0, 3, 4, 19, 28], [7, 3, 4, 19, 8, 28], [38, 0, 7, 3, 4, 19], [57, 29, 0, 1, 7, 3, 4], [25, 0, 7, 3, 4, 19], [31, 12, 0, 1, 3, 19], [31, 0, 1, 9, 7, 3, 4, 19], [29, 0, 7, 3, 4, 28], [0, 7, 3, 4, 19, 28, 5], [29, 12, 0, 1, 3, 4, 19], [0, 1, 7, 3, 4, 19, 58], [29, 0, 1, 7, 15, 3, 4], [31, 0, 1, 7, 3, 19, 5], [1, 7, 3, 4, 59, 19]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 34, 7, 3, 4, 19], [0, 1, 48, 7, 3, 4, 19], [0, 1, 7, 15, 3, 4, 19], [0, 1, 7, 3, 16, 4, 19], [14, 0, 7, 3, 4, 19], [0, 1, 7, 3, 4, 52, 19], [0, 1, 7, 3, 4, 19, 11], [0, 1, 9, 7, 3, 4, 19], [29, 0, 1, 7, 3, 4, 19], [0, 1, 7, 3, 4, 19, 5], [0, 1, 7, 3, 4, 19, 28], [0, 1, 7, 3, 4, 60, 19], [12, 0, 1, 3, 4, 19], [29, 0, 1, 7, 3, 4], [0, 1, 27, 7, 3, 4, 19], [31, 0, 1, 7, 3, 19], [31, 0, 1, 7, 3, 4, 19], [0, 7, 3, 4, 19, 28], [12, 0, 1, 7, 3, 4, 19]]
  | _ => []
def Sd1_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 1, 7, 3, 4, 19]]
  | _ => []
def Sd1_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd1_0_stT_L5
  | 6 => Sd1_0_stT_L6
  | 7 => Sd1_0_stT_L7
  | 8 => Sd1_0_stT_L8
  | 9 => Sd1_0_stT_L9
  | _ => fun _ => []
def Sd1_0_SS (s j : Nat) : List Nat := ((Sd1_0_stT s (j / 64)).getD (j % 64) []).map Sd1_0_wireAt
def Sd1_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w))
theorem Sd1_0_SD_eq (s j : Nat) :
    Sd1_0_SD s j = (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w)) := rfl
def Sd1_0_htAt (s i : Nat) : Nat := hk 0 (Sd1_0_SS s i)
def Sd1_0_BM : Nat → Nat
  | 5 => 14
  | 6 => 110
  | 7 => 134
  | 8 => 29
  | 9 => 2
  | _ => 1
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 6, 8, 8]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 3, 3, 3, 4, 4, 6, 7, 7, 8, 9, 9, 9, 9, 10, 11, 11, 11, 11, 11, 12, 13, 13, 13, 13, 14, 15, 15, 15, 15, 16, 19, 20, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 24, 26, 26, 27, 28, 29, 32, 33, 34, 34, 34, 36, 37, 38, 38, 39]
  | 1 => [39, 39, 40, 42, 43, 44, 45, 46, 46, 46, 46, 47, 49, 49, 49, 49, 50, 52, 54, 54, 54, 54, 54, 54, 57, 57, 57, 57, 57, 60, 61, 64, 64, 64, 65, 66, 66, 66, 66, 66, 68, 70, 70, 71, 71, 72]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 5, 5, 8, 9, 9, 9, 9, 9, 9, 10, 11, 11, 12, 12, 14, 14, 14, 16, 17, 17, 18, 19, 22, 22, 24, 24, 25, 25, 27, 28, 29, 30, 31, 31, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 35, 36, 37, 38, 38, 38, 38, 39, 40, 41, 42, 44, 45, 45, 47, 48]
  | 1 => [48, 48, 49, 50, 52, 52, 52, 52, 53, 54, 54, 54, 55, 55, 57, 58, 59, 59, 60, 60, 61, 62, 62, 62, 63, 64, 65, 65, 65, 65, 66, 67, 68, 69, 69, 70, 70, 70, 70, 70, 70, 71, 71, 72, 72, 72, 72, 72, 73, 74, 75, 75, 75, 76, 78, 78, 79, 79, 79, 80, 81, 82, 83, 85]
  | 2 => [85, 87, 87, 87, 87, 87]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 5, 5, 6, 6, 6, 6, 7, 7, 9, 10, 10, 10, 12, 13, 13, 15, 18]
  | _ => []
def Sd1_0_btT_L9 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_btT : Nat → Nat → List Nat
  | 5 => Sd1_0_btT_L5
  | 6 => Sd1_0_btT_L6
  | 7 => Sd1_0_btT_L7
  | 8 => Sd1_0_btT_L8
  | 9 => Sd1_0_btT_L9
  | _ => fun _ => []
def Sd1_0_btAt (s b : Nat) : Nat := (Sd1_0_btT s (b / 64)).getD (b % 64) 0
def Sd1_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_0_htAt s) (Sd1_0_NN s) h1 4 (Sd1_0_btAt s (h1 % Sd1_0_BM s))
def Sd1_0_idx (s : Nat) (zs : List Nat) : Nat := Sd1_0_idxH s (hk 0 zs)
def Sd1_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(1156727227138, 0), (1207708947200, 0), (1156727227137, 0), (1129366016, 0), (1102088, 0), (2, 0), (1095766536, 0), (1095766528, 0), (7, 0), (0, 0), (877134340, 0), (1393562113, 0), (11, 0), (6, 0), (1393562114, 0), (8, 0), (12, 0), (1052929, 0), (1112560136, 0), (1381024257, 0), (1129366018, 0), (1112572416, 0), (9, 0), (1364247041, 0), (1, 0), (1139328959232, 0), (1364247042, 0), (1097984, 0), (3, 0), (1122149073664, 0), (1129366017, 0), (1393578496, 0), (1162625536, 0), (4, 0), (1162609154, 0), (1381024258, 0), (1104969220864, 0), (1381024256, 0), (73985, 0), (1393594880, 0), (1157669376, 0), (1078739456, 0), (1077993984, 0), (1081600, 0), (1094787584, 0), (8430080, 0), (1347453440, 0), (88138240, 0), (822157824, 0), (88138242, 0), (73986, 0), (25223680, 0), (1097985, 0), (1393562112, 0), (8450, 0), (42017280, 0), (822141440, 0), (1052930, 0), (1052936, 0), (1162641920, 0), (57602, 0), (1085704, 0), (41968128, 0), (1376834048, 0)]
  | 1 => [(786690, 0), (822870528, 0), (786689, 0), (528640, 0), (10, 0), (356573696, 0), (889233920, 0), (5, 0), (352395776, 0), (894468608, 0), (1077961216, 0), (625009152, 0), (1347469824, 0), (822125056, 0), (805331456, 0), (1112560128, 0), (1069312, 0), (1069320, 0), (24834, 0), (25240064, 0), (57601, 0), (524548, 0), (1360056833, 0), (1094771200, 0), (626016769, 0), (1094754816, 0), (41216, 0), (790788, 0), (843874816, 0), (1079022080, 0), (1095500288, 0), (88138241, 0), (1095778817, 0), (83960320, 0), (1102080, 0), (894452225, 0), (42000896, 0), (1364247040, 0), (266496, 0), (1162609152, 0), (805347840, 0), (894452226, 0), (73984, 0), (1360056834, 0), (24833, 0), (1095778818, 0), (1069313, 0), (8462848, 0), (803072, 0), (93360640, 0), (1347469825, 0), (626016770, 0), (1097986, 0), (620831232, 0), (1347437057, 0), (9191936, 0), (8413696, 0), (1162609153, 0), (93344256, 0), (1364230656, 0), (889201152, 0), (266497, 0), (1079005696, 0), (1102082, 0)]
  | 2 => [(57600, 0), (8446464, 0), (1077977600, 0), (58794496, 0), (25207296, 0), (1112293888, 0), (1347469826, 0), (805380608, 0), (42746368, 0), (827081217, 0), (889217536, 0), (823552, 0), (1085696, 0), (806109696, 0), (819456, 0), (1347437058, 0), (24832, 0), (805364224, 0), (827081218, 0), (1078010368, 0), (1102081, 0), (1069314, 0), (1094722048, 0), (1112277504, 0), (807168, 0), (807169, 0), (8448, 0), (545024, 0), (803073, 0), (790785, 0), (790784, 0), (1052928, 0), (786688, 0), (790786, 0), (1065217, 0), (1065218, 0), (266498, 0), (807170, 0), (803074, 0), (8449, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 48
  | 6 => 506
  | 7 => 377
  | 8 => 10
  | _ => 1
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [49997714423810, 13771834327040, 57221489819650, 83939582345219, 46029447102465]
  | _ => []
def Sd1_0_cpT_L5 : Nat → List Nat
  | 0 => [1470854987792, 4571785658376, 4842799038498, 3091234816025, 3320434655242, 4218954973214, 4768796835873, 617420095492, 1838382776342, 2590807752707, 2902022094851, 3458446458896, 1711912058899, 114258083845, 2284292472844, 3532466814977, 5831201062913, 1035493769232, 3426557886472, 4674732228609, 2606529314817, 3610139688966, 563624411147, 1177331236882, 2011863908353, 2870813589508, 356676075521, 3174492405773, 5031014367268, 3401721511964, 1458009079825, 1645051904021, 1953759100950, 24773722115, 413729751048, 998190546961, 5142346465302, 5757290348560, 168591294470, 478211145737, 5414861275153, 3326979538944, 5693810212888, 600451842060, 642864971789, 1503351472148, 2095919530006, 5389428457509, 1177206521862, 2137514311684, 327900987399, 3303896973338, 4759819845634, 2750467276810, 3875927490561, 829548789776, 2567271677968, 763518320655, 1134709178372, 3381792800795, 3687224442883, 2682586988557, 3614573199388, 531884802058]
  | 1 => [4697127387168, 52118552580, 5462742269985, 2838943825925, 2518762913794, 3268061691927, 3421538811933, 4628294336540, 1194383966212, 4586252206105, 2770351423512, 3862478585869, 698872692750, 5442515566625, 1086198644738, 2062856290327, 3719547650071, 4329440673823, 4860370550819, 5161427009536, 1605010063361, 3415837835265, 3767468949534, 3794598297622, 5683472105497, 4269879656476, 5741338492929, 1087849758736, 1260426035219, 1286851330052]
  | _ => []
def Sd1_0_cpT_L6_g0 : Nat → List Nat
  | 0 => [10975903766, 318974132248, 331505467433, 493817692241, 114652151871, 191031935068, 245380415510, 503704846454, 545223147542, 132549509215, 348588408973, 354970697750, 535057989663, 154634485782, 169555918881, 505583894582, 183032086543, 327385677912, 137573629985, 41346531403, 24311824406, 97511014490, 110403518508, 513136394262, 23061266489, 76593102918, 125526474789, 512389414934, 200154546203, 205017645078, 485668814879, 468236304406, 65089175609, 76276236364, 165942460462, 395890720796, 450577694786, 455146209308, 83990872092, 473632407644, 210378096668, 226669887521, 370656477197, 51063160890, 222084923407, 26627080207, 138739777571, 363524194336, 373171159053, 94777245724, 512374865928, 197354782811, 323432677404, 487235059758, 20368457783, 117463318561, 537775833116, 62776016982, 258946695190, 429211779180, 67026812991, 82235424775, 87831740492, 194771222643]
  | 1 => [224723140636, 292358979612, 299893260318, 181143142405, 254434803740, 363666472982, 415137398801, 35876438038, 99318366302, 63893471236, 94768922646, 315609579542, 484723785769, 486065766453, 41473671190, 53890908182, 89812238429, 492125093910, 118219014147, 390364463108, 452016537624, 55381000243, 328644821023, 263119372310, 353725120603, 87585456220, 145203789846, 376545738810, 172901072899, 180525334580, 317700112480, 247765205000, 198322159657, 269062701094, 431536996385, 28799402012, 257479606294, 436985593889, 291488202883, 194756149276, 230737510413, 350789828681, 253232218188, 200389951521, 434070224918, 126283415580, 263104823329, 34448015375, 348624519200, 364427345942, 417137164319, 418809053189, 184211996784, 317048422444, 86111617101, 456760230008, 462619344969, 545428471898, 169835823212, 367983788174, 286814502929, 152052170828, 166428278797, 499016400959]
  | 2 => [235453743230, 328420622362, 445577297944, 50143035435, 93823565846, 426843373606, 494762000406, 364626378838, 277595357206, 400677208086, 28227272768, 33648279620, 95386075210, 322198175757, 536813699100, 22981902392, 2570387478, 86765469718, 307776716891, 117194555416, 129393623142, 315616395292, 168437743638, 314469122081, 435668713518, 64513376278, 379965997089, 215855071265, 347373699094, 188264480796, 291865690225, 284347203665, 301073170456, 324764434531, 357231362104, 26863992895, 59037188180, 157617815606, 410697924630, 506493927481, 221365731433, 102446792728, 121176260621, 547498229806, 168599617551, 176342892591, 115157303318, 360120516623, 10449190961, 119140778017, 513300430870, 413211688982, 273394827292, 352314916990, 472104960075, 74981376015, 210684739607, 15218180147, 161033682976, 233005776961, 496606511132, 143526133857, 491023564822, 510013734995]
  | 3 => [262764036204, 480324354121, 183918198817, 230597984271, 541740564502, 138786897990, 115356336161, 249467830353, 72082784308, 372794327174, 119591403525, 59853635616, 78755594249, 83236814863, 277743337500, 332716245129, 119145168954, 415179866117, 418967191696, 336967041116, 427470356586, 468048412680, 126154309663, 273230987286, 45948797005, 312758501411, 51803127888, 107961319511, 370962006038, 436841873436, 471756963868, 536335745046, 37467717679, 375245570117, 528928800796, 157773463580, 232464515181, 506861191190, 276850212877, 333289357327, 404524433451, 337081925654, 503826350114, 64620920860, 265352970268, 454616809475, 120349261852, 225310474313, 291875192878, 533883781204, 24974262303, 274661376019, 212296663062, 344117346335, 481565737028, 304121053206, 519245987962, 194047901743, 453940019233, 469964161172, 459468177472, 37800247369, 108917096481, 220230516841]
  | 4 => [106906583073, 124933046354, 204334235681, 250710786113, 266308223004, 509340549270, 524501581845, 317068542008, 395069161481, 24394137660, 40718696522, 468946976782, 9696772143, 350357815324, 467519012875, 122333298710, 209703927841, 225579237426, 459650564118, 513669922854, 45363888137, 213238022159, 218778370139, 64739016726, 138507911207, 146293325852, 237210435698, 388103143446, 479330959391, 269900906511, 296590245921, 310189359150, 330607886343, 410217218128, 469850914899, 403108266084, 214426255480, 396052791356, 268435390497, 329744711704, 408419762239, 171485560902, 507771093024, 113091543111, 191785467937, 202201694245, 306564235286, 321217560649, 14340784161, 535174512728, 223354028084, 431775809651, 151206166537, 335002599497, 17984782389, 188651798556, 296804221020, 541780279311, 211922518024, 20672806945, 21294940193, 111813263397, 171329650797, 67798499415]
  | 5 => [101087772700, 489299050556, 60817735717, 65903263759, 142648606742, 271339749398, 446521081884, 210380521494, 380141568028, 504964317206, 248083447874, 363607621654, 472891719711, 531565903945, 89354272825, 421055102997, 262640631816, 301390626831, 30167400469, 164458594386, 254478123045, 272553410581, 312038457435, 270564851798, 423867318294, 342569058345, 385296564257, 167166148715, 462905212950, 91749875727, 72776220685, 153530204264, 177043144737, 435735101571, 259751149601, 300124995606, 389850333217, 528542990461, 448840531996, 488870051862, 348312895495, 148412760079, 224165167116, 419881484334, 46720483336, 48726147119, 524544639086, 462482309153, 312082432061, 145430609995, 176755572847, 105389031489, 312466931759, 383224709258, 327241695254, 435720552491, 469612101645, 419870605430, 101865881684, 440394776604, 67087958049, 116623212567, 197251039260, 223691079775]
  | 6 => [369129816129, 379501805705, 522022027380, 367503015958, 412521267228, 13224509466, 32370196546, 327709753403, 110132527156, 173033324557, 317316661281, 10043785264, 32974700611, 139871977505, 403257622561, 73827352598, 235908694077, 424649949329, 52120584273, 104343142495, 525031899199, 416986169366, 422584254511, 445314891791, 145847156796, 93299015687, 39908409377, 495284912150, 371497828374, 473581486226, 219078066209, 269460176901, 271409086486, 549324718113, 1919090705, 428119425097, 272183132197, 289665581186, 509185359894, 426161602582, 535682023451, 547361194017, 176205856783, 527889924143, 241175166993, 452261183529, 61573890081, 381761683483, 266815471649, 502676848655, 522431234092, 169174302742, 232868741128, 258863595544, 263320371322, 372869038095, 7464484872, 14638972948, 78372274179, 81496309782, 159465078835, 72961359960, 442532888709, 287773032545]
  | 7 => [374981984271, 199489290304, 236529713174, 276681850913, 281003819084, 291373252645, 531627638806, 79183675451, 163251224667, 240517447737, 539445428271, 163997810718, 210160189447, 545412677675, 153987579937, 376175394880, 106207051798, 546382610454, 118802677836, 477640261648, 4150329353, 159572361220, 64879132687, 147558826087, 3614900264, 400533880892, 429197164572, 512792854676, 246014869526, 300713050245, 432046997580, 508475605014, 403251789857, 240304717857, 259922067464, 508903555094, 343061889162, 319557730307, 323826745359, 482606841872, 202991140871, 84547993628, 464355000353, 139971723356, 307672973340, 355218227228, 137359065116, 199358545942, 9106096150, 465527177284, 197766217844, 226779725947, 280803016767, 466731925511, 458103980048, 540505079945, 193262846031, 437106376850, 113271439393, 262434390044, 406804758561, 440488886294, 260273537152, 399554445319]
  | _ => []
def Sd1_0_cpT_L6_g1 : Nat → List Nat
  | 0 => [487825866785, 544543801407, 162173157476, 76975767560, 63763382340, 277788622870, 336680714268, 159669092363, 216463310876, 11456020530, 153705775126, 461315440696, 477366321215, 6163791896, 199452983343, 298708828236, 153943670831, 396812550177, 518939344912, 169885106198, 188805283872, 532426981409, 64543850499, 87439310940, 188633055254, 51443007567, 482450210835, 485261967428, 514396717089, 379051507747, 538955612163, 10652024865, 223157551226, 234025779261, 494417936481, 126861377573, 330470850582, 77841891418, 98880454678, 202335912055, 270112587804, 541924851725, 42096394273, 215197483088, 233325789309, 344658280470, 317898948684, 390602162213, 35245326407, 358673154168, 459135189024, 117491892255, 153925910559, 310984572956, 404772552769, 524787581008, 323424682021, 425114992664, 43694948428, 57316933665, 99177988150, 240269262861, 311649894522, 23603249193]
  | 1 => [193043234844, 463327854625, 477225549857, 344729518219, 212045398103, 503631642657, 263727349775, 119528685583, 354102083606, 8928559150, 36365860936, 60941008981, 74867605537, 386768699414, 296107966471, 543363694681, 4925227051, 203321966705, 522445783073, 35404382229, 386973761631, 254341087293, 112311468129, 159509118979, 461519454219, 206510293024, 373919842367, 368620863516, 16071000116, 145782538257, 176384376942, 311360749575, 335027044385, 127408603193, 122010337380, 184627167265, 212197376033, 291355492380, 255589417008, 28118679574, 69400199201, 135356481569, 212615888929, 1127022631, 67447685142, 24121180219, 155502510174, 87147675670, 305210654753, 210229526550, 329698508831, 452103438360, 370799280131, 496035954703, 548206739489, 177051402262, 196410802198, 225700413462, 239172059220, 446764875809, 105874260046, 407813161051, 171630919711, 250827374613]
  | 2 => [121073958945, 525759348826, 149062680678, 162248065046, 233714286600, 546402730012, 153387073612, 181865414678, 219978203173, 41308258345, 66672590864, 550743244892, 267378032667, 488719056918, 555151654940, 252714811420, 257229193231, 183733256239, 417127858252, 98185314337, 386942369861, 545069400158, 20237058067, 190821040150, 495883059222, 535712104470, 545055703068, 542346772606, 166840762390, 6319374380, 502189457441, 21442330661, 60498378774, 170396549153, 406561161359, 452746412106, 509951475863, 542144331809, 492688375835, 527245181004, 11883905052, 162552741910, 204689113110, 322692907030, 66388361249, 432241836070, 551096877078, 278192980076, 247901585529, 280866783290, 438636249232, 202180722710, 340535869572, 351061737519, 119156965437, 104212267030, 153649872918, 267352801283, 427783356437, 329484468252, 509034364950, 541238755345, 109302382625, 126719819877]
  | 3 => [257891696713, 192876511260, 407724621889, 146634244118, 215426596912, 127347589166, 189623304213, 336249815043, 61188538400, 232678621199, 304029040662, 32423804961, 496127770652, 304758128668, 33478213663, 223710281737, 469561638983, 255275434012, 518235095131, 244099907617, 324929323040, 439554080796, 487308787850, 10047782936, 376790188089, 435725926433, 69332893718, 191661408370, 452857167900, 93844471845, 237464911918, 257751842848, 503206117402, 301466320951, 331316396054, 542084038673, 137967894541, 276384382998, 294410846258, 368904896545, 26309165087, 85199945756, 304788537422, 342770581550, 454567395361, 465108992023, 290049949727, 482556117025, 353666531361, 529089495062, 317557506070, 469359788069, 28278128705, 188668248145, 417977794573, 540352315424, 159727288361, 222872469535, 266556014625, 124144975905, 32161726486, 56101371986, 159998738465, 345575063692]
  | 4 => [433114841116, 3065053199, 94428528649, 345859489852, 515139240017, 273805082657, 28365094945, 354326085678, 367404449914, 122085310556, 546616967301, 487457816673, 33880539205, 361263267862, 43017306134, 255186632726, 300373049476, 419935092768, 109911212128, 333667631177, 4510646314, 23520215068, 183267754043, 249000558625, 550580715540, 153788874833, 264059224180, 505472942111, 114162008085, 187781546097, 46770814998, 67204743192, 554769776673, 217274253345, 271884746799, 511496224801, 505326731271, 215263739937, 374773514268, 380806627361, 480259866705, 23466213434, 121525698564, 375150280745, 154305364000, 200027013237, 451932323932, 528611082257, 328547631119, 512483590174, 25196298302, 106240081953, 114360353, 18140823606, 349937205306, 533399863329, 132756799521, 519726563374, 148571226159, 482548383753, 516734386179, 223936550, 31514755105, 126843944984]
  | 5 => [294900400136, 546147860513, 318061084705, 358683967521, 491216568400, 517028446239, 393116188761, 217782943856, 307072663576, 414688411661, 34702753862, 38385090588, 205234110529, 523965628438, 323008004231, 282000752724, 116617707553, 297346924623, 418546516014, 47391178799, 119425990687, 400828137494, 63332614166, 116196966433, 155072659561, 393642967062, 443088699414, 335231844409, 491634688114, 104054063169, 236359057485, 215441145864, 300142624801, 309164113980, 329986474071, 453554405389, 429196967973, 67145564173, 60754821135, 502066643008, 116975534179, 226233942054, 45461012484, 125880238087, 84993245212, 52643758147, 250121158734, 411761573984, 497724358664, 7277707309, 57823133779, 121226330185, 217325437049, 4356112425, 255186174079, 452830494784, 100667162646, 306501255302, 486794461206, 508383264796, 153879248972, 203692113983, 237855703073, 552106262569]
  | 6 => [45630357537, 174260420623, 131717267469, 231131185185, 369283039248, 178479038527, 281712328726, 403235930129, 517689311254, 327046660232, 73999187989, 319991185472, 459143381139, 131947495446, 424635990047, 450926215209, 298891935794, 537602555926, 144372924438, 462844985377, 402314625046, 337956175940, 227204530300, 437533278242, 100925571099, 114925830242, 201854419062, 222184800278, 288394182772, 332522323976, 484215160865, 46737981518, 278397452417, 426149740566, 375246815263, 49750474789, 252796600377, 298087940129, 476571566083, 154613710919, 20318781462, 238064762945, 352953368665, 127495700485, 503961616399, 24537399357, 274245222415, 478589419532, 544077709355, 203560452153, 302836219911, 403686948896, 495308636207, 158631592042, 245125218350, 511250071574, 60531212343, 213010677788, 402653904910, 61186834486, 427353833494, 216010260485, 425673818145, 380648095807]
  | 7 => [386843607068, 15688269852, 379011334160, 418196750367, 551971520577, 151210885136, 359673495600, 430294958096, 444681814030, 519175798905, 77776617561, 376904745028, 433679958102, 440408408192, 52694679585, 70721142841, 105211101223, 199460061199, 440245420065, 68243161110, 201656172551, 210524438561, 344957386802, 455722664012, 528696999964, 81219223599, 364556779572, 189513793558, 433567629320, 527764815887, 256122945549, 414949113889, 368807575583, 81063510089, 350019977277, 83252281435, 472854167695, 505836404885, 384557449244, 104768667669, 314717765724, 182873358410, 97125072899, 256042598424, 525110018076, 161064157217, 365482737779, 331650957443, 226706456613, 544215007260]
  | _ => []
def Sd1_0_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L6_g0 (c % 8)
  | 1 => Sd1_0_cpT_L6_g1 (c % 8)
  | _ => []
def Sd1_0_cpT_L7_g0 : Nat → List Nat
  | 0 => [118054453387, 300756762763, 595866026011, 347836448876, 603074592848, 670484136095, 291189751836, 306275811350, 376903630915, 472464883745, 503669588001, 649045868559, 71018021008, 102781812842, 442697056271, 239203057792, 119189340300, 301891649676, 575136923681, 359786152026, 597756084352, 406460760092, 680185102426, 656119693418, 359472038032, 117078163608, 314481836054, 311524917263, 56040554648, 197788827792, 331523031062, 605755408399, 270235533440, 402261409819, 502541254689, 371210256532, 498782175265, 566106259615, 314279198735, 345246662678, 149265711246, 209197924480, 331968020622, 421419417605, 486556958810, 85274263619, 228855185430, 602053279846, 209057284178, 250847101090, 418288762913, 110518141085, 680257126408, 108979683380, 127851298914, 398029815898, 383159959650, 598243410026, 156687335530, 293108580480, 281841631265, 418454896673, 439981244459, 443612463210]
  | 1 => [582382649366, 67597697090, 141817675915, 580033708160, 105944449033, 229107105898, 345693093921, 411809415274, 80780066955, 142834663439, 199725154332, 560085401622, 663677108326, 509930766434, 93998940193, 142952562828, 295992033295, 533160853521, 232431091839, 472642224195, 655344533571, 714671063090, 61446881364, 120080433234, 456166932507, 666970947742, 4515823631, 81914953868, 382767071265, 468020363354, 396251496491, 743092060187, 417099153572, 620125814808, 250029932577, 425534488598, 73396584576, 328665726991, 567015833622, 680038891525, 716719259681, 741831409677, 78237270044, 173028933774, 167574175759, 471513890896, 625816502374, 654216200272, 669069606925, 429755858977, 111991324814, 47010021528, 437539307535, 564778893414, 81391124485, 424902524950, 143454240895, 131908501537, 168709062678, 200167391360, 406140878870, 649229762672, 32603570204, 202646880299]
  | 2 => [516405329942, 564232913024, 615003455512, 328122302628, 53151137816, 740703076385, 243944914987, 252870328426, 387427532890, 570129842266, 25041698849, 591062040581, 191832719466, 340263501848, 133166203040, 314665730128, 497368039504, 61751296024, 483108192327, 496405446723, 198785433622, 71749533835, 295291060330, 435367837763, 86824124571, 115568476182, 497165402210, 417027850264, 283883077660, 244926775311, 349763862687, 72884420748, 143861940332, 539381923864, 691613663260, 96377503766, 256552402987, 428977553510, 556118048806, 3647471631, 172791889953, 316920823841, 495277113424, 692539293780, 106498686981, 116223443102, 607585632284, 278626828310, 543477530667, 238249377825, 434239504464, 44081676326, 680051081374, 666907115574, 721417797641, 429785103, 484371791894, 527564275783, 672992985200, 726535503894, 60886286345, 589973028886, 102960791694, 287616794749]
  | 3 => [611955376240, 726394273807, 6610550817, 376816795676, 430371700764, 555748360294, 50980782186, 56031379562, 638544642057, 4699717760, 187402027136, 278248685573, 382533763096, 743130398742, 411190755418, 338428952656, 350153146458, 299566497859, 414090395670, 277391343696, 521033613334, 68947411052, 182802186346, 286488461336, 533624782853, 577930264630, 654907473944, 167758069787, 194631368728, 350460379163, 130876833882, 171899289633, 249140215813, 319210258437, 614712541206, 700287942684, 698749485078, 300960645148, 426337304643, 43144445961, 148837629957, 189271834629, 298438164560, 666857177240, 258081554522, 347833892992, 451958472737, 694257975320, 336632086672, 355983491200, 202402103404, 364185452566, 476154036336, 155576696854, 158965760142, 619961647119, 129640300568, 625400217690, 92321218708, 663595450390, 679646986393, 425208971344, 621035061414, 363982815254]
  | 4 => [28462940288, 147709296697, 214351806554, 387075538972, 516128309409, 79012298774, 276989280280, 421205442593, 621096534038, 364479185002, 95045156931, 141590003792, 585042493473, 669285679164, 680781873262, 59860779013, 217251119244, 281455362146, 537409814552, 602924843120, 691596689547, 539929018385, 322547417121, 325425168448, 518467616796, 182218457093, 655983116450, 191521292315, 341122613338, 692731576460, 100521803791, 515654156445, 648774025314, 63622938706, 94976540685, 720189063190, 130483683355, 268360810576, 252595470426, 20747190362, 120141119512, 237725614178, 710858244252, 58732445753, 427151458465, 540867821733, 580052385825, 653927186465, 321419083809, 689838096417, 54219440150, 258579890335, 471022108700, 181090123804, 383080857628, 549509136412, 580308828220, 150845849643, 123543158806, 236448317504, 542002708629, 544552910876, 722807947406, 284022276129]
  | 5 => [508649340952, 568489803785, 499134955528, 358805995548, 651521097752, 372794195995, 408060231702, 185853280408, 197691375631, 164068393121, 231392477343, 376600920203, 366189674520, 745574826128, 237332725793, 322586017882, 726572662817, 44120997986, 291620126753, 339010650240, 562645893125, 622290141212, 9010872329, 428119097368, 164570923041, 451890970789, 426676060182, 572079079590, 614896435306, 714577608737, 72809709712, 74652713050, 40219312143, 361577840730, 453025857685, 715712495649, 281508184224, 461543899294, 464225697951, 210592792715, 198447071249, 651920474162, 79001419866, 508880421004, 121453150235, 138138812440, 666746224668, 715931386000, 211727679628, 364916965391, 483102228646, 98026520674, 744757657628, 437038284809, 515998744604, 745788866593, 135459831830, 243125780485, 293653970972, 148911226908, 377386631183, 384951648354, 232302051356, 282694582427]
  | 6 => [327272956006, 486877954057, 583370080340, 614426148891, 3650551914, 379941683224, 509038231650, 658717212705, 508251078684, 545634320543, 672201638032, 41598910492, 143265890313, 241804050574, 268134645765, 384984481807, 416370262155, 562943623218, 626636226593, 638659657834, 694591619174, 8727756925, 370287116316, 577622048874, 47049998369, 270058782753, 714043293824, 283543208038, 523968380950, 17663262742, 268471304225, 738672640043, 484327096469, 182326394982, 115141247033, 197861900355, 75188273280, 321645445226, 356917182624, 463552381081, 478597021840, 7599423512, 376018436120, 664135663670, 179157794821, 574510333980, 737479098425, 565180563523, 529175806036, 440277663777, 664416157718, 89938591846, 140647727137, 591105228928, 154132152387, 429871005734, 598145433605, 196733567056, 565152579736, 566292250708, 714761502763, 5123604504, 474083426412, 686819049540]
  | 7 => [718309949568, 704028868733, 106061299840, 306704220175, 536508235798, 657649565724, 374449438832, 441820708970, 602402586722, 219170275352, 474682425377, 564052230224, 578241953920, 721264050258, 400757948569, 139519393825, 507938406433, 548960862241, 648502247481, 729350602804, 153003819088, 521422831768, 4851826710, 112647209050, 354883862561, 460241305624, 532502544528, 741768102000, 39885406288, 401892835438, 674580201600, 317235265544, 568591515754, 589892092043, 618255417372, 712593899553, 330719690864, 497457234068, 610204057628, 705012760704, 741300305947, 67537076233, 291091841074, 348689596444, 349982621854, 143844114534, 427513086012, 479965872218, 528884891764, 547180707868, 566494298145, 3551526934, 407204069456, 430769242214, 682125295640, 591026978956, 611629334533, 487502905349, 24123015266, 162893201430, 531312214031, 104747434012, 303393144856, 327818215576]
  | _ => []
def Sd1_0_cpT_L7_g1 : Nat → List Nat
  | 0 => [431969206428, 532677918753, 74842374177, 546162344075, 738524725291, 367132672009, 590571438196, 684469583887, 121720537093, 480975585408, 677487116331, 309347483672, 340609073167, 57823068266, 137115074672, 533812805665, 554775347367, 34536488984, 547297230988, 202114990130, 610501001244, 621103349902, 14433058883, 338536235068, 396689801244, 174296006678, 464801628182, 525277134872, 187693858900, 601222873110, 301358186563, 511810600998, 584743649313, 6045040662, 328881668146, 71553384587, 275121045537, 573740023914, 556051726351, 727908614168, 246602203164, 352557727883, 412950986780, 553605660820, 563889176609, 221548838927, 479664668700, 501594587252, 577373601934, 97238057088, 258582773784, 700944744554, 13304725584, 35738157071, 381723738264, 557186613270, 353692614796, 529736073378, 59276001433, 292664836129, 300229853264, 505199591457, 661083848737, 668648865944]
  | 1 => [188023046152, 534881108096, 30845698063, 367317286980, 641937309711, 173272334478, 191020597360, 620187091084, 128024772625, 60410888302, 477945725040, 541685776427, 591978102926, 260296409115, 606892720152, 396757499919, 657214996586, 93130981409, 598497558556, 415334989987, 313030606881, 322816507937, 587262984207, 383768985742, 100485431329, 216143495258, 246288351247, 176175710232, 406463250571, 505064718351, 570278150166, 94265868321, 135816675361, 143381692496, 186231947292, 209839128581, 575190138913, 668456583211, 693388378251, 704911048761, 90487259292, 247423238166, 390956908707, 528127623326, 570438254607, 670131028076, 543274827800, 684477579423, 250627948549, 407598137484, 597369225240, 341597487188, 162921381897, 667104378902, 694523265164, 244093681808, 426795991184, 463610380394, 524495093862, 219305672728, 600354521121, 91962277910, 124342239265, 532861812826]
  | 2 => [715564122202, 34707079190, 170475978785, 208710795288, 460703662095, 577129807896, 707145498691, 38137561190, 150741647365, 170328653862, 277499609103, 594893406232, 119005380630, 437674508430, 386426667032, 301980057763, 724599636110, 239550136335, 413863772285, 129511915679, 143816851499, 161651097605, 466055462945, 595514818593, 340746108950, 204183633942, 729289195553, 124624437281, 271821242377, 289296220268, 742773620816, 605367173135, 706017165392, 661044396037, 51862634529, 357341003798, 556235620450, 738937929826, 149081751585, 188022652933, 30203183119, 79299739676, 447718752284, 517515903082, 601869320225, 13480493078, 150981967910, 598429073423, 60681879595, 287403212884, 427384438928, 412735438872, 653923975173, 152030085153, 304649797665, 51872923663, 150216638497, 257015611420, 603004207137, 160307544088, 267856904336, 340116111466, 621930807386, 210920538271]
  | 3 => [476537356416, 206819295376, 294843318305, 228923146262, 549169004624, 556625035354, 446590418968, 450461564980, 667907391515, 702536744982, 218160496655, 495587426394, 93314875544, 276017184920, 213371387971, 328649080940, 599747788822, 707434774634, 472458264589, 230058033174, 246472245376, 255887278104, 409079578690, 429174554752, 624306290712, 633080578081, 718135951375, 391073890326, 296386363498, 639595708443, 85314044016, 432807608448, 34486878217, 470821306401, 473593151501, 394574495749, 362504060961, 77380124677, 163444752389, 289742258209, 365185597538, 579998842978, 471329931297, 260134404118, 518961234018, 675836330074, 85211742362, 442899628054]
  | _ => []
def Sd1_0_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L7_g0 (c % 8)
  | 1 => Sd1_0_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_0_cpT_L8 : Nat → List Nat
  | 0 => [7091031638025, 16045004554249, 24338125750281, 175764668425, 1888388841477, 10925294223369, 28108172034072, 5442420211721, 15234302935064, 26291023970313, 2295413604361, 10992841981961, 20938945265673, 5242815971333, 15704553685001, 10474790322200, 18346122346505, 17450248634377]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 4 => Sd1_0_cpT_L4
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | 7 => Sd1_0_cpT_L7
  | 8 => Sd1_0_cpT_L8
  | _ => fun _ => []
def Sd1_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 4, 5]
  | _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 7, 12, 13, 17, 18, 18, 20, 20, 22, 26, 29, 30, 32, 33, 35, 35, 37, 38, 38, 41, 41, 41, 43, 45, 48, 49, 50, 50, 53, 55, 57, 57, 61, 63, 64, 65, 67, 68, 72, 74, 76, 78, 84, 85, 89, 91, 94]
  | _ => []
def Sd1_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 4, 9, 13, 14, 14, 16, 18, 19, 20, 24, 28, 29, 31, 31, 32, 36, 38, 40, 42, 43, 44, 45, 49, 51, 54, 57, 58, 58, 59, 60, 67, 71, 73, 74, 78, 80, 82, 82, 85, 87, 89, 92, 95, 96, 96, 97, 99, 102, 103, 105, 106, 107, 109, 111, 111, 116, 118, 121, 122, 124, 124, 125, 126]
  | 1 => [128, 131, 134, 135, 136, 137, 138, 143, 143, 144, 146, 147, 150, 153, 155, 157, 159, 163, 168, 169, 172, 174, 176, 179, 180, 183, 185, 189, 189, 189, 192, 194, 197, 198, 200, 202, 203, 203, 206, 208, 210, 211, 211, 214, 216, 218, 218, 224, 227, 230, 232, 233, 235, 238, 242, 244, 247, 249, 252, 253, 255, 256, 258, 258]
  | 2 => [260, 262, 263, 263, 265, 268, 270, 271, 276, 279, 280, 281, 281, 281, 285, 287, 289, 291, 291, 291, 292, 294, 297, 299, 304, 306, 306, 308, 310, 312, 314, 314, 315, 319, 320, 320, 322, 327, 330, 331, 334, 335, 336, 338, 343, 345, 347, 349, 350, 354, 358, 359, 360, 361, 364, 367, 368, 368, 369, 369, 371, 374, 377, 378]
  | 3 => [378, 378, 380, 387, 389, 392, 395, 399, 402, 405, 408, 409, 410, 412, 414, 418, 420, 423, 426, 428, 430, 431, 431, 432, 435, 437, 440, 445, 447, 447, 449, 449, 455, 455, 459, 460, 462, 464, 466, 468, 470, 472, 476, 480, 481, 481, 482, 484, 485, 488, 489, 491, 491, 494, 496, 498, 502, 504, 505, 506, 509, 510, 514, 515]
  | 4 => [516, 519, 521, 523, 525, 528, 531, 534, 537, 539, 541, 543, 543, 547, 549, 552, 554, 557, 557, 558, 560, 562, 563, 564, 567, 568, 570, 570, 571, 575, 577, 577, 579, 580, 582, 583, 585, 590, 592, 595, 597, 597, 598, 601, 603, 603, 604, 606, 609, 610, 614, 615, 619, 621, 623, 625, 627, 628, 631, 636, 638, 639, 640, 641]
  | 5 => [642, 646, 649, 651, 652, 653, 655, 657, 659, 659, 662, 662, 665, 667, 668, 668, 669, 671, 673, 678, 679, 680, 683, 684, 687, 688, 688, 688, 688, 688, 691, 694, 695, 695, 699, 702, 705, 707, 709, 709, 712, 715, 717, 718, 721, 722, 723, 726, 727, 728, 730, 732, 733, 737, 740, 743, 744, 744, 745, 745, 745, 745, 749, 750]
  | 6 => [752, 752, 754, 756, 756, 760, 762, 763, 764, 769, 773, 774, 774, 777, 778, 779, 780, 782, 786, 788, 790, 793, 796, 798, 801, 804, 805, 809, 812, 816, 816, 818, 820, 824, 826, 829, 834, 838, 839, 842, 843, 846, 847, 848, 849, 851, 854, 858, 858, 859, 859, 861, 863, 868, 869, 870, 872, 874, 876, 877, 881, 885, 888, 892]
  | 7 => [896, 896, 898, 898, 901, 902, 905, 905, 905, 906, 909, 912, 914, 916, 917, 918, 920, 920, 922, 927, 930, 931, 935, 936, 938, 939, 941, 945, 946, 946, 948, 949, 952, 955, 957, 959, 961, 965, 970, 974, 979, 983, 985, 987, 987, 990, 992, 993, 995, 998, 999, 1001, 1002, 1002, 1005, 1007, 1008, 1008, 1010]
  | _ => []
def Sd1_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 6, 6, 7, 12, 15, 16, 19, 19, 21, 21, 23, 24, 25, 27, 27, 28, 32, 35, 38, 40, 45, 48, 50, 51, 53, 56, 58, 58, 59, 60, 60, 65, 68, 69, 72, 77, 77, 77, 78, 82, 86, 90, 92, 94, 96, 97, 98, 98, 100, 103, 105, 106, 107, 108, 113, 114, 115, 118, 120, 121, 121, 126]
  | 1 => [131, 131, 132, 134, 134, 136, 138, 140, 142, 145, 146, 148, 148, 149, 152, 155, 156, 156, 157, 158, 159, 163, 164, 164, 167, 172, 175, 177, 179, 181, 183, 185, 187, 188, 190, 194, 198, 201, 206, 207, 207, 207, 209, 210, 211, 212, 212, 213, 213, 219, 222, 222, 224, 228, 229, 231, 232, 236, 237, 240, 240, 240, 242, 243]
  | 2 => [245, 248, 250, 251, 253, 255, 256, 261, 265, 266, 268, 271, 277, 278, 280, 281, 282, 282, 283, 286, 289, 292, 294, 294, 295, 299, 304, 304, 306, 309, 313, 314, 315, 319, 322, 323, 323, 325, 327, 329, 332, 334, 337, 342, 344, 346, 347, 350, 351, 352, 352, 353, 355, 355, 356, 357, 357, 359, 360, 360, 360, 362, 364, 366]
  | 3 => [368, 369, 371, 373, 376, 379, 382, 383, 387, 388, 389, 390, 392, 395, 396, 401, 405, 405, 406, 408, 411, 413, 416, 417, 418, 418, 418, 420, 420, 422, 424, 425, 427, 428, 431, 432, 433, 434, 435, 438, 441, 445, 445, 447, 447, 449, 450, 454, 457, 461, 462, 463, 463, 468, 470, 475, 476, 476, 479, 479, 484, 489, 493, 498]
  | 4 => [499, 499, 503, 505, 505, 505, 506, 509, 514, 516, 517, 520, 522, 523, 525, 529, 531, 534, 537, 540, 542, 543, 544, 545, 547, 550, 552, 556, 556, 557, 561, 564, 567, 568, 570, 576, 578, 580, 581, 584, 585, 585, 589, 591, 593, 595, 596, 599, 600, 603, 603, 607, 611, 613, 616, 616, 622, 624, 626, 627, 628, 631, 635, 636]
  | 5 => [636, 637, 641, 646, 647, 647, 652, 653, 654, 654, 655, 657, 659, 664, 664, 665, 667, 671, 673, 674, 678, 680, 685, 688, 691, 691, 693, 695, 697, 699, 700, 701, 703, 705, 707, 710, 713, 714, 716, 718, 722, 723, 724, 731, 732, 734, 736, 736, 739, 740, 741, 742, 742, 746, 746, 747, 750, 752]
  | _ => []
def Sd1_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 3, 7, 10, 10, 13, 14, 15, 17, 18, 18]
  | _ => []
def Sd1_0_cbT : Nat → Nat → List Nat
  | 4 => Sd1_0_cbT_L4
  | 5 => Sd1_0_cbT_L5
  | 6 => Sd1_0_cbT_L6
  | 7 => Sd1_0_cbT_L7
  | 8 => Sd1_0_cbT_L8
  | _ => fun _ => []
def Sd1_0_cbAt (s b : Nat) : Nat := (Sd1_0_cbT s (b / 64)).getD (b % 64) 0
def Sd1_0_cpAt (s i : Nat) : Nat := (Sd1_0_cpT s (i / 64)).getD (i % 64) 0
def Sd1_0_cvAt (k : Nat) : Nat :=
  let e := (Sd1_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d17_0 roots_d17_0 8 s ws hint
  | 1 => checkCutEntry dom_d5_0 roots_d5_0 7 s ws hint
  | 2 => checkCutEntry dom_d3_0 roots_d3_0 7 s ws hint
  | 3 => checkCutEntry dom_d7_2 roots_d7_2 5 s ws hint
  | 4 => checkCutEntry dom_d13_4 roots_d13_4 5 s ws hint
  | 5 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 6 => checkCutEntry dom_d15_4 roots_d15_4 4 s ws hint
  | 7 => checkCutEntry dom_d15_0 roots_d15_0 4 s ws hint
  | 8 => checkCutEntry dom_d33_32 roots_d33_32 6 s ws hint
  | 9 => checkCutEntry dom_d97_32 roots_d97_32 5 s ws hint
  | 10 => checkCutEntry dom_d11_2 roots_d11_2 5 s ws hint
  | 11 => checkCutEntry dom_d15_2 roots_d15_2 4 s ws hint
  | 12 => checkCutEntry dom_d81_0 roots_d81_0 5 s ws hint
  | _ => false
def Sd1_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd1_0_cpAt s) (fun k => Sd1_0_checkCutByIdx s ws (Sd1_0_cvAt k)) (h1 / Sd1_0_CM s) 12
    (Sd1_0_cbAt s (h1 % Sd1_0_CM s)) (Sd1_0_cbAt s (h1 % Sd1_0_CM s + 1))
def Sd1_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd1_0_cutHitH s (hk 0 ws) ws
theorem Sd1_0_cutHitH_sound {u ys} (h : Sd1_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := by
  unfold Sd1_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd1_0_checkCutByIdx u ys (Sd1_0_cvAt k) = true := hk1
  unfold Sd1_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_0 _ hc
  · contradiction
theorem Sd1_0_cutHit_sound {u ys} (h : Sd1_0_cutHit u ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := Sd1_0_cutHitH_sound h
def Sd1_0_symsG : List (List (Nat × Nat)) := []
theorem Sd1_0_symsG_ok : Sd1_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_0 == dom_d1_0) && (applyMoves ms Sd1_0_goalM == Sd1_0_goalM)) = true := by decide +kernel
def Sd1_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
set_option maxRecDepth 100000 in
def Sd1_0_xsG : List Nat := [(4919131752989213764 * 18446744073709551616 + 4919131752989213764), (5787213827046133840 * 18446744073709551616 + 5787213827046133840)]
def Sd1_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd1_0_symsG cz (hk 0 cz)
def Sd1_0_oriC (zs : List Nat) : List Nat := capply dom_d1_0 Sd1_0_goalM (csel (ckeys Sd1_0_xsG Sd1_0_goalM zs) Sd1_0_netG) zs
def Sd1_0_ori (zs : List Nat) : List Nat := Sd1_0_oriP (Sd1_0_oriC zs)
theorem Sd1_0_ori_ok {u ys} (h : RunD dom_d1_0 Sd1_0_goalM u ys) : RunD dom_d1_0 Sd1_0_goalM u (Sd1_0_ori ys) :=
  pickMin_runD 0 (Sd1_0_oriC ys) (capply_runD (csel (ckeys Sd1_0_xsG Sd1_0_goalM ys) Sd1_0_netG) ys h) Sd1_0_symsG (Sd1_0_oriC ys) (hk 0 (Sd1_0_oriC ys)) Sd1_0_symsG_ok (capply_runD (csel (ckeys Sd1_0_xsG Sd1_0_goalM ys) Sd1_0_netG) ys h)
def Sd1_0_Z (s : Nat) := bar dom_d1_0 Sd1_0_goalM Sd1_0_pairsG Sd1_0_r1sG Sd1_0_r2sG Sd1_0_mpG Sd1_0_SD Sd1_0_SS Sd1_0_NN Sd1_0_htAt Sd1_0_idxH Sd1_0_ori 0 Sd1_0_pool6G Sd1_0_cutHitH s
theorem Sd1_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 0 i = true := by omega
theorem Sd1_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 1 i = true := by omega
theorem Sd1_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 2 i = true := by omega
theorem Sd1_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 3 i = true := by omega
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 4 i = true := by omega
theorem Sd1_0_z5_0 : span (Sd1_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_0_z5_1 : span (Sd1_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_0_z5_2 : span (Sd1_0_Z 5) 1 8 = true := by decide +kernel
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 9 → Sd1_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_0_z5_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd1_0_z5_1 i (by omega) (by omega) else span_ok Sd1_0_z5_2 i (by omega) (by omega)))
theorem Sd1_0_z6_0 : span (Sd1_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd1_0_z6_1 : span (Sd1_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd1_0_z6_2 : span (Sd1_0_Z 6) 4 8 = true := by decide +kernel
theorem Sd1_0_z6_3 : span (Sd1_0_Z 6) 4 12 = true := by decide +kernel
theorem Sd1_0_z6_4 : span (Sd1_0_Z 6) 4 16 = true := by decide +kernel
theorem Sd1_0_z6_5 : span (Sd1_0_Z 6) 4 20 = true := by decide +kernel
theorem Sd1_0_z6_6 : span (Sd1_0_Z 6) 4 24 = true := by decide +kernel
theorem Sd1_0_z6_7 : span (Sd1_0_Z 6) 4 28 = true := by decide +kernel
theorem Sd1_0_z6_8 : span (Sd1_0_Z 6) 4 32 = true := by decide +kernel
theorem Sd1_0_z6_9 : span (Sd1_0_Z 6) 4 36 = true := by decide +kernel
theorem Sd1_0_z6_10 : span (Sd1_0_Z 6) 4 40 = true := by decide +kernel
theorem Sd1_0_z6_11 : span (Sd1_0_Z 6) 4 44 = true := by decide +kernel
theorem Sd1_0_z6_12 : span (Sd1_0_Z 6) 4 48 = true := by decide +kernel
theorem Sd1_0_z6_13 : span (Sd1_0_Z 6) 4 52 = true := by decide +kernel
theorem Sd1_0_z6_14 : span (Sd1_0_Z 6) 4 56 = true := by decide +kernel
theorem Sd1_0_z6_15 : span (Sd1_0_Z 6) 4 60 = true := by decide +kernel
theorem Sd1_0_z6_16 : span (Sd1_0_Z 6) 4 64 = true := by decide +kernel
theorem Sd1_0_z6_17 : span (Sd1_0_Z 6) 4 68 = true := by decide +kernel
theorem Sd1_0_z6_18 : span (Sd1_0_Z 6) 1 72 = true := by decide +kernel
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 73 → Sd1_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 36 then (if h1 : i < 16 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_0_z6_0 i (by omega) (by omega) else span_ok Sd1_0_z6_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_0_z6_2 i (by omega) (by omega) else span_ok Sd1_0_z6_3 i (by omega) (by omega))) else (if h2 : i < 24 then (if h3 : i < 20 then span_ok Sd1_0_z6_4 i (by omega) (by omega) else span_ok Sd1_0_z6_5 i (by omega) (by omega)) else (if h3 : i < 28 then span_ok Sd1_0_z6_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok Sd1_0_z6_7 i (by omega) (by omega) else span_ok Sd1_0_z6_8 i (by omega) (by omega))))) else (if h1 : i < 56 then (if h2 : i < 44 then (if h3 : i < 40 then span_ok Sd1_0_z6_9 i (by omega) (by omega) else span_ok Sd1_0_z6_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok Sd1_0_z6_11 i (by omega) (by omega) else (if h4 : i < 52 then span_ok Sd1_0_z6_12 i (by omega) (by omega) else span_ok Sd1_0_z6_13 i (by omega) (by omega)))) else (if h2 : i < 64 then (if h3 : i < 60 then span_ok Sd1_0_z6_14 i (by omega) (by omega) else span_ok Sd1_0_z6_15 i (by omega) (by omega)) else (if h3 : i < 68 then span_ok Sd1_0_z6_16 i (by omega) (by omega) else (if h4 : i < 72 then span_ok Sd1_0_z6_17 i (by omega) (by omega) else span_ok Sd1_0_z6_18 i (by omega) (by omega))))))
theorem Sd1_0_z7_0 : span (Sd1_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd1_0_z7_1 : span (Sd1_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd1_0_z7_2 : span (Sd1_0_Z 7) 4 8 = true := by decide +kernel
theorem Sd1_0_z7_3 : span (Sd1_0_Z 7) 4 12 = true := by decide +kernel
theorem Sd1_0_z7_4 : span (Sd1_0_Z 7) 4 16 = true := by decide +kernel
theorem Sd1_0_z7_5 : span (Sd1_0_Z 7) 4 20 = true := by decide +kernel
theorem Sd1_0_z7_6 : span (Sd1_0_Z 7) 4 24 = true := by decide +kernel
theorem Sd1_0_z7_7 : span (Sd1_0_Z 7) 4 28 = true := by decide +kernel
theorem Sd1_0_z7_8 : span (Sd1_0_Z 7) 4 32 = true := by decide +kernel
theorem Sd1_0_z7_9 : span (Sd1_0_Z 7) 4 36 = true := by decide +kernel
theorem Sd1_0_z7_10 : span (Sd1_0_Z 7) 4 40 = true := by decide +kernel
theorem Sd1_0_z7_11 : span (Sd1_0_Z 7) 4 44 = true := by decide +kernel
theorem Sd1_0_z7_12 : span (Sd1_0_Z 7) 4 48 = true := by decide +kernel
theorem Sd1_0_z7_13 : span (Sd1_0_Z 7) 4 52 = true := by decide +kernel
theorem Sd1_0_z7_14 : span (Sd1_0_Z 7) 4 56 = true := by decide +kernel
theorem Sd1_0_z7_15 : span (Sd1_0_Z 7) 4 60 = true := by decide +kernel
theorem Sd1_0_z7_16 : span (Sd1_0_Z 7) 4 64 = true := by decide +kernel
theorem Sd1_0_z7_17 : span (Sd1_0_Z 7) 4 68 = true := by decide +kernel
theorem Sd1_0_z7_18 : span (Sd1_0_Z 7) 4 72 = true := by decide +kernel
theorem Sd1_0_z7_19 : span (Sd1_0_Z 7) 4 76 = true := by decide +kernel
theorem Sd1_0_z7_20 : span (Sd1_0_Z 7) 4 80 = true := by decide +kernel
theorem Sd1_0_z7_21 : span (Sd1_0_Z 7) 4 84 = true := by decide +kernel
theorem Sd1_0_z7_22 : span (Sd1_0_Z 7) 1 88 = true := by decide +kernel
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 89 → Sd1_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 44 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_0_z7_0 i (by omega) (by omega) else span_ok Sd1_0_z7_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_0_z7_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_0_z7_3 i (by omega) (by omega) else span_ok Sd1_0_z7_4 i (by omega) (by omega)))) else (if h2 : i < 32 then (if h3 : i < 24 then span_ok Sd1_0_z7_5 i (by omega) (by omega) else (if h4 : i < 28 then span_ok Sd1_0_z7_6 i (by omega) (by omega) else span_ok Sd1_0_z7_7 i (by omega) (by omega))) else (if h3 : i < 36 then span_ok Sd1_0_z7_8 i (by omega) (by omega) else (if h4 : i < 40 then span_ok Sd1_0_z7_9 i (by omega) (by omega) else span_ok Sd1_0_z7_10 i (by omega) (by omega))))) else (if h1 : i < 68 then (if h2 : i < 56 then (if h3 : i < 48 then span_ok Sd1_0_z7_11 i (by omega) (by omega) else (if h4 : i < 52 then span_ok Sd1_0_z7_12 i (by omega) (by omega) else span_ok Sd1_0_z7_13 i (by omega) (by omega))) else (if h3 : i < 60 then span_ok Sd1_0_z7_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok Sd1_0_z7_15 i (by omega) (by omega) else span_ok Sd1_0_z7_16 i (by omega) (by omega)))) else (if h2 : i < 80 then (if h3 : i < 72 then span_ok Sd1_0_z7_17 i (by omega) (by omega) else (if h4 : i < 76 then span_ok Sd1_0_z7_18 i (by omega) (by omega) else span_ok Sd1_0_z7_19 i (by omega) (by omega))) else (if h3 : i < 84 then span_ok Sd1_0_z7_20 i (by omega) (by omega) else (if h4 : i < 88 then span_ok Sd1_0_z7_21 i (by omega) (by omega) else span_ok Sd1_0_z7_22 i (by omega) (by omega))))))
theorem Sd1_0_z8_0 : span (Sd1_0_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_0_z8_1 : span (Sd1_0_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_0_z8_2 : span (Sd1_0_Z 8) 4 8 = true := by decide +kernel
theorem Sd1_0_z8_3 : span (Sd1_0_Z 8) 4 12 = true := by decide +kernel
theorem Sd1_0_z8_4 : span (Sd1_0_Z 8) 3 16 = true := by decide +kernel
theorem Sd1_0_z8 : ∀ i, 0 ≤ i → i < 19 → Sd1_0_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_0_z8_0 i (by omega) (by omega) else span_ok Sd1_0_z8_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_0_z8_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd1_0_z8_3 i (by omega) (by omega) else span_ok Sd1_0_z8_4 i (by omega) (by omega))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z9 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 9 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 9) 1 0 = true)
theorem Sd1_0_checked (s : Nat) (hs : s ≤ 9) : ∀ i < Sd1_0_NN s, Sd1_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd1_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z8 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z9 i (Nat.zero_le i) hi
def Sd1_0_RootG (s : Nat) : Bool :=
  scr dom_d1_0 Sd1_0_goalM s Sd1_0_pool6G Sd1_0_xsM || Sd1_0_cutHit s (Sd1_0_ori Sd1_0_xsM) || found Sd1_0_SS Sd1_0_NN Sd1_0_idx s (Sd1_0_ori Sd1_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_rootChecked : span Sd1_0_RootG 5 5 = true := by decide +kernel
theorem Sd1_0_proper_failG : ∀ zs ∈ Sd1_0_xsM.sublists, zs ≠ Sd1_0_xsM → unorientedCov Sd1_0_pairsG zs = false := by decide +kernel
theorem Sd1_0_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_d1_0 Sd1_0_goalM s Sd1_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_0_rootChecked s hmin (by omega)
  unfold Sd1_0_RootG at hr
  rw [scr_no Sd1_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_0_cutHit_sound hcut (Sd1_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_0_SD_eq (by decide +kernel) Sd1_0_ori_ok Sd1_0_cutHitH_sound Sd1_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_0_ori_ok h))
theorem Sd1_0_noCircuit : Lower dom_d1_0 roots_d1_0 goalT 10 :=
  noCircuit_gen (cap := 9) (pairs := Sd1_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_0_proper_failG Sd1_0_noRunFull
theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 10 := Sd1_0_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 36, 37)] (by decide +kernel) (by decide +kernel) low_d1_0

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 9]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112178__k11_aux

theorem PEqualNP.Outside.V_meta_112178__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938461710933916993386971136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938461710933916993386971136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112178__k11_aux.upper, PEqualNP.Outside.V_meta_112178__k11_aux.lower⟩
