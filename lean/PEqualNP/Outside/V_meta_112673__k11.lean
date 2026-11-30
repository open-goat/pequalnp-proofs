import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112673__k11_aux

def tabT : ℕ := 0xfffff8f8fa000000 * 2 ^ 64 + 0xcc00000000000000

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

def dom_d15_14 : Nat := (4611756388245323776 * 18446744073709551616 + 4611756388245323776)
set_option maxRecDepth 100000 in
def roots_d15_14 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_14_pairsG : List (Nat × Nat) := [(30, 62), (30, 94), (46, 62), (46, 110), (78, 94), (78, 110)]
set_option maxRecDepth 100000 in
def Sd15_14_r1sG : List Nat := [30, 30, 46, 46, 78, 78]
set_option maxRecDepth 100000 in
def Sd15_14_r2sG : List Nat := [62, 94, 62, 110, 94, 110]
def Sd15_14_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_14_pool6G : List Nat := []
def Sd15_14_xsM : List Nat := roots_d15_14.map (· &&& dom_d15_14)
def Sd15_14_goalM : Nat := goalT &&& dom_d15_14
def Sd15_14_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_14_dictT : Nat → List Nat
  | 0 => [(4611686019501129728 * 18446744073709551616 + 4611686019501129728), (4611756387171565568 * 18446744073709551616 + 4611756387171565568), (4611756388245323776 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_14_wireAt (i : Nat) : Nat := (Sd15_14_dictT (i / 64)).getD (i % 64) 0
def Sd15_14_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_14_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_14_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_14_stT_L2
  | 3 => Sd15_14_stT_L3
  | _ => fun _ => []
def Sd15_14_SS (s j : Nat) : List Nat := ((Sd15_14_stT s (j / 64)).getD (j % 64) []).map Sd15_14_wireAt
def Sd15_14_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_14_SS s j).map (fun w => (w, projBit Sd15_14_r1sG w, projBit Sd15_14_r2sG w))
theorem Sd15_14_SD_eq (s j : Nat) :
    Sd15_14_SD s j = (Sd15_14_SS s j).map (fun w => (w, projBit Sd15_14_r1sG w, projBit Sd15_14_r2sG w)) := rfl
def Sd15_14_htAt (s i : Nat) : Nat := hk 0 (Sd15_14_SS s i)
def Sd15_14_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_14_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_14_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_14_btT : Nat → Nat → List Nat
  | 2 => Sd15_14_btT_L2
  | 3 => Sd15_14_btT_L3
  | _ => fun _ => []
def Sd15_14_btAt (s b : Nat) : Nat := (Sd15_14_btT s (b / 64)).getD (b % 64) 0
def Sd15_14_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_14_htAt s) (Sd15_14_NN s) h1 4 (Sd15_14_btAt s (h1 % Sd15_14_BM s))
def Sd15_14_idx (s : Nat) (zs : List Nat) : Nat := Sd15_14_idxH s (hk 0 zs)
def Sd15_14_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_14_CM : Nat → Nat
  | _ => 1
def Sd15_14_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_14_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_14_cbAt (s b : Nat) : Nat := (Sd15_14_cbT s (b / 64)).getD (b % 64) 0
def Sd15_14_cpAt (s i : Nat) : Nat := (Sd15_14_cpT s (i / 64)).getD (i % 64) 0
def Sd15_14_cvAt (k : Nat) : Nat :=
  let e := (Sd15_14_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_14_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_14_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_14_cpAt s) (fun k => Sd15_14_checkCutByIdx s ws (Sd15_14_cvAt k)) (h1 / Sd15_14_CM s) 12
    (Sd15_14_cbAt s (h1 % Sd15_14_CM s)) (Sd15_14_cbAt s (h1 % Sd15_14_CM s + 1))
def Sd15_14_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_14_cutHitH s (hk 0 ws) ws
theorem Sd15_14_cutHitH_sound {u ys} (h : Sd15_14_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_14 Sd15_14_goalM u ys := by
  unfold Sd15_14_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_14_checkCutByIdx u ys (Sd15_14_cvAt k) = true := hk1
  unfold Sd15_14_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_14_cutHit_sound {u ys} (h : Sd15_14_cutHit u ys = true) : ¬ RunD dom_d15_14 Sd15_14_goalM u ys := Sd15_14_cutHitH_sound h
def Sd15_14_symsG : List (List (Nat × Nat)) := []
theorem Sd15_14_symsG_ok : Sd15_14_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_14 == dom_d15_14) && (applyMoves ms Sd15_14_goalM == Sd15_14_goalM)) = true := by decide +kernel
def Sd15_14_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_14_xsG : List Nat := [(4611686019501129728 * 18446744073709551616 + 4611686019501129728), (4611756387171565568 * 18446744073709551616 + 4611756387171565568), (4611756388245323776 * 18446744073709551616 + 0)]
def Sd15_14_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_14_symsG cz (hk 0 cz)
def Sd15_14_oriC (zs : List Nat) : List Nat := capply dom_d15_14 Sd15_14_goalM (csel (ckeys Sd15_14_xsG Sd15_14_goalM zs) Sd15_14_netG) zs
def Sd15_14_ori (zs : List Nat) : List Nat := Sd15_14_oriP (Sd15_14_oriC zs)
theorem Sd15_14_ori_ok {u ys} (h : RunD dom_d15_14 Sd15_14_goalM u ys) : RunD dom_d15_14 Sd15_14_goalM u (Sd15_14_ori ys) :=
  pickMin_runD 0 (Sd15_14_oriC ys) (capply_runD (csel (ckeys Sd15_14_xsG Sd15_14_goalM ys) Sd15_14_netG) ys h) Sd15_14_symsG (Sd15_14_oriC ys) (hk 0 (Sd15_14_oriC ys)) Sd15_14_symsG_ok (capply_runD (csel (ckeys Sd15_14_xsG Sd15_14_goalM ys) Sd15_14_netG) ys h)
def Sd15_14_Z (s : Nat) := bar dom_d15_14 Sd15_14_goalM Sd15_14_pairsG Sd15_14_r1sG Sd15_14_r2sG Sd15_14_mpG Sd15_14_SD Sd15_14_SS Sd15_14_NN Sd15_14_htAt Sd15_14_idxH Sd15_14_ori 0 Sd15_14_pool6G Sd15_14_cutHitH s
theorem Sd15_14_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_14_Z 0 i = true := by omega
theorem Sd15_14_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_14_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_14_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_14_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_14_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_14_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_14_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_14_Z 3) 1 0 = true)
theorem Sd15_14_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_14_NN s, Sd15_14_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_14_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_14_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_14_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_14_z3 i (Nat.zero_le i) hi
def Sd15_14_RootG (s : Nat) : Bool :=
  scr dom_d15_14 Sd15_14_goalM s Sd15_14_pool6G Sd15_14_xsM || Sd15_14_cutHit s (Sd15_14_ori Sd15_14_xsM) || found Sd15_14_SS Sd15_14_NN Sd15_14_idx s (Sd15_14_ori Sd15_14_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_14_rootChecked : span Sd15_14_RootG 2 2 = true := by decide +kernel
theorem Sd15_14_proper_failG : ∀ zs ∈ Sd15_14_xsM.sublists, zs ≠ Sd15_14_xsM → unorientedCov Sd15_14_pairsG zs = false := by decide +kernel
theorem Sd15_14_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_14 Sd15_14_goalM s Sd15_14_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_14_rootChecked s hmin (by omega)
  unfold Sd15_14_RootG at hr
  rw [scr_no Sd15_14_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_14_cutHit_sound hcut (Sd15_14_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_14_SD_eq (by decide +kernel) Sd15_14_ori_ok Sd15_14_cutHitH_sound Sd15_14_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_14_ori_ok h))
theorem Sd15_14_noCircuit : Lower dom_d15_14 roots_d15_14 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_14_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_14_proper_failG Sd15_14_noRunFull
theorem low_d15_14 : Lower dom_d15_14 roots_d15_14 goalT 4 := Sd15_14_noCircuit

def dom_d7_6 : Nat := (4629771061636907072 * 18446744073709551616 + 4629771061636907072)
set_option maxRecDepth 100000 in
def roots_d7_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_6 : Lower dom_d7_6 roots_d7_6 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 54, 62)] (by decide +kernel) (by decide +kernel) low_d15_14

def dom_d11_10 : Nat := (4899991162510656512 * 18446744073709551616 + 4899991162510656512)
set_option maxRecDepth 100000 in
def roots_d11_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_10 : Lower dom_d11_10 roots_d11_10 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 90, 94)] (by decide +kernel) (by decide +kernel) low_d15_14

def dom_d23_22 : Nat := (4629700418014806016 * 18446744073709551616 + 4629700418014806016)
set_option maxRecDepth 100000 in
def roots_d23_22 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_22 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d23_22 : Lower dom_d15_14 roots_d15_14 (applyMoves isoMv_d23_22 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_14
theorem low_d23_22 : Lower dom_d23_22 roots_d23_22 goalT 4 :=
  lower_iso isoMv_d23_22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_22

def dom_d19_18 : Nat := (4919056694140731392 * 18446744073709551616 + 4919056694140731392)
set_option maxRecDepth 100000 in
def roots_d19_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_18 : Lower dom_d19_18 roots_d19_18 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629700418014806016 * 18446744073709551616 + 4629700418014806016), 90, 94)] (by decide +kernel) (by decide +kernel) low_d23_22

def dom_d75_74 : Nat := (4899991162510656512 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d75_74 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_74 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28), (17361641481138401520, 60), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d75_74 : Lower dom_d15_14 roots_d15_14 (applyMoves isoMv_d75_74 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_14
theorem low_d75_74 : Lower dom_d75_74 roots_d75_74 goalT 4 :=
  lower_iso isoMv_d75_74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_74

def dom_d67_66 : Nat := (4919131752989213764 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_66 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_66 : Lower dom_d67_66 roots_d67_66 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 0), 86, 94)] (by decide +kernel) (by decide +kernel) low_d75_74

def dom_d35_34 : Nat := (4919131751843889152 * 18446744073709551616 + 4919131751843889152)
set_option maxRecDepth 100000 in
def roots_d35_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd35_34_pairsG : List (Nat × Nat) := [(38, 102), (42, 58), (46, 62), (46, 110), (50, 58), (50, 114), (54, 62), (54, 118), (98, 102), (98, 114), (106, 110), (106, 122)]
set_option maxRecDepth 100000 in
def Sd35_34_r1sG : List Nat := [38, 42, 46, 46, 50, 50, 54, 54, 98, 98, 106, 106]
set_option maxRecDepth 100000 in
def Sd35_34_r2sG : List Nat := [102, 58, 62, 110, 58, 114, 62, 118, 102, 114, 110, 122]
def Sd35_34_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd35_34_pool6G : List Nat := []
def Sd35_34_xsM : List Nat := roots_d35_34.map (· &&& dom_d35_34)
def Sd35_34_goalM : Nat := goalT &&& dom_d35_34
def Sd35_34_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd35_34_dictT : Nat → List Nat
  | 0 => [(4629771060558954496 * 18446744073709551616 + 4629771060558954496), (4899991161369788416 * 18446744073709551616 + 4899991161369788416), (4919056692995424256 * 18446744073709551616 + 4919056692995424256), (4919131751843889152 * 18446744073709551616 + 0)]
  | _ => []
def Sd35_34_wireAt (i : Nat) : Nat := (Sd35_34_dictT (i / 64)).getD (i % 64) 0
def Sd35_34_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd35_34_stT : Nat → Nat → List (List Nat)
  | 3 => Sd35_34_stT_L3
  | _ => fun _ => []
def Sd35_34_SS (s j : Nat) : List Nat := ((Sd35_34_stT s (j / 64)).getD (j % 64) []).map Sd35_34_wireAt
def Sd35_34_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd35_34_SS s j).map (fun w => (w, projBit Sd35_34_r1sG w, projBit Sd35_34_r2sG w))
theorem Sd35_34_SD_eq (s j : Nat) :
    Sd35_34_SD s j = (Sd35_34_SS s j).map (fun w => (w, projBit Sd35_34_r1sG w, projBit Sd35_34_r2sG w)) := rfl
def Sd35_34_htAt (s i : Nat) : Nat := hk 0 (Sd35_34_SS s i)
def Sd35_34_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd35_34_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd35_34_btT : Nat → Nat → List Nat
  | 3 => Sd35_34_btT_L3
  | _ => fun _ => []
def Sd35_34_btAt (s b : Nat) : Nat := (Sd35_34_btT s (b / 64)).getD (b % 64) 0
def Sd35_34_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd35_34_htAt s) (Sd35_34_NN s) h1 4 (Sd35_34_btAt s (h1 % Sd35_34_BM s))
def Sd35_34_idx (s : Nat) (zs : List Nat) : Nat := Sd35_34_idxH s (hk 0 zs)
def Sd35_34_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd35_34_CM : Nat → Nat
  | _ => 1
def Sd35_34_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd35_34_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd35_34_cbAt (s b : Nat) : Nat := (Sd35_34_cbT s (b / 64)).getD (b % 64) 0
def Sd35_34_cpAt (s i : Nat) : Nat := (Sd35_34_cpT s (i / 64)).getD (i % 64) 0
def Sd35_34_cvAt (k : Nat) : Nat :=
  let e := (Sd35_34_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd35_34_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd35_34_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd35_34_cpAt s) (fun k => Sd35_34_checkCutByIdx s ws (Sd35_34_cvAt k)) (h1 / Sd35_34_CM s) 12
    (Sd35_34_cbAt s (h1 % Sd35_34_CM s)) (Sd35_34_cbAt s (h1 % Sd35_34_CM s + 1))
def Sd35_34_cutHit (s : Nat) (ws : List Nat) : Bool := Sd35_34_cutHitH s (hk 0 ws) ws
theorem Sd35_34_cutHitH_sound {u ys} (h : Sd35_34_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d35_34 Sd35_34_goalM u ys := by
  unfold Sd35_34_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd35_34_checkCutByIdx u ys (Sd35_34_cvAt k) = true := hk1
  unfold Sd35_34_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd35_34_cutHit_sound {u ys} (h : Sd35_34_cutHit u ys = true) : ¬ RunD dom_d35_34 Sd35_34_goalM u ys := Sd35_34_cutHitH_sound h
def Sd35_34_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446462603027742720, 48)]]
theorem Sd35_34_symsG_ok : Sd35_34_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d35_34 == dom_d35_34) && (applyMoves ms Sd35_34_goalM == Sd35_34_goalM)) = true := by decide +kernel
def Sd35_34_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd35_34_xsG : List Nat := []
def Sd35_34_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd35_34_symsG cz (hk 0 cz)
def Sd35_34_oriC (zs : List Nat) : List Nat := capply dom_d35_34 Sd35_34_goalM (csel (ckeys Sd35_34_xsG Sd35_34_goalM zs) Sd35_34_netG) zs
def Sd35_34_ori (zs : List Nat) : List Nat := Sd35_34_oriP (Sd35_34_oriC zs)
theorem Sd35_34_ori_ok {u ys} (h : RunD dom_d35_34 Sd35_34_goalM u ys) : RunD dom_d35_34 Sd35_34_goalM u (Sd35_34_ori ys) :=
  pickMin_runD 0 (Sd35_34_oriC ys) (capply_runD (csel (ckeys Sd35_34_xsG Sd35_34_goalM ys) Sd35_34_netG) ys h) Sd35_34_symsG (Sd35_34_oriC ys) (hk 0 (Sd35_34_oriC ys)) Sd35_34_symsG_ok (capply_runD (csel (ckeys Sd35_34_xsG Sd35_34_goalM ys) Sd35_34_netG) ys h)
def Sd35_34_Z (s : Nat) := bar dom_d35_34 Sd35_34_goalM Sd35_34_pairsG Sd35_34_r1sG Sd35_34_r2sG Sd35_34_mpG Sd35_34_SD Sd35_34_SS Sd35_34_NN Sd35_34_htAt Sd35_34_idxH Sd35_34_ori 0 Sd35_34_pool6G Sd35_34_cutHitH s
theorem Sd35_34_z0 : ∀ i, 0 ≤ i → i < 0 → Sd35_34_Z 0 i = true := by omega
theorem Sd35_34_z1 : ∀ i, 0 ≤ i → i < 0 → Sd35_34_Z 1 i = true := by omega
theorem Sd35_34_z2 : ∀ i, 0 ≤ i → i < 0 → Sd35_34_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_34_z3 : ∀ i, 0 ≤ i → i < 1 → Sd35_34_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd35_34_Z 3) 1 0 = true)
theorem Sd35_34_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd35_34_NN s, Sd35_34_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd35_34_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z3 i (Nat.zero_le i) hi
def Sd35_34_RootG (s : Nat) : Bool :=
  scr dom_d35_34 Sd35_34_goalM s Sd35_34_pool6G Sd35_34_xsM || Sd35_34_cutHit s (Sd35_34_ori Sd35_34_xsM) || found Sd35_34_SS Sd35_34_NN Sd35_34_idx s (Sd35_34_ori Sd35_34_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_34_rootChecked : span Sd35_34_RootG 1 3 = true := by decide +kernel
theorem Sd35_34_proper_failG : ∀ zs ∈ Sd35_34_xsM.sublists, zs ≠ Sd35_34_xsM → unorientedCov Sd35_34_pairsG zs = false := by decide +kernel
theorem Sd35_34_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d35_34 Sd35_34_goalM s Sd35_34_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd35_34_rootChecked s hmin (by omega)
  unfold Sd35_34_RootG at hr
  rw [scr_no Sd35_34_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd35_34_cutHit_sound hcut (Sd35_34_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd35_34_SD_eq (by decide +kernel) Sd35_34_ori_ok Sd35_34_cutHitH_sound Sd35_34_checked s hs _ hf.1 (Run.perm hf.2 (Sd35_34_ori_ok h))
theorem Sd35_34_noCircuit : Lower dom_d35_34 roots_d35_34 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd35_34_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd35_34_proper_failG Sd35_34_noRunFull
theorem low_d35_34 : Lower dom_d35_34 roots_d35_34 goalT 4 := Sd35_34_noCircuit

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_2_pairsG : List (Nat × Nat) := [(26, 58), (30, 62), (30, 94), (38, 102), (42, 58), (46, 62), (46, 110), (50, 58), (50, 114), (54, 62), (54, 118), (70, 102), (78, 94), (78, 110), (82, 114), (86, 94), (86, 118), (90, 94), (90, 122), (98, 102), (98, 114), (106, 110), (106, 122)]
set_option maxRecDepth 100000 in
def Sd3_2_r1sG : List Nat := [26, 30, 30, 38, 42, 46, 46, 50, 50, 54, 54, 70, 78, 78, 82, 86, 86, 90, 90, 98, 98, 106, 106]
set_option maxRecDepth 100000 in
def Sd3_2_r2sG : List Nat := [58, 62, 94, 102, 58, 62, 110, 58, 114, 62, 118, 102, 94, 110, 114, 94, 118, 94, 122, 102, 114, 110, 122]
def Sd3_2_mpG : Nat := 2 ^ 23 - 1
set_option maxRecDepth 100000 in
def Sd3_2_pool6G : List Nat := []
def Sd3_2_xsM : List Nat := roots_d3_2.map (· &&& dom_d3_2)
def Sd3_2_goalM : Nat := goalT &&& dom_d3_2
def Sd3_2_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def Sd3_2_dictT : Nat → List Nat
  | 0 => [(1145324612 * 18446744073709551616 + 1145324612), (4629771061636907072 * 18446744073709551616 + 4629771061636907072), (4899991162510656512 * 18446744073709551616 + 4899991162510656512), (4919056694140731392 * 18446744073709551616 + 4919056694140731392), (4919131752989213764 * 18446744073709551616 + 0), (4919131751843889152 * 18446744073709551616 + 4919131751843889152)]
  | _ => []
def Sd3_2_wireAt (i : Nat) : Nat := (Sd3_2_dictT (i / 64)).getD (i % 64) 0
def Sd3_2_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_2_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 5, 4]]
  | _ => []
def Sd3_2_stT : Nat → Nat → List (List Nat)
  | 5 => Sd3_2_stT_L5
  | 6 => Sd3_2_stT_L6
  | _ => fun _ => []
def Sd3_2_SS (s j : Nat) : List Nat := ((Sd3_2_stT s (j / 64)).getD (j % 64) []).map Sd3_2_wireAt
def Sd3_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_2_SS s j).map (fun w => (w, projBit Sd3_2_r1sG w, projBit Sd3_2_r2sG w))
theorem Sd3_2_SD_eq (s j : Nat) :
    Sd3_2_SD s j = (Sd3_2_SS s j).map (fun w => (w, projBit Sd3_2_r1sG w, projBit Sd3_2_r2sG w)) := rfl
def Sd3_2_htAt (s i : Nat) : Nat := hk 0 (Sd3_2_SS s i)
def Sd3_2_BM : Nat → Nat
  | 5 => 2
  | 6 => 2
  | _ => 1
def Sd3_2_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_2_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_2_btT : Nat → Nat → List Nat
  | 5 => Sd3_2_btT_L5
  | 6 => Sd3_2_btT_L6
  | _ => fun _ => []
def Sd3_2_btAt (s b : Nat) : Nat := (Sd3_2_btT s (b / 64)).getD (b % 64) 0
def Sd3_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_2_htAt s) (Sd3_2_NN s) h1 4 (Sd3_2_btAt s (h1 % Sd3_2_BM s))
def Sd3_2_idx (s : Nat) (zs : List Nat) : Nat := Sd3_2_idxH s (hk 0 zs)
def Sd3_2_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]
  | _ => []
def Sd3_2_CM : Nat → Nat
  | 4 => 1
  | 5 => 10
  | _ => 1
def Sd3_2_cpT_L4 : Nat → List Nat
  | 0 => [40587078139904]
  | _ => []
def Sd3_2_cpT_L5 : Nat → List Nat
  | 0 => [14201074483202, 1944173674498, 2410908418051, 8758413033476, 20372484390914, 2862639939586, 4058707787776, 4697108447234, 18469895012353, 488557314049, 7925163753473, 5778295226368, 8851750387713, 10393395331072, 11580404662272, 22134996336640, 1537148846081, 4680527249411, 4831739904001]
  | _ => []
def Sd3_2_cpT : Nat → Nat → List Nat
  | 4 => Sd3_2_cpT_L4
  | 5 => Sd3_2_cpT_L5
  | _ => fun _ => []
def Sd3_2_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_2_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 4, 5, 9, 11, 15, 15, 16, 19]
  | _ => []
def Sd3_2_cbT : Nat → Nat → List Nat
  | 4 => Sd3_2_cbT_L4
  | 5 => Sd3_2_cbT_L5
  | _ => fun _ => []
def Sd3_2_cbAt (s b : Nat) : Nat := (Sd3_2_cbT s (b / 64)).getD (b % 64) 0
def Sd3_2_cpAt (s i : Nat) : Nat := (Sd3_2_cpT s (i / 64)).getD (i % 64) 0
def Sd3_2_cvAt (k : Nat) : Nat :=
  let e := (Sd3_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_6 roots_d7_6 5 s ws hint
  | 1 => checkCutEntry dom_d11_10 roots_d11_10 5 s ws hint
  | 2 => checkCutEntry dom_d19_18 roots_d19_18 5 s ws hint
  | 3 => checkCutEntry dom_d67_66 roots_d67_66 5 s ws hint
  | 4 => checkCutEntry dom_d35_34 roots_d35_34 4 s ws hint
  | _ => false
def Sd3_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd3_2_cpAt s) (fun k => Sd3_2_checkCutByIdx s ws (Sd3_2_cvAt k)) (h1 / Sd3_2_CM s) 12
    (Sd3_2_cbAt s (h1 % Sd3_2_CM s)) (Sd3_2_cbAt s (h1 % Sd3_2_CM s + 1))
def Sd3_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_2_cutHitH s (hk 0 ws) ws
theorem Sd3_2_cutHitH_sound {u ys} (h : Sd3_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_2 Sd3_2_goalM u ys := by
  unfold Sd3_2_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd3_2_checkCutByIdx u ys (Sd3_2_cvAt k) = true := hk1
  unfold Sd3_2_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_34 _ hc
  · contradiction
theorem Sd3_2_cutHit_sound {u ys} (h : Sd3_2_cutHit u ys = true) : ¬ RunD dom_d3_2 Sd3_2_goalM u ys := Sd3_2_cutHitH_sound h
def Sd3_2_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446462603027742720, 48)]]
theorem Sd3_2_symsG_ok : Sd3_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_2 == dom_d3_2) && (applyMoves ms Sd3_2_goalM == Sd3_2_goalM)) = true := by decide +kernel
def Sd3_2_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd3_2_xsG : List Nat := []
def Sd3_2_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_2_symsG cz (hk 0 cz)
def Sd3_2_oriC (zs : List Nat) : List Nat := capply dom_d3_2 Sd3_2_goalM (csel (ckeys Sd3_2_xsG Sd3_2_goalM zs) Sd3_2_netG) zs
def Sd3_2_ori (zs : List Nat) : List Nat := Sd3_2_oriP (Sd3_2_oriC zs)
theorem Sd3_2_ori_ok {u ys} (h : RunD dom_d3_2 Sd3_2_goalM u ys) : RunD dom_d3_2 Sd3_2_goalM u (Sd3_2_ori ys) :=
  pickMin_runD 0 (Sd3_2_oriC ys) (capply_runD (csel (ckeys Sd3_2_xsG Sd3_2_goalM ys) Sd3_2_netG) ys h) Sd3_2_symsG (Sd3_2_oriC ys) (hk 0 (Sd3_2_oriC ys)) Sd3_2_symsG_ok (capply_runD (csel (ckeys Sd3_2_xsG Sd3_2_goalM ys) Sd3_2_netG) ys h)
def Sd3_2_Z (s : Nat) := bar dom_d3_2 Sd3_2_goalM Sd3_2_pairsG Sd3_2_r1sG Sd3_2_r2sG Sd3_2_mpG Sd3_2_SD Sd3_2_SS Sd3_2_NN Sd3_2_htAt Sd3_2_idxH Sd3_2_ori 0 Sd3_2_pool6G Sd3_2_cutHitH s
theorem Sd3_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 0 i = true := by omega
theorem Sd3_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 1 i = true := by omega
theorem Sd3_2_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 2 i = true := by omega
theorem Sd3_2_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 3 i = true := by omega
theorem Sd3_2_z4 : ∀ i, 0 ≤ i → i < 0 → Sd3_2_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_z5 : ∀ i, 0 ≤ i → i < 1 → Sd3_2_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd3_2_Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_z6 : ∀ i, 0 ≤ i → i < 1 → Sd3_2_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd3_2_Z 6) 1 0 = true)
theorem Sd3_2_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd3_2_NN s, Sd3_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_2_z6 i (Nat.zero_le i) hi
def Sd3_2_RootG (s : Nat) : Bool :=
  scr dom_d3_2 Sd3_2_goalM s Sd3_2_pool6G Sd3_2_xsM || Sd3_2_cutHit s (Sd3_2_ori Sd3_2_xsM) || found Sd3_2_SS Sd3_2_NN Sd3_2_idx s (Sd3_2_ori Sd3_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_2_rootChecked : span Sd3_2_RootG 3 4 = true := by decide +kernel
theorem Sd3_2_proper_failG : ∀ zs ∈ Sd3_2_xsM.sublists, zs ≠ Sd3_2_xsM → unorientedCov Sd3_2_pairsG zs = false := by decide +kernel
theorem Sd3_2_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d3_2 Sd3_2_goalM s Sd3_2_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_2_rootChecked s hmin (by omega)
  unfold Sd3_2_RootG at hr
  rw [scr_no Sd3_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_2_cutHit_sound hcut (Sd3_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_2_SD_eq (by decide +kernel) Sd3_2_ori_ok Sd3_2_cutHitH_sound Sd3_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_2_ori_ok h))
theorem Sd3_2_noCircuit : Lower dom_d3_2 roots_d3_2 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd3_2_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_2_proper_failG Sd3_2_noRunFull
theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 7 := Sd3_2_noCircuit

def dom_d75_72 : Nat := (1224997790627664128 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d75_72 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd75_72_pairsG : List (Nat × Nat) := [(76, 92), (76, 108), (88, 92), (88, 120), (104, 108), (104, 120)]
set_option maxRecDepth 100000 in
def Sd75_72_r1sG : List Nat := [76, 76, 88, 88, 104, 104]
set_option maxRecDepth 100000 in
def Sd75_72_r2sG : List Nat := [92, 108, 92, 120, 108, 120]
def Sd75_72_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd75_72_pool6G : List Nat := []
def Sd75_72_xsM : List Nat := roots_d75_72.map (· &&& dom_d75_72)
def Sd75_72_goalM : Nat := goalT &&& dom_d75_72
def Sd75_72_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd75_72_dictT : Nat → List Nat
  | 0 => [(1152939097061330944 * 18446744073709551616 + 0), (1224979098929987584 * 18446744073709551616 + 0), (1224997790342447104 * 18446744073709551616 + 0)]
  | _ => []
def Sd75_72_wireAt (i : Nat) : Nat := (Sd75_72_dictT (i / 64)).getD (i % 64) 0
def Sd75_72_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd75_72_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd75_72_stT : Nat → Nat → List (List Nat)
  | 2 => Sd75_72_stT_L2
  | 3 => Sd75_72_stT_L3
  | _ => fun _ => []
def Sd75_72_SS (s j : Nat) : List Nat := ((Sd75_72_stT s (j / 64)).getD (j % 64) []).map Sd75_72_wireAt
def Sd75_72_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd75_72_SS s j).map (fun w => (w, projBit Sd75_72_r1sG w, projBit Sd75_72_r2sG w))
theorem Sd75_72_SD_eq (s j : Nat) :
    Sd75_72_SD s j = (Sd75_72_SS s j).map (fun w => (w, projBit Sd75_72_r1sG w, projBit Sd75_72_r2sG w)) := rfl
def Sd75_72_htAt (s i : Nat) : Nat := hk 0 (Sd75_72_SS s i)
def Sd75_72_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd75_72_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd75_72_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd75_72_btT : Nat → Nat → List Nat
  | 2 => Sd75_72_btT_L2
  | 3 => Sd75_72_btT_L3
  | _ => fun _ => []
def Sd75_72_btAt (s b : Nat) : Nat := (Sd75_72_btT s (b / 64)).getD (b % 64) 0
def Sd75_72_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd75_72_htAt s) (Sd75_72_NN s) h1 4 (Sd75_72_btAt s (h1 % Sd75_72_BM s))
def Sd75_72_idx (s : Nat) (zs : List Nat) : Nat := Sd75_72_idxH s (hk 0 zs)
def Sd75_72_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd75_72_CM : Nat → Nat
  | _ => 1
def Sd75_72_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd75_72_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd75_72_cbAt (s b : Nat) : Nat := (Sd75_72_cbT s (b / 64)).getD (b % 64) 0
def Sd75_72_cpAt (s i : Nat) : Nat := (Sd75_72_cpT s (i / 64)).getD (i % 64) 0
def Sd75_72_cvAt (k : Nat) : Nat :=
  let e := (Sd75_72_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd75_72_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd75_72_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd75_72_cpAt s) (fun k => Sd75_72_checkCutByIdx s ws (Sd75_72_cvAt k)) (h1 / Sd75_72_CM s) 12
    (Sd75_72_cbAt s (h1 % Sd75_72_CM s)) (Sd75_72_cbAt s (h1 % Sd75_72_CM s + 1))
def Sd75_72_cutHit (s : Nat) (ws : List Nat) : Bool := Sd75_72_cutHitH s (hk 0 ws) ws
theorem Sd75_72_cutHitH_sound {u ys} (h : Sd75_72_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d75_72 Sd75_72_goalM u ys := by
  unfold Sd75_72_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd75_72_checkCutByIdx u ys (Sd75_72_cvAt k) = true := hk1
  unfold Sd75_72_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd75_72_cutHit_sound {u ys} (h : Sd75_72_cutHit u ys = true) : ¬ RunD dom_d75_72 Sd75_72_goalM u ys := Sd75_72_cutHitH_sound h
def Sd75_72_symsG : List (List (Nat × Nat)) := []
theorem Sd75_72_symsG_ok : Sd75_72_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d75_72 == dom_d75_72) && (applyMoves ms Sd75_72_goalM == Sd75_72_goalM)) = true := by decide +kernel
def Sd75_72_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd75_72_xsG : List Nat := [(1152939097061330944 * 18446744073709551616 + 0), (1224979098929987584 * 18446744073709551616 + 0), (1224997790342447104 * 18446744073709551616 + 0)]
def Sd75_72_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd75_72_symsG cz (hk 0 cz)
def Sd75_72_oriC (zs : List Nat) : List Nat := capply dom_d75_72 Sd75_72_goalM (csel (ckeys Sd75_72_xsG Sd75_72_goalM zs) Sd75_72_netG) zs
def Sd75_72_ori (zs : List Nat) : List Nat := Sd75_72_oriP (Sd75_72_oriC zs)
theorem Sd75_72_ori_ok {u ys} (h : RunD dom_d75_72 Sd75_72_goalM u ys) : RunD dom_d75_72 Sd75_72_goalM u (Sd75_72_ori ys) :=
  pickMin_runD 0 (Sd75_72_oriC ys) (capply_runD (csel (ckeys Sd75_72_xsG Sd75_72_goalM ys) Sd75_72_netG) ys h) Sd75_72_symsG (Sd75_72_oriC ys) (hk 0 (Sd75_72_oriC ys)) Sd75_72_symsG_ok (capply_runD (csel (ckeys Sd75_72_xsG Sd75_72_goalM ys) Sd75_72_netG) ys h)
def Sd75_72_Z (s : Nat) := bar dom_d75_72 Sd75_72_goalM Sd75_72_pairsG Sd75_72_r1sG Sd75_72_r2sG Sd75_72_mpG Sd75_72_SD Sd75_72_SS Sd75_72_NN Sd75_72_htAt Sd75_72_idxH Sd75_72_ori 0 Sd75_72_pool6G Sd75_72_cutHitH s
theorem Sd75_72_z0 : ∀ i, 0 ≤ i → i < 0 → Sd75_72_Z 0 i = true := by omega
theorem Sd75_72_z1 : ∀ i, 0 ≤ i → i < 0 → Sd75_72_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_72_z2 : ∀ i, 0 ≤ i → i < 1 → Sd75_72_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd75_72_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_72_z3 : ∀ i, 0 ≤ i → i < 1 → Sd75_72_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd75_72_Z 3) 1 0 = true)
theorem Sd75_72_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd75_72_NN s, Sd75_72_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd75_72_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_72_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_72_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_72_z3 i (Nat.zero_le i) hi
def Sd75_72_RootG (s : Nat) : Bool :=
  scr dom_d75_72 Sd75_72_goalM s Sd75_72_pool6G Sd75_72_xsM || Sd75_72_cutHit s (Sd75_72_ori Sd75_72_xsM) || found Sd75_72_SS Sd75_72_NN Sd75_72_idx s (Sd75_72_ori Sd75_72_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_72_rootChecked : span Sd75_72_RootG 2 2 = true := by decide +kernel
theorem Sd75_72_proper_failG : ∀ zs ∈ Sd75_72_xsM.sublists, zs ≠ Sd75_72_xsM → unorientedCov Sd75_72_pairsG zs = false := by decide +kernel
theorem Sd75_72_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d75_72 Sd75_72_goalM s Sd75_72_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd75_72_rootChecked s hmin (by omega)
  unfold Sd75_72_RootG at hr
  rw [scr_no Sd75_72_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd75_72_cutHit_sound hcut (Sd75_72_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd75_72_SD_eq (by decide +kernel) Sd75_72_ori_ok Sd75_72_cutHitH_sound Sd75_72_checked s hs _ hf.1 (Run.perm hf.2 (Sd75_72_ori_ok h))
theorem Sd75_72_noCircuit : Lower dom_d75_72 roots_d75_72 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd75_72_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd75_72_proper_failG Sd75_72_noRunFull
theorem low_d75_72 : Lower dom_d75_72 roots_d75_72 goalT 4 := Sd75_72_noCircuit

def dom_d11_8 : Nat := (1224997790627664128 * 18446744073709551616 + 1224997790627664128)
set_option maxRecDepth 100000 in
def roots_d11_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_8 : Lower dom_d11_8 roots_d11_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1224997790627664128 * 18446744073709551616 + 0), 28, 92)] (by decide +kernel) (by decide +kernel) low_d75_72

def dom_d13_12 : Nat := (5764695485306654720 * 18446744073709551616 + 5764695485306654720)
set_option maxRecDepth 100000 in
def roots_d13_12 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_12 : Lower dom_d13_12 roots_d13_12 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 60, 62)] (by decide +kernel) (by decide +kernel) low_d15_14

def dom_d41_40 : Nat := (6124988951712235520 * 18446744073709551616 + 6124988951712235520)
set_option maxRecDepth 100000 in
def roots_d41_40 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d41_40 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (18446462603027742720, 48)]
theorem lowT_d41_40 : Lower dom_d35_34 roots_d35_34 (applyMoves isoMv_d41_40 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d35_34
theorem low_d41_40 : Lower dom_d41_40 roots_d41_40 goalT 4 :=
  lower_iso isoMv_d41_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d41_40

def dom_d9_8 : Nat := (6124988953138320640 * 18446744073709551616 + 6124988953138320640)
set_option maxRecDepth 100000 in
def roots_d9_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd9_8_pairsG : List (Nat × Nat) := [(26, 58), (28, 92), (30, 62), (30, 94), (42, 58), (44, 108), (46, 62), (46, 110), (56, 58), (56, 120), (60, 62), (60, 124), (76, 92), (76, 108), (78, 94), (78, 110), (88, 92), (88, 120), (90, 94), (90, 122), (104, 108), (104, 120), (106, 110), (106, 122)]
set_option maxRecDepth 100000 in
def Sd9_8_r1sG : List Nat := [26, 28, 30, 30, 42, 44, 46, 46, 56, 56, 60, 60, 76, 76, 78, 78, 88, 88, 90, 90, 104, 104, 106, 106]
set_option maxRecDepth 100000 in
def Sd9_8_r2sG : List Nat := [58, 92, 62, 94, 58, 108, 62, 110, 58, 120, 62, 124, 92, 108, 94, 110, 92, 120, 94, 122, 108, 120, 110, 122]
def Sd9_8_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd9_8_pool6G : List Nat := []
def Sd9_8_xsM : List Nat := roots_d9_8.map (· &&& dom_d9_8)
def Sd9_8_goalM : Nat := goalT &&& dom_d9_8
def Sd9_8_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd9_8_dictT : Nat → List Nat
  | 0 => [(4899991162510656512 * 18446744073709551616 + 4899991162510656512), (5764695485306654720 * 18446744073709551616 + 5764695485306654720), (6124895493223874560 * 18446744073709551616 + 6124895493223874560), (6124895494649937920 * 18446744073709551616 + 6124895494649937920), (6124988951712235520 * 18446744073709551616 + 6124988951712235520), (6124988953138320640 * 18446744073709551616 + 0), (1426085120 * 18446744073709551616 + 1426085120)]
  | _ => []
def Sd9_8_wireAt (i : Nat) : Nat := (Sd9_8_dictT (i / 64)).getD (i % 64) 0
def Sd9_8_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 0, 1, 3, 5]]
  | _ => []
def Sd9_8_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 3, 4, 5]]
  | _ => []
def Sd9_8_stT : Nat → Nat → List (List Nat)
  | 5 => Sd9_8_stT_L5
  | 6 => Sd9_8_stT_L6
  | _ => fun _ => []
def Sd9_8_SS (s j : Nat) : List Nat := ((Sd9_8_stT s (j / 64)).getD (j % 64) []).map Sd9_8_wireAt
def Sd9_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd9_8_SS s j).map (fun w => (w, projBit Sd9_8_r1sG w, projBit Sd9_8_r2sG w))
theorem Sd9_8_SD_eq (s j : Nat) :
    Sd9_8_SD s j = (Sd9_8_SS s j).map (fun w => (w, projBit Sd9_8_r1sG w, projBit Sd9_8_r2sG w)) := rfl
def Sd9_8_htAt (s i : Nat) : Nat := hk 0 (Sd9_8_SS s i)
def Sd9_8_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd9_8_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 2]
  | _ => []
def Sd9_8_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd9_8_btT : Nat → Nat → List Nat
  | 5 => Sd9_8_btT_L5
  | 6 => Sd9_8_btT_L6
  | _ => fun _ => []
def Sd9_8_btAt (s b : Nat) : Nat := (Sd9_8_btT s (b / 64)).getD (b % 64) 0
def Sd9_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd9_8_htAt s) (Sd9_8_NN s) h1 4 (Sd9_8_btAt s (h1 % Sd9_8_BM s))
def Sd9_8_idx (s : Nat) (zs : List Nat) : Nat := Sd9_8_idxH s (hk 0 zs)
def Sd9_8_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (0, 0), (4, 0), (3, 0), (1, 0)]
  | _ => []
def Sd9_8_CM : Nat → Nat
  | 4 => 3
  | 5 => 13
  | _ => 1
def Sd9_8_cpT_L4 : Nat → List Nat
  | 0 => [47668711522304, 72147093946370, 51227061846017, 72254340268033]
  | _ => []
def Sd9_8_cpT_L5 : Nat → List Nat
  | 0 => [6921800712195, 9881968967681, 16694466248705, 16965159288833, 19648634028033, 5225525542913, 18512911400963, 11420377874433, 17841595744259, 11821629636609, 7198682185728, 10195064913921, 14795826528257, 17278255235076, 19961729974273, 1123197386752, 4616197308416, 20077192740864, 5926360317952, 7547706998786, 19246631157762, 3038424727552, 10536779186179, 4348587737091]
  | _ => []
def Sd9_8_cpT : Nat → Nat → List Nat
  | 4 => Sd9_8_cpT_L4
  | 5 => Sd9_8_cpT_L5
  | _ => fun _ => []
def Sd9_8_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 4]
  | _ => []
def Sd9_8_cbT_L5 : Nat → List Nat
  | 0 => [0, 5, 7, 7, 8, 8, 9, 10, 10, 15, 18, 21, 23, 24]
  | _ => []
def Sd9_8_cbT : Nat → Nat → List Nat
  | 4 => Sd9_8_cbT_L4
  | 5 => Sd9_8_cbT_L5
  | _ => fun _ => []
def Sd9_8_cbAt (s b : Nat) : Nat := (Sd9_8_cbT s (b / 64)).getD (b % 64) 0
def Sd9_8_cpAt (s i : Nat) : Nat := (Sd9_8_cpT s (i / 64)).getD (i % 64) 0
def Sd9_8_cvAt (k : Nat) : Nat :=
  let e := (Sd9_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd9_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d11_8 roots_d11_8 5 s ws hint
  | 1 => checkCutEntry dom_d11_10 roots_d11_10 5 s ws hint
  | 2 => checkCutEntry dom_d13_12 roots_d13_12 5 s ws hint
  | 3 => checkCutEntry dom_d75_72 roots_d75_72 4 s ws hint
  | 4 => checkCutEntry dom_d41_40 roots_d41_40 4 s ws hint
  | _ => false
def Sd9_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd9_8_cpAt s) (fun k => Sd9_8_checkCutByIdx s ws (Sd9_8_cvAt k)) (h1 / Sd9_8_CM s) 12
    (Sd9_8_cbAt s (h1 % Sd9_8_CM s)) (Sd9_8_cbAt s (h1 % Sd9_8_CM s + 1))
def Sd9_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd9_8_cutHitH s (hk 0 ws) ws
theorem Sd9_8_cutHitH_sound {u ys} (h : Sd9_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d9_8 Sd9_8_goalM u ys := by
  unfold Sd9_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd9_8_checkCutByIdx u ys (Sd9_8_cvAt k) = true := hk1
  unfold Sd9_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_40 _ hc
  · contradiction
theorem Sd9_8_cutHit_sound {u ys} (h : Sd9_8_cutHit u ys = true) : ¬ RunD dom_d9_8 Sd9_8_goalM u ys := Sd9_8_cutHitH_sound h
def Sd9_8_symsG : List (List (Nat × Nat)) := []
theorem Sd9_8_symsG_ok : Sd9_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d9_8 == dom_d9_8) && (applyMoves ms Sd9_8_goalM == Sd9_8_goalM)) = true := by decide +kernel
def Sd9_8_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd9_8_xsG : List Nat := [(6124895494649937920 * 18446744073709551616 + 6124895494649937920), (6124988951712235520 * 18446744073709551616 + 6124988951712235520)]
def Sd9_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd9_8_symsG cz (hk 0 cz)
def Sd9_8_oriC (zs : List Nat) : List Nat := capply dom_d9_8 Sd9_8_goalM (csel (ckeys Sd9_8_xsG Sd9_8_goalM zs) Sd9_8_netG) zs
def Sd9_8_ori (zs : List Nat) : List Nat := Sd9_8_oriP (Sd9_8_oriC zs)
theorem Sd9_8_ori_ok {u ys} (h : RunD dom_d9_8 Sd9_8_goalM u ys) : RunD dom_d9_8 Sd9_8_goalM u (Sd9_8_ori ys) :=
  pickMin_runD 0 (Sd9_8_oriC ys) (capply_runD (csel (ckeys Sd9_8_xsG Sd9_8_goalM ys) Sd9_8_netG) ys h) Sd9_8_symsG (Sd9_8_oriC ys) (hk 0 (Sd9_8_oriC ys)) Sd9_8_symsG_ok (capply_runD (csel (ckeys Sd9_8_xsG Sd9_8_goalM ys) Sd9_8_netG) ys h)
def Sd9_8_Z (s : Nat) := bar dom_d9_8 Sd9_8_goalM Sd9_8_pairsG Sd9_8_r1sG Sd9_8_r2sG Sd9_8_mpG Sd9_8_SD Sd9_8_SS Sd9_8_NN Sd9_8_htAt Sd9_8_idxH Sd9_8_ori 0 Sd9_8_pool6G Sd9_8_cutHitH s
theorem Sd9_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd9_8_Z 0 i = true := by omega
theorem Sd9_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd9_8_Z 1 i = true := by omega
theorem Sd9_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd9_8_Z 2 i = true := by omega
theorem Sd9_8_z3 : ∀ i, 0 ≤ i → i < 0 → Sd9_8_Z 3 i = true := by omega
theorem Sd9_8_z4 : ∀ i, 0 ≤ i → i < 0 → Sd9_8_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_8_z5 : ∀ i, 0 ≤ i → i < 2 → Sd9_8_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd9_8_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_8_z6 : ∀ i, 0 ≤ i → i < 1 → Sd9_8_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd9_8_Z 6) 1 0 = true)
theorem Sd9_8_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd9_8_NN s, Sd9_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd9_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_8_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_8_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_8_z6 i (Nat.zero_le i) hi
def Sd9_8_RootG (s : Nat) : Bool :=
  scr dom_d9_8 Sd9_8_goalM s Sd9_8_pool6G Sd9_8_xsM || Sd9_8_cutHit s (Sd9_8_ori Sd9_8_xsM) || found Sd9_8_SS Sd9_8_NN Sd9_8_idx s (Sd9_8_ori Sd9_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_8_rootChecked : span Sd9_8_RootG 3 4 = true := by decide +kernel
theorem Sd9_8_proper_failG : ∀ zs ∈ Sd9_8_xsM.sublists, zs ≠ Sd9_8_xsM → unorientedCov Sd9_8_pairsG zs = false := by decide +kernel
theorem Sd9_8_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d9_8 Sd9_8_goalM s Sd9_8_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd9_8_rootChecked s hmin (by omega)
  unfold Sd9_8_RootG at hr
  rw [scr_no Sd9_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd9_8_cutHit_sound hcut (Sd9_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd9_8_SD_eq (by decide +kernel) Sd9_8_ori_ok Sd9_8_cutHitH_sound Sd9_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd9_8_ori_ok h))
theorem Sd9_8_noCircuit : Lower dom_d9_8 roots_d9_8 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd9_8_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd9_8_proper_failG Sd9_8_noRunFull
theorem low_d9_8 : Lower dom_d9_8 roots_d9_8 goalT 7 := Sd9_8_noCircuit

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 60, 62)] (by decide +kernel) (by decide +kernel) low_d7_6

def dom_d21_20 : Nat := (5787125522518507520 * 18446744073709551616 + 5787125522518507520)
set_option maxRecDepth 100000 in
def roots_d21_20 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_20 : Lower dom_d21_20 roots_d21_20 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629700418014806016 * 18446744073709551616 + 4629700418014806016), 60, 62)] (by decide +kernel) (by decide +kernel) low_d23_22

def dom_d67_64 : Nat := (1229782938247303441 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_64 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_64 : Lower dom_d67_64 roots_d67_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1224997790627664128 * 18446744073709551616 + 0), 84, 92)] (by decide +kernel) (by decide +kernel) low_d75_72

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131751843889152 * 18446744073709551616 + 4919131751843889152), 56, 58)] (by decide +kernel) (by decide +kernel) low_d35_34

def dom_d25_24 : Nat := (6124895494649937920 * 18446744073709551616 + 6124895494649937920)
set_option maxRecDepth 100000 in
def roots_d25_24 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d25_24 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4294901760 * 18446744073709551616 + 4294901760), 16), (18446462603027742720, 48)]
theorem lowT_d25_24 : Lower dom_d35_34 roots_d35_34 (applyMoves isoMv_d25_24 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d35_34
theorem low_d25_24 : Lower dom_d25_24 roots_d25_24 goalT 4 :=
  lower_iso isoMv_d25_24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d25_24

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(26, 58), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 100), (70, 102), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [26, 28, 30, 30, 36, 38, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 98, 98, 104, 104, 106, 106]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [58, 92, 62, 94, 100, 102, 58, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 100, 102, 92, 108, 94, 110, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 100, 112, 102, 114, 108, 120, 110, 122]
def Sd1_0_mpG : Nat := 2 ^ 44 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 20
  | 6 => 48
  | 7 => 14
  | 8 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(4919131752989213764 * 18446744073709551616 + 4919131752989213764), (6124895494649937920 * 18446744073709551616 + 6124895494649937920), (6148909172119326800 * 18446744073709551616 + 6148820866244280320), (6148914689804861440 * 18446744073709551616 + 0), (5787213825698693120 * 18446744073709551616 + 0), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148820867591700480 * 18446744073709551616 + 6148820866244280320), (6148914691236517205 * 18446744073709551616 + 0), (5787213827046133840 * 18446744073709551616 + 0), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148820866244280320 * 18446744073709551616 + 0), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (6148820866244280320 * 18446744073709551616 + 6148820866244280320), (6124988953054433280 * 18446744073709551616 + 6124988951712235520), (6148820867675914240 * 18446744073709551616 + 0), (1426085120 * 18446744073709551616 + 6124988953138320640), (5787213827046133840 * 18446744073709551616 + 5787213827046133840), (4919131751843889152 * 18446744073709551616 + 4919131751843889152), (6148914691152302160 * 18446744073709551616 + 6148914689804861440), (4899916395719950336 * 18446744073709551616 + 4899916395719950336), (88305875046480 * 18446744073709551616 + 88305875046480), (4919056692995424256 * 18446744073709551616 + 4919056692995424256), (1431655765 * 18446744073709551616 + 1431655765), (93823560602965 * 18446744073709551616 + 93823560602965), (93823560602965 * 18446744073709551616 + 6148914691236517205), 6148914691236517205, (4919056694140731392 * 18446744073709551616 + 4919056694140731392), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (5787125522518507520 * 18446744073709551616 + 0), (24019196586579285 * 18446744073709551616 + 24019196586579285), (361700864190383365 * 18446744073709551616 + 361700864190383365), (6124895494649937920 * 18446744073709551616 + 0), (361700864190383365 * 18446744073709551616 + 6148914691236517205), (1431655765 * 18446744073709551616 + 6148914691236517205), (93824992236885 * 18446744073709551616 + 93824992236885), (361700865537824085 * 18446744073709551616 + 361700865537824085), (6124895493223874560 * 18446744073709551616 + 6124895493223874560)]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd1_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6, 7], [0, 8, 5, 6, 3], [0, 5, 9, 2, 3], [0, 8, 1, 10, 11], [0, 8, 1, 12, 3], [0, 8, 13, 9, 3], [0, 5, 14, 2, 11], [0, 1, 2, 11, 7]]
  | _ => []
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[15, 0, 16, 9, 11, 7], [0, 16, 5, 12, 14, 3], [17, 16, 1, 12, 11, 7], [0, 8, 5, 9, 3, 18], [0, 8, 5, 12, 9, 3], [0, 8, 1, 12, 11, 7], [19, 16, 1, 12, 11, 7], [0, 4, 5, 9, 18, 7], [0, 16, 1, 14, 3, 11], [0, 8, 1, 9, 3, 11], [0, 8, 1, 14, 11], [0, 8, 5, 10, 9, 11], [0, 8, 13, 9, 11, 7], [0, 16, 1, 12, 3, 7], [0, 5, 9, 2, 11, 7], [0, 16, 1, 10, 11, 7], [0, 8, 5, 6, 11, 7], [20, 0, 5, 9, 11, 7], [21, 16, 1, 12, 11, 7], [0, 8, 5, 12, 14, 11]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 16, 1, 14, 11, 7], [22, 0, 16, 1, 9, 11, 7], [0, 8, 1, 9, 11, 7], [0, 16, 5, 10, 9, 11, 7], [23, 17, 16, 5, 11, 7], [24, 0, 16, 5, 9, 11, 7], [25, 23, 0, 16, 5, 11], [0, 4, 16, 5, 9, 11, 7], [19, 16, 1, 9, 11, 7], [0, 16, 5, 14, 9, 3, 11], [22, 26, 16, 5, 9, 7], [22, 0, 8, 5, 9, 7], [0, 27, 8, 5, 9, 11, 7], [0, 28, 8, 5, 9, 11, 7], [0, 8, 5, 9, 3, 11], [29, 0, 16, 9, 11, 7], [0, 16, 5, 12, 14, 11, 7], [0, 8, 5, 12, 9, 11, 7], [25, 30, 0, 5, 9, 11], [17, 16, 1, 9, 11, 7], [21, 16, 5, 12, 9, 11, 7], [0, 16, 31, 1, 9, 11, 7], [0, 8, 16, 5, 9, 3, 11], [22, 0, 16, 1, 9, 7], [22, 26, 16, 5, 9, 11, 7], [0, 16, 1, 9, 3, 11, 7], [22, 17, 16, 5, 9, 7], [22, 0, 8, 5, 9, 11, 7], [17, 27, 16, 5, 9, 11, 7], [17, 16, 5, 12, 9, 11, 7], [22, 30, 0, 5, 9, 7], [0, 16, 1, 12, 11, 7], [0, 8, 5, 14, 9, 11], [23, 0, 8, 5, 11, 7], [0, 4, 8, 5, 9, 11, 7], [32, 0, 5, 9, 11, 7], [25, 0, 16, 1, 9, 11], [22, 23, 0, 16, 5, 7], [33, 0, 16, 5, 9, 11, 7], [32, 0, 8, 5, 9, 11, 7], [32, 0, 16, 5, 9, 11, 7], [0, 16, 5, 12, 9, 3, 7], [30, 17, 5, 9, 11, 7], [25, 22, 0, 16, 5, 9], [34, 0, 16, 5, 9, 11, 7], [0, 8, 5, 9, 11, 18, 7], [35, 0, 16, 5, 9, 11, 7], [0, 16, 36, 1, 9, 11, 7]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 16, 1, 9, 11, 7], [22, 0, 16, 5, 9, 11, 7], [26, 16, 5, 9, 11, 7], [0, 16, 5, 14, 9, 11, 7], [23, 0, 16, 5, 11, 7], [22, 0, 16, 5, 9, 7], [0, 8, 5, 9, 11, 7], [0, 16, 5, 12, 9, 11, 7], [0, 8, 16, 5, 9, 11, 7], [0, 27, 16, 5, 9, 11, 7], [17, 16, 5, 9, 11, 7], [0, 16, 5, 9, 3, 11, 7], [25, 0, 16, 5, 9, 11], [30, 0, 5, 9, 11, 7]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 16, 5, 9, 11, 7]]
  | _ => []
def Sd1_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd1_0_stT_L3
  | 4 => Sd1_0_stT_L4
  | 5 => Sd1_0_stT_L5
  | 6 => Sd1_0_stT_L6
  | 7 => Sd1_0_stT_L7
  | 8 => Sd1_0_stT_L8
  | _ => fun _ => []
def Sd1_0_SS (s j : Nat) : List Nat := ((Sd1_0_stT s (j / 64)).getD (j % 64) []).map Sd1_0_wireAt
def Sd1_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w))
theorem Sd1_0_SD_eq (s j : Nat) :
    Sd1_0_SD s j = (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w)) := rfl
def Sd1_0_htAt (s i : Nat) : Nat := hk 0 (Sd1_0_SS s i)
def Sd1_0_BM : Nat → Nat
  | 3 => 2
  | 4 => 13
  | 5 => 31
  | 6 => 73
  | 7 => 22
  | 8 => 2
  | _ => 1
def Sd1_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2, 2, 4, 5, 6, 7, 7, 8, 8]
  | _ => []
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 6, 6, 7, 9, 10, 10, 11, 12, 12, 13, 14, 15, 15, 17, 17, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 3, 6, 7, 9, 9, 10, 11, 11, 12, 14, 17, 17, 19, 20, 21, 22, 23, 23, 24, 25, 26, 28, 29, 29, 29, 32, 33, 33, 33, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 37, 39, 41, 41, 41, 42, 43, 43, 44, 44, 45, 45, 45]
  | 1 => [45, 45, 45, 46, 46, 46, 47, 48, 48]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 3, 3, 3, 3, 3, 4, 4, 5, 6, 8, 8, 10, 10, 12, 13, 13, 14, 14]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_btT : Nat → Nat → List Nat
  | 3 => Sd1_0_btT_L3
  | 4 => Sd1_0_btT_L4
  | 5 => Sd1_0_btT_L5
  | 6 => Sd1_0_btT_L6
  | 7 => Sd1_0_btT_L7
  | 8 => Sd1_0_btT_L8
  | _ => fun _ => []
def Sd1_0_btAt (s b : Nat) : Nat := (Sd1_0_btT s (b / 64)).getD (b % 64) 0
def Sd1_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_0_htAt s) (Sd1_0_NN s) h1 4 (Sd1_0_btAt s (h1 % Sd1_0_BM s))
def Sd1_0_idx (s : Nat) (zs : List Nat) : Nat := Sd1_0_idxH s (hk 0 zs)
def Sd1_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(540930, 0), (540932, 0), (4, 0), (524547, 0), (2, 0), (1134426063616, 0), (3, 0), (6, 0), (1342718466, 0), (554435074, 0), (1, 0), (524545, 0), (786690, 0), (819456, 0), (0, 0), (1048832, 0), (540928, 0), (1065217, 0), (1125122560, 0), (1108345344, 0), (1125138945, 0), (5, 0), (1107837440, 0), (1108361729, 0), (7, 0), (262403, 0), (839401984, 0), (554697216, 0), (786689, 0), (819457, 0), (73984, 0), (803073, 0), (1081600, 0), (1081601, 0), (1097984, 0), (41216, 0), (524546, 0), (1097985, 0), (57600, 0), (73985, 0), (24833, 0), (57601, 0), (786688, 0), (41217, 0), (8448, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 3 => 1
  | 4 => 13
  | 5 => 59
  | 6 => 140
  | 7 => 18
  | _ => 1
def Sd1_0_cpT_L3 : Nat → List Nat
  | 0 => [91172456562688]
  | _ => []
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [10123992498183, 14382350139397, 2794863525891, 10652645457928, 8519678754816, 14335299551234, 17587863027723, 19080832352262, 20405723136001, 61165862913, 5766858604548, 1599679692802, 7556659019782, 529517248513, 6021855969285, 12495660843015, 14779167277065, 292315660290, 2068031078402, 8633366085639, 16279201251329, 18840270929920, 16437039464458, 18270245552130]
  | _ => []
def Sd1_0_cpT_L5 : Nat → List Nat
  | 0 => [2098987663367, 3139341844500, 1370217250817, 1369647874066, 2911344918535, 410411270144, 1631854329858, 389053153294, 612325392386, 2580748042242, 1289227534338, 1337946865679, 687032827910, 1898913071125, 2804862025751, 734906875920, 3818846683162, 369058775053, 548409835521, 1291582767105, 2685623074817, 3670706159639, 1317952487426, 3079147487248, 3286986326024, 4221544169474, 4343026810886, 1876335656966, 2877794484230, 3953827577883, 1052217507859, 1811313328129, 3536842457094, 1421148553218, 3374138720259, 341185265667, 2894360281107, 1602585231364, 2395999502342, 3987128844308, 4057023643670, 4663404462095, 69724274689, 1345122598918, 3484254142471, 4196219944969, 250256818186, 1972961148942, 3148236062720, 4537966854146, 2921854861327, 2993081090050, 3232785367064, 3584614400025, 4422536331291, 172920340481, 1142156230676, 2128851697670, 3392087654406, 4632904007682, 3210782965778, 2683589623830, 2873298649094, 978957893633]
  | 1 => [3369091923989, 3893535506434, 1938631032834, 3995314225154, 4662136995850, 2604213141505, 3657027747846, 3879984824326, 113607311370, 1082153959425, 2445274382338, 3014271434758, 3244323504147, 635811725312, 3009668055054, 2548470448130, 3603599654933, 3645591388162, 840268382225, 1065550020612, 1856689143812, 2805582856196, 700391489551, 1376553598990, 2981794545676, 1638044860416, 2633240018951, 951599169546, 1709211779074, 91510407169, 3642270679046, 4612803461122, 845711343622, 916975583246, 2180211539984, 2343118700548, 4050719277057, 1794605056006, 294178586636, 1243985674243, 4427942920206, 2966250848262, 2160217161731, 4124105965570, 4181195030529, 4344840716290, 3466884874242, 220365651970, 1287519141909, 3876613980164, 854316875794, 1632507461648]
  | _ => []
def Sd1_0_cpT_L6 : Nat → List Nat
  | 0 => [108173918241, 263676821515, 587122278404, 795821735938, 1876599177232, 331192008718, 370180816935, 404303773724, 752323592209, 952243519490, 1364134592547, 1798579355654, 1884780167196, 738692104208, 473662357506, 1894777356325, 1908209876998, 70908116998, 152211423236, 358597591042, 405007761424, 1753818005537, 1291633360908, 1417138405391, 1625694076930, 1312775798786, 1456834674716, 1943250862094, 622240071686, 586852270086, 1134822293532, 1115086323714, 1445603246119, 861318348810, 1135141322763, 1579222040580, 1395113787428, 1407654625308, 1041914527758, 1674770972715, 1944890966018, 1452478496772, 506502250531, 885183086603, 1565400956942, 340312784898, 1141285060614, 1468432711691, 10246094854, 423865024540, 728983863302, 948158070788, 1242153418769, 1368553357318, 1185093910534, 774377766927, 973231030274, 938646175759, 1681167810564, 664064622606, 239948726288, 1818246119438, 714757177347, 1148977741858]
  | 1 => [1652669153292, 1946664501276, 206328365067, 1741064044550, 1889604993027, 153767182346, 489209266180, 1030108807172, 1677742112770, 426907336742, 112191864838, 1086440341541, 752036347904, 1266364973072, 982669328422, 1591762026534, 89876332550, 654703067138, 1493633269773, 1503044632592, 1847804035082, 2007726555180, 1312550617105, 108304924693, 163958095886, 1953485684771, 695261396998, 127792906246, 1071561179180, 1843009814534, 331610325030, 709046894606, 1261209255953, 273197563916, 365028638736, 1288793489414, 348783706114, 638866489346, 1155309174786, 1159252541455, 1645842006033, 178045648898, 906393157638, 737543716905, 1170220318721, 739657842731, 832303988739, 183280402443, 329666658310, 1419219107846, 214956245027, 896031260678, 1521644732431, 1875723747371, 1219221979152, 1471488786443, 1610904240131, 1627075772433, 1939323551782, 7799308317, 1807838478342, 1382197559336, 1531307491343, 1228583665670]
  | 2 => [1935913123846, 50053316623, 1208700305414, 1534976786439, 1812966146089, 1597391896590, 1610720280604, 1719509516321, 1895529840655, 1121869103120, 1288264548390, 961127055363, 1653443395613, 219672608804, 598452535300, 499651313702, 2001291640838, 256923729926, 6526140444, 193328447495, 1311092834333, 1095152304134, 1310646075398, 1687441899557, 1858481815569, 1932918390828, 1108937801743, 786330615810, 949478490133, 1333780217871, 339817529372, 360689696785, 453489590313, 942076657664, 1532918890507, 1264731095053, 356832182284, 633496076294, 637856579586, 853422506025, 77774127135, 1602277474306, 1648898080785, 1015203495968, 207601467407, 1487212707842, 1809411801090, 857768722434, 1065200779292, 1519398617094, 1960427585567, 181867773973, 1559226155012, 1826712715285, 22277783554, 1435725987882, 532947140619, 1436112125969, 1516457426954, 397081903108, 911410528271, 155531870210, 1934176419840, 300841631754]
  | 3 => [447084429352, 1148090187791, 1211018772484, 1053106241573, 1727357386786, 1963896799238, 152138481664, 1130557079554, 534775791631, 1468927901702, 685628456981, 1398869196802, 1939019595808, 1101592985612, 10074193935, 1002859724811, 1552480141323, 365200474118, 1303112450048, 521292021802, 1540048289798, 208373743650, 1129332146192, 1710328184849, 1293600555024, 815265873922, 1779686768642, 409712918564, 1943675469838, 78524645408, 574914232331, 1843372294150, 590160658447, 1017247432719, 1668250992642, 16431120401, 864267534351, 342873604124, 720014475266, 301006258178, 829820370946, 1519776956418, 1594007814176, 143128395797, 710356434961, 104192540674, 241523425317, 980153729026, 1042339135502, 664004919296, 1097046949894, 1134325006342, 59544371230, 80085123074, 228902305802, 289309786113, 659552796674, 766914658319, 1625997836292, 1544999993374, 1833138847746, 482747285510, 756381384714, 1320915304454]
  | 4 => [1401812680740, 1414867517468, 1430384607238, 1646337196034, 8493793282, 574581047300, 815307816962, 1767481606146, 1514206920720, 37831966724, 812302204959, 1180269019153, 1660077473793, 1729889435665, 1261347536902, 1683779092496, 1900917030918, 1960919105542, 931802513442, 58956578822, 770748710948, 1064744058891, 1007684550662]
  | _ => []
def Sd1_0_cpT_L7 : Nat → List Nat
  | 0 => [3939462021126, 8059498594314, 9714500435978, 12916539785230, 12016667066370, 15332600578058, 5819327971342, 1456243867652, 12605591191566, 4264300118020, 6107134427142, 13521180950534, 2414732181514, 3978486153230, 1275229765646, 8724752039950, 3230694440962, 6550930587658, 10192290185226, 9172575387652, 11632747347982, 1049104875534, 2854629474318, 5906146066446, 9690730790922, 2741142945802, 6069607858186, 7098464403466, 10344433319946, 15615651086340, 4190318690318, 12606927863814, 1479876083726, 2912675495950, 3611818459150]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 3 => Sd1_0_cpT_L3
  | 4 => Sd1_0_cpT_L4
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | 7 => Sd1_0_cpT_L7
  | _ => fun _ => []
def Sd1_0_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 9, 10, 11, 13, 15, 17, 19, 22, 24]
  | _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 5, 7, 10, 12, 15, 17, 22, 23, 25, 27, 30, 33, 35, 37, 37, 42, 46, 47, 50, 52, 55, 60, 61, 63, 65, 65, 66, 69, 72, 74, 76, 77, 79, 79, 79, 82, 83, 85, 86, 89, 91, 93, 93, 96, 101, 102, 105, 106, 107, 108, 108, 110, 111, 111, 114, 114, 116]
  | _ => []
def Sd1_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 5, 13, 13, 14, 17, 17, 18, 22, 25, 28, 29, 31, 31, 33, 33, 34, 36, 38, 41, 42, 45, 45, 46, 48, 48, 54, 55, 57, 59, 60, 60, 60, 62, 66, 69, 73, 74, 75, 76, 78, 80, 86, 86, 87, 90, 91, 94, 97, 99, 100, 105, 106, 107, 109, 111, 114, 114, 116, 118, 120, 121, 123, 125]
  | 1 => [127, 129, 133, 137, 138, 139, 141, 142, 143, 145, 146, 146, 149, 149, 152, 154, 155, 155, 158, 163, 164, 168, 170, 171, 172, 175, 175, 179, 182, 183, 184, 187, 187, 187, 189, 191, 194, 195, 198, 200, 202, 205, 206, 209, 211, 213, 216, 217, 218, 219, 221, 224, 225, 227, 229, 231, 235, 236, 237, 241, 244, 249, 251, 252]
  | 2 => [253, 254, 259, 260, 264, 265, 270, 273, 274, 275, 276, 278, 279]
  | _ => []
def Sd1_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 4, 6, 7, 9, 10, 12, 14, 16, 19, 21, 23, 25, 30, 31, 32, 32, 35]
  | _ => []
def Sd1_0_cbT : Nat → Nat → List Nat
  | 3 => Sd1_0_cbT_L3
  | 4 => Sd1_0_cbT_L4
  | 5 => Sd1_0_cbT_L5
  | 6 => Sd1_0_cbT_L6
  | 7 => Sd1_0_cbT_L7
  | _ => fun _ => []
def Sd1_0_cbAt (s b : Nat) : Nat := (Sd1_0_cbT s (b / 64)).getD (b % 64) 0
def Sd1_0_cpAt (s i : Nat) : Nat := (Sd1_0_cpT s (i / 64)).getD (i % 64) 0
def Sd1_0_cvAt (k : Nat) : Nat :=
  let e := (Sd1_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_2 roots_d3_2 7 s ws hint
  | 1 => checkCutEntry dom_d9_8 roots_d9_8 7 s ws hint
  | 2 => checkCutEntry dom_d5_4 roots_d5_4 6 s ws hint
  | 3 => checkCutEntry dom_d21_20 roots_d21_20 5 s ws hint
  | 4 => checkCutEntry dom_d67_64 roots_d67_64 5 s ws hint
  | 5 => checkCutEntry dom_d33_32 roots_d33_32 5 s ws hint
  | 6 => checkCutEntry dom_d25_24 roots_d25_24 4 s ws hint
  | 7 => checkCutEntry dom_d19_18 roots_d19_18 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_18 _ hc
  · contradiction
theorem Sd1_0_cutHit_sound {u ys} (h : Sd1_0_cutHit u ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := Sd1_0_cutHitH_sound h
def Sd1_0_symsG : List (List (Nat × Nat)) := []
theorem Sd1_0_symsG_ok : Sd1_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_0 == dom_d1_0) && (applyMoves ms Sd1_0_goalM == Sd1_0_goalM)) = true := by decide +kernel
def Sd1_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd1_0_xsG : List Nat := []
def Sd1_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd1_0_symsG cz (hk 0 cz)
def Sd1_0_oriC (zs : List Nat) : List Nat := capply dom_d1_0 Sd1_0_goalM (csel (ckeys Sd1_0_xsG Sd1_0_goalM zs) Sd1_0_netG) zs
def Sd1_0_ori (zs : List Nat) : List Nat := Sd1_0_oriP (Sd1_0_oriC zs)
theorem Sd1_0_ori_ok {u ys} (h : RunD dom_d1_0 Sd1_0_goalM u ys) : RunD dom_d1_0 Sd1_0_goalM u (Sd1_0_ori ys) :=
  pickMin_runD 0 (Sd1_0_oriC ys) (capply_runD (csel (ckeys Sd1_0_xsG Sd1_0_goalM ys) Sd1_0_netG) ys h) Sd1_0_symsG (Sd1_0_oriC ys) (hk 0 (Sd1_0_oriC ys)) Sd1_0_symsG_ok (capply_runD (csel (ckeys Sd1_0_xsG Sd1_0_goalM ys) Sd1_0_netG) ys h)
def Sd1_0_Z (s : Nat) := bar dom_d1_0 Sd1_0_goalM Sd1_0_pairsG Sd1_0_r1sG Sd1_0_r2sG Sd1_0_mpG Sd1_0_SD Sd1_0_SS Sd1_0_NN Sd1_0_htAt Sd1_0_idxH Sd1_0_ori 0 Sd1_0_pool6G Sd1_0_cutHitH s
theorem Sd1_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 0 i = true := by omega
theorem Sd1_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 1 i = true := by omega
theorem Sd1_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 3) 1 0 = true)
theorem Sd1_0_z4_0 : span (Sd1_0_Z 4) 4 0 = true := by decide +kernel
theorem Sd1_0_z4_1 : span (Sd1_0_Z 4) 4 4 = true := by decide +kernel
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 8 → Sd1_0_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_0_z4_0 i (by omega) (by omega) else span_ok Sd1_0_z4_1 i (by omega) (by omega))
theorem Sd1_0_z5_0 : span (Sd1_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_0_z5_1 : span (Sd1_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_0_z5_2 : span (Sd1_0_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_0_z5_3 : span (Sd1_0_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_0_z5_4 : span (Sd1_0_Z 5) 4 16 = true := by decide +kernel
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 20 → Sd1_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_0_z5_0 i (by omega) (by omega) else span_ok Sd1_0_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_0_z5_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd1_0_z5_3 i (by omega) (by omega) else span_ok Sd1_0_z5_4 i (by omega) (by omega))))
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
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 48 → Sd1_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 24 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd1_0_z6_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd1_0_z6_1 i (by omega) (by omega) else span_ok Sd1_0_z6_2 i (by omega) (by omega))) else (if h2 : i < 16 then span_ok Sd1_0_z6_3 i (by omega) (by omega) else (if h3 : i < 20 then span_ok Sd1_0_z6_4 i (by omega) (by omega) else span_ok Sd1_0_z6_5 i (by omega) (by omega)))) else (if h1 : i < 36 then (if h2 : i < 28 then span_ok Sd1_0_z6_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd1_0_z6_7 i (by omega) (by omega) else span_ok Sd1_0_z6_8 i (by omega) (by omega))) else (if h2 : i < 40 then span_ok Sd1_0_z6_9 i (by omega) (by omega) else (if h3 : i < 44 then span_ok Sd1_0_z6_10 i (by omega) (by omega) else span_ok Sd1_0_z6_11 i (by omega) (by omega)))))
theorem Sd1_0_z7_0 : span (Sd1_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd1_0_z7_1 : span (Sd1_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd1_0_z7_2 : span (Sd1_0_Z 7) 4 8 = true := by decide +kernel
theorem Sd1_0_z7_3 : span (Sd1_0_Z 7) 2 12 = true := by decide +kernel
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 14 → Sd1_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_0_z7_0 i (by omega) (by omega) else span_ok Sd1_0_z7_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_0_z7_2 i (by omega) (by omega) else span_ok Sd1_0_z7_3 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z8 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 8) 1 0 = true)
theorem Sd1_0_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd1_0_NN s, Sd1_0_Z s i = true := by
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
def Sd1_0_RootG (s : Nat) : Bool :=
  scr dom_d1_0 Sd1_0_goalM s Sd1_0_pool6G Sd1_0_xsM || Sd1_0_cutHit s (Sd1_0_ori Sd1_0_xsM) || found Sd1_0_SS Sd1_0_NN Sd1_0_idx s (Sd1_0_ori Sd1_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_rootChecked : span Sd1_0_RootG 4 5 = true := by decide +kernel
theorem Sd1_0_proper_failG : ∀ zs ∈ Sd1_0_xsM.sublists, zs ≠ Sd1_0_xsM → unorientedCov Sd1_0_pairsG zs = false := by decide +kernel
theorem Sd1_0_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d1_0 Sd1_0_goalM s Sd1_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_0_rootChecked s hmin (by omega)
  unfold Sd1_0_RootG at hr
  rw [scr_no Sd1_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_0_cutHit_sound hcut (Sd1_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_0_SD_eq (by decide +kernel) Sd1_0_ori_ok Sd1_0_cutHitH_sound Sd1_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_0_ori_ok h))
theorem Sd1_0_noCircuit : Lower dom_d1_0 roots_d1_0 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd1_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_0_proper_failG Sd1_0_noRunFull
theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 9 := Sd1_0_noCircuit

def dom_d5_1 : Nat := (723401728380766730 * 18446744073709551616 + 723401728380766730)
set_option maxRecDepth 100000 in
def roots_d5_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d5_1 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (18446744069414584320, 32)]
theorem lowT_d5_1 : Lower dom_d3_2 roots_d3_2 (applyMoves isoMv_d5_1 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d3_2
theorem low_d5_1 : Lower dom_d5_1 roots_d5_1 goalT 7 :=
  lower_iso isoMv_d5_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d5_1

def dom_d6_2 : Nat := (868082074056920076 * 18446744073709551616 + 868082074056920076)
set_option maxRecDepth 100000 in
def roots_d6_2 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d6_2 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d6_2 : Lower dom_d3_2 roots_d3_2 (applyMoves isoMv_d6_2 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d3_2
theorem low_d6_2 : Lower dom_d6_2 roots_d6_2 goalT 7 :=
  lower_iso isoMv_d6_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d6_2

def dom_d12_8 : Nat := (1080880403494997760 * 18446744073709551616 + 1080880403494997760)
set_option maxRecDepth 100000 in
def roots_d12_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d12_8 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d12_8 : Lower dom_d3_2 roots_d3_2 (applyMoves isoMv_d12_8 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d3_2
theorem low_d12_8 : Lower dom_d12_8 roots_d12_8 goalT 7 :=
  lower_iso isoMv_d12_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d12_8

def dom_d45_41 : Nat := (720586935495557120 * 18446744073709551616 + 720586935495557120)
set_option maxRecDepth 100000 in
def roots_d45_41 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d45_41 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((2863311530 * 18446744073709551616 + 2863311530), 31), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d45_41 : Lower dom_d15_14 roots_d15_14 (applyMoves isoMv_d45_41 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_14
theorem low_d45_41 : Lower dom_d45_41 roots_d45_41 goalT 4 :=
  lower_iso isoMv_d45_41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d45_41

def dom_d37_33 : Nat := (723401728212336640 * 18446744073709551616 + 723401728212336640)
set_option maxRecDepth 100000 in
def roots_d37_33 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_33 : Lower dom_d37_33 roots_d37_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((720586935495557120 * 18446744073709551616 + 720586935495557120), 51, 59)] (by decide +kernel) (by decide +kernel) low_d45_41

def dom_d36_32 : Nat := (1085102592318504960 * 18446744073709551616 + 1085102592318504960)
set_option maxRecDepth 100000 in
def roots_d36_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d36_32 : Lower dom_d36_32 roots_d36_32 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((723401728212336640 * 18446744073709551616 + 723401728212336640), 98, 99)] (by decide +kernel) (by decide +kernel) low_d37_33

def dom_d69_65 : Nat := (723401728380766730 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_65 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d69_65 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (18446744069414584320, 32)]
theorem lowT_d69_65 : Lower dom_d35_34 roots_d35_34 (applyMoves isoMv_d69_65 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d35_34
theorem low_d69_65 : Lower dom_d69_65 roots_d69_65 goalT 4 :=
  lower_iso isoMv_d69_65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d69_65

def dom_d23_19 : Nat := (578712552251850752 * 18446744073709551616 + 578712552251850752)
set_option maxRecDepth 100000 in
def roots_d23_19 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_19 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d23_19 : Lower dom_d15_14 roots_d15_14 (applyMoves isoMv_d23_19 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_14
theorem low_d23_19 : Lower dom_d23_19 roots_d23_19 goalT 4 :=
  lower_iso isoMv_d23_19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_19

def dom_d21_17 : Nat := (723390690314813440 * 18446744073709551616 + 723390690314813440)
set_option maxRecDepth 100000 in
def roots_d21_17 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_17 : Lower dom_d21_17 roots_d21_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578712552251850752 * 18446744073709551616 + 578712552251850752), 57, 59)] (by decide +kernel) (by decide +kernel) low_d23_19

def dom_d20_16 : Nat := (1085086035472220160 * 18446744073709551616 + 1085086035472220160)
set_option maxRecDepth 100000 in
def roots_d20_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d20_16 : Lower dom_d20_16 roots_d20_16 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((723390690314813440 * 18446744073709551616 + 723390690314813440), 88, 89)] (by decide +kernel) (by decide +kernel) low_d21_17

def dom_d78_74 : Nat := (864704322795998208 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d78_74 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d78_74 : List (Nat × Nat) := [((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((2863311530 * 18446744073709551616 + 2863311530), 31), (12297829382473034410, 63), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d78_74 : Lower dom_d15_14 roots_d15_14 (applyMoves isoMv_d78_74 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_14
theorem low_d78_74 : Lower dom_d78_74 roots_d78_74 goalT 4 :=
  lower_iso isoMv_d78_74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d78_74

def dom_d70_66 : Nat := (868082074056920076 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d70_66 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d70_66 : Lower dom_d70_66 roots_d70_66 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((864704322795998208 * 18446744073709551616 + 0), 83, 91)] (by decide +kernel) (by decide +kernel) low_d78_74

def dom_d68_64 : Nat := (1085102592571150095 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d68_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d68_64 : Lower dom_d68_64 roots_d68_64 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((868082074056920076 * 18446744073709551616 + 0), 97, 99)] (by decide +kernel) (by decide +kernel) low_d70_66

def dom_d28_24 : Nat := (1080863910820577280 * 18446744073709551616 + 1080863910820577280)
set_option maxRecDepth 100000 in
def roots_d28_24 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d28_24 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d28_24 : Lower dom_d35_34 roots_d35_34 (applyMoves isoMv_d28_24 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d35_34
theorem low_d28_24 : Lower dom_d28_24 roots_d28_24 goalT 4 :=
  lower_iso isoMv_d28_24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d28_24

def dom_d38_34 : Nat := (868082073854803968 * 18446744073709551616 + 868082073854803968)
set_option maxRecDepth 100000 in
def roots_d38_34 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d38_34 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d38_34 : Lower dom_d35_34 roots_d35_34 (applyMoves isoMv_d38_34 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d35_34
theorem low_d38_34 : Lower dom_d38_34 roots_d38_34 goalT 4 :=
  lower_iso isoMv_d38_34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d38_34

def dom_d4_0 : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
set_option maxRecDepth 100000 in
def roots_d4_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd4_0_pairsG : List (Nat × Nat) := [(25, 89), (26, 58), (27, 59), (27, 91), (35, 99), (42, 58), (43, 59), (43, 107), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (67, 99), (73, 89), (75, 91), (75, 107), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (88, 89), (88, 120), (90, 91), (90, 122), (96, 112), (97, 99), (97, 113), (98, 99), (98, 114), (104, 120), (105, 107), (105, 121), (106, 107), (106, 122)]
set_option maxRecDepth 100000 in
def Sd4_0_r1sG : List Nat := [25, 26, 27, 27, 35, 42, 43, 43, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 67, 73, 75, 75, 80, 81, 81, 82, 83, 83, 88, 88, 90, 90, 96, 97, 97, 98, 98, 104, 105, 105, 106, 106]
set_option maxRecDepth 100000 in
def Sd4_0_r2sG : List Nat := [89, 58, 59, 91, 99, 58, 59, 107, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 99, 89, 91, 107, 112, 89, 113, 114, 91, 115, 89, 120, 91, 122, 112, 99, 113, 99, 114, 120, 107, 121, 107, 122]
def Sd4_0_mpG : Nat := 2 ^ 42 - 1
set_option maxRecDepth 100000 in
def Sd4_0_pool6G : List Nat := []
def Sd4_0_xsM : List Nat := roots_d4_0.map (· &&& dom_d4_0)
def Sd4_0_goalM : Nat := goalT &&& dom_d4_0
def Sd4_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 7
  | 6 => 10
  | 7 => 3
  | 8 => 1
  | _ => 0
def Sd4_0_dictT : Nat → List Nat
  | 0 => [(723401728380766730 * 18446744073709551616 + 0), (868082073854803968 * 18446744073709551616 + 868082073854803968), (1080863910820577280 * 18446744073709551616 + 1080863910820577280), (1085086035219578880 * 18446744073709551616 + 0), (1085086035472220160 * 18446744073709551616 + 1085086035472220160), (1085102592318504960 * 18446744073709551616 + 0), (1080880403494997760 * 18446744073709551616 + 1080880403494997760), (1085086035219578880 * 18446744073709551616 + 1085086035219578880), (1085086035472220160 * 18446744073709551616 + 0), (723401728380766730 * 18446744073709551616 + 723401728380766730), (1085102592571150095 * 18446744073709551616 + 0), (13245679143948 * 18446744073709551616 + 868082074056920076), (1085102592318504960 * 18446744073709551616 + 1085102592318504960), (868082074056920076 * 18446744073709551616 + 868082074056920076), (16557098929935 * 18446744073709551616 + 16557098929935), (16557098929935 * 18446744073709551616 + 1085102592571150095), (361700864190383365 * 18446744073709551616 + 1085102592571150095), 1085102592571150095, (723390690314813440 * 18446744073709551616 + 0), (252645135 * 18446744073709551616 + 252645135)]
  | _ => []
def Sd4_0_wireAt (i : Nat) : Nat := (Sd4_0_dictT (i / 64)).getD (i % 64) 0
def Sd4_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd4_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 4, 5], [0, 1, 6, 7, 8], [9, 1, 2, 3, 10]]
  | _ => []
def Sd4_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[11, 9, 6, 4, 12, 10], [9, 1, 2, 7, 10], [9, 13, 6, 7, 8, 5], [0, 1, 6, 8, 4, 12], [9, 13, 2, 3, 12, 10], [9, 1, 6, 8, 4, 5], [0, 1, 2, 4, 12, 10]]
  | _ => []
def Sd4_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[14, 0, 13, 6, 12, 10], [0, 13, 6, 7, 4, 12, 10], [9, 13, 2, 7, 12, 10], [9, 1, 2, 4, 12, 10], [9, 13, 6, 7, 4, 5, 10], [15, 9, 13, 6, 4, 12, 10], [16, 13, 6, 4, 12, 10], [17, 14, 9, 13, 6, 12], [9, 13, 6, 3, 4, 12, 10], [18, 0, 13, 6, 4, 12, 10]]
  | _ => []
def Sd4_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[9, 13, 6, 8, 4, 12, 10], [9, 1, 6, 4, 12, 10], [19, 9, 13, 6, 4, 10]]
  | _ => []
def Sd4_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[9, 13, 6, 4, 12, 10]]
  | _ => []
def Sd4_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd4_0_stT_L3
  | 4 => Sd4_0_stT_L4
  | 5 => Sd4_0_stT_L5
  | 6 => Sd4_0_stT_L6
  | 7 => Sd4_0_stT_L7
  | 8 => Sd4_0_stT_L8
  | _ => fun _ => []
def Sd4_0_SS (s j : Nat) : List Nat := ((Sd4_0_stT s (j / 64)).getD (j % 64) []).map Sd4_0_wireAt
def Sd4_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd4_0_SS s j).map (fun w => (w, projBit Sd4_0_r1sG w, projBit Sd4_0_r2sG w))
theorem Sd4_0_SD_eq (s j : Nat) :
    Sd4_0_SD s j = (Sd4_0_SS s j).map (fun w => (w, projBit Sd4_0_r1sG w, projBit Sd4_0_r2sG w)) := rfl
def Sd4_0_htAt (s i : Nat) : Nat := hk 0 (Sd4_0_SS s i)
def Sd4_0_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 11
  | 6 => 16
  | 7 => 5
  | 8 => 2
  | _ => 1
def Sd4_0_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd4_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2]
  | _ => []
def Sd4_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 3, 3, 3, 5, 5, 5]
  | _ => []
def Sd4_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4, 6, 7, 7, 9, 10]
  | _ => []
def Sd4_0_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1]
  | _ => []
def Sd4_0_btT_L8 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd4_0_btT : Nat → Nat → List Nat
  | 3 => Sd4_0_btT_L3
  | 4 => Sd4_0_btT_L4
  | 5 => Sd4_0_btT_L5
  | 6 => Sd4_0_btT_L6
  | 7 => Sd4_0_btT_L7
  | 8 => Sd4_0_btT_L8
  | _ => fun _ => []
def Sd4_0_btAt (s b : Nat) : Nat := (Sd4_0_btT s (b / 64)).getD (b % 64) 0
def Sd4_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd4_0_htAt s) (Sd4_0_NN s) h1 4 (Sd4_0_btAt s (h1 % Sd4_0_BM s))
def Sd4_0_idx (s : Nat) (zs : List Nat) : Nat := Sd4_0_idxH s (hk 0 zs)
def Sd4_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(4, 0), (1, 0), (8, 0), (859547894528, 0), (540928, 0), (1065222, 0), (587743744, 0), (3, 0), (819459, 0), (786688, 0), (2, 0), (5, 0), (839664130, 0), (604520961, 0), (0, 0), (1048835, 0), (7, 0), (803074, 0), (819457, 0), (57600, 0), (57601, 0), (1048834, 0), (1048833, 0), (540929, 0), (1097984, 0), (57602, 0), (1081601, 0), (1097986, 0)]
  | _ => []
def Sd4_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 8
  | 6 => 19
  | 7 => 6
  | _ => 1
def Sd4_0_cpT_L4 : Nat → List Nat
  | 0 => [13679569010688, 15798876635137, 20431243509762, 31985045995523]
  | _ => []
def Sd4_0_cpT_L5 : Nat → List Nat
  | 0 => [13308578824206, 460219678724, 8057980846092, 1044921974785, 10086955352077, 13573111414799, 3657409757192, 5030663946249, 6051429810186, 21736946466831, 553832415237, 1680434200582, 2027310546951, 6210507964427, 16202172661776]
  | _ => []
def Sd4_0_cpT_L6 : Nat → List Nat
  | 0 => [1418741219349, 1267487408148, 1995720884248, 9001884844059, 502324527121, 1483785895937, 1526573694983, 3938264416265, 889364152329, 1063798767633, 1647877226519, 2851085615119, 4959218040846, 6868079542272, 5157672583183, 1032844673043, 1548347047958, 307625590793, 2623530532875, 1425807835147, 5603612098574, 8255175524379, 3221632516121, 1849854787591, 5101368377367, 614608928776, 1160330018836, 3063549394945, 327795277841, 4935775223834, 5141385838596, 1175488954375, 3229162668055, 4171583193088, 687061401618, 2941126508555]
  | _ => []
def Sd4_0_cpT_L7 : Nat → List Nat
  | 0 => [4786108563466, 2483274579978, 3270674874375, 9131228856330, 7198553669646, 17744771743758, 346525401089, 32816212213767, 1078341206030, 2462336679946, 5887111987201]
  | _ => []
def Sd4_0_cpT : Nat → Nat → List Nat
  | 4 => Sd4_0_cpT_L4
  | 5 => Sd4_0_cpT_L5
  | 6 => Sd4_0_cpT_L6
  | 7 => Sd4_0_cpT_L7
  | _ => fun _ => []
def Sd4_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 3, 4]
  | _ => []
def Sd4_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 6, 10, 11, 13, 15]
  | _ => []
def Sd4_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 7, 8, 12, 14, 15, 16, 17, 19, 22, 23, 25, 28, 31, 34, 35, 36]
  | _ => []
def Sd4_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 4, 6, 6, 8, 11]
  | _ => []
def Sd4_0_cbT : Nat → Nat → List Nat
  | 4 => Sd4_0_cbT_L4
  | 5 => Sd4_0_cbT_L5
  | 6 => Sd4_0_cbT_L6
  | 7 => Sd4_0_cbT_L7
  | _ => fun _ => []
def Sd4_0_cbAt (s b : Nat) : Nat := (Sd4_0_cbT s (b / 64)).getD (b % 64) 0
def Sd4_0_cpAt (s i : Nat) : Nat := (Sd4_0_cpT s (i / 64)).getD (i % 64) 0
def Sd4_0_cvAt (k : Nat) : Nat :=
  let e := (Sd4_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd4_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_1 roots_d5_1 7 s ws hint
  | 1 => checkCutEntry dom_d6_2 roots_d6_2 7 s ws hint
  | 2 => checkCutEntry dom_d12_8 roots_d12_8 7 s ws hint
  | 3 => checkCutEntry dom_d36_32 roots_d36_32 6 s ws hint
  | 4 => checkCutEntry dom_d69_65 roots_d69_65 4 s ws hint
  | 5 => checkCutEntry dom_d20_16 roots_d20_16 6 s ws hint
  | 6 => checkCutEntry dom_d68_64 roots_d68_64 6 s ws hint
  | 7 => checkCutEntry dom_d28_24 roots_d28_24 4 s ws hint
  | 8 => checkCutEntry dom_d38_34 roots_d38_34 4 s ws hint
  | _ => false
def Sd4_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd4_0_cpAt s) (fun k => Sd4_0_checkCutByIdx s ws (Sd4_0_cvAt k)) (h1 / Sd4_0_CM s) 12
    (Sd4_0_cbAt s (h1 % Sd4_0_CM s)) (Sd4_0_cbAt s (h1 % Sd4_0_CM s + 1))
def Sd4_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd4_0_cutHitH s (hk 0 ws) ws
theorem Sd4_0_cutHitH_sound {u ys} (h : Sd4_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d4_0 Sd4_0_goalM u ys := by
  unfold Sd4_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd4_0_checkCutByIdx u ys (Sd4_0_cvAt k) = true := hk1
  unfold Sd4_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d20_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d28_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d38_34 _ hc
  · contradiction
theorem Sd4_0_cutHit_sound {u ys} (h : Sd4_0_cutHit u ys = true) : ¬ RunD dom_d4_0 Sd4_0_goalM u ys := Sd4_0_cutHitH_sound h
def Sd4_0_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4294901760 * 18446744073709551616 + 4294901760), 16)], [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18446744069414584320, 32)], [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), (18446462603027742720, 48), ((4294901760 * 18446744073709551616 + 4294901760), 16)], [((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((4294901760 * 18446744073709551616 + 4294901760), 16), (18446462603027742720, 48)], [((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), (18446462603027742720, 48)]]
theorem Sd4_0_symsG_ok : Sd4_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_0 == dom_d4_0) && (applyMoves ms Sd4_0_goalM == Sd4_0_goalM)) = true := by decide +kernel
def Sd4_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd4_0_xsG : List Nat := []
def Sd4_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd4_0_symsG cz (hk 0 cz)
def Sd4_0_oriC (zs : List Nat) : List Nat := capply dom_d4_0 Sd4_0_goalM (csel (ckeys Sd4_0_xsG Sd4_0_goalM zs) Sd4_0_netG) zs
def Sd4_0_ori (zs : List Nat) : List Nat := Sd4_0_oriP (Sd4_0_oriC zs)
theorem Sd4_0_ori_ok {u ys} (h : RunD dom_d4_0 Sd4_0_goalM u ys) : RunD dom_d4_0 Sd4_0_goalM u (Sd4_0_ori ys) :=
  pickMin_runD 0 (Sd4_0_oriC ys) (capply_runD (csel (ckeys Sd4_0_xsG Sd4_0_goalM ys) Sd4_0_netG) ys h) Sd4_0_symsG (Sd4_0_oriC ys) (hk 0 (Sd4_0_oriC ys)) Sd4_0_symsG_ok (capply_runD (csel (ckeys Sd4_0_xsG Sd4_0_goalM ys) Sd4_0_netG) ys h)
def Sd4_0_Z (s : Nat) := bar dom_d4_0 Sd4_0_goalM Sd4_0_pairsG Sd4_0_r1sG Sd4_0_r2sG Sd4_0_mpG Sd4_0_SD Sd4_0_SS Sd4_0_NN Sd4_0_htAt Sd4_0_idxH Sd4_0_ori 0 Sd4_0_pool6G Sd4_0_cutHitH s
theorem Sd4_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 0 i = true := by omega
theorem Sd4_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 1 i = true := by omega
theorem Sd4_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd4_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd4_0_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_z4 : ∀ i, 0 ≤ i → i < 3 → Sd4_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd4_0_Z 4) 3 0 = true)
theorem Sd4_0_z5_0 : span (Sd4_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd4_0_z5_1 : span (Sd4_0_Z 5) 3 4 = true := by decide +kernel
theorem Sd4_0_z5 : ∀ i, 0 ≤ i → i < 7 → Sd4_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd4_0_z5_0 i (by omega) (by omega) else span_ok Sd4_0_z5_1 i (by omega) (by omega))
theorem Sd4_0_z6_0 : span (Sd4_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd4_0_z6_1 : span (Sd4_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd4_0_z6_2 : span (Sd4_0_Z 6) 2 8 = true := by decide +kernel
theorem Sd4_0_z6 : ∀ i, 0 ≤ i → i < 10 → Sd4_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd4_0_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd4_0_z6_1 i (by omega) (by omega) else span_ok Sd4_0_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_z7 : ∀ i, 0 ≤ i → i < 3 → Sd4_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd4_0_Z 7) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_z8 : ∀ i, 0 ≤ i → i < 1 → Sd4_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd4_0_Z 8) 1 0 = true)
theorem Sd4_0_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd4_0_NN s, Sd4_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd4_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z8 i (Nat.zero_le i) hi
def Sd4_0_RootG (s : Nat) : Bool :=
  scr dom_d4_0 Sd4_0_goalM s Sd4_0_pool6G Sd4_0_xsM || Sd4_0_cutHit s (Sd4_0_ori Sd4_0_xsM) || found Sd4_0_SS Sd4_0_NN Sd4_0_idx s (Sd4_0_ori Sd4_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_rootChecked : span Sd4_0_RootG 4 5 = true := by decide +kernel
theorem Sd4_0_proper_failG : ∀ zs ∈ Sd4_0_xsM.sublists, zs ≠ Sd4_0_xsM → unorientedCov Sd4_0_pairsG zs = false := by decide +kernel
theorem Sd4_0_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d4_0 Sd4_0_goalM s Sd4_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd4_0_rootChecked s hmin (by omega)
  unfold Sd4_0_RootG at hr
  rw [scr_no Sd4_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd4_0_cutHit_sound hcut (Sd4_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd4_0_SD_eq (by decide +kernel) Sd4_0_ori_ok Sd4_0_cutHitH_sound Sd4_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd4_0_ori_ok h))
theorem Sd4_0_noCircuit : Lower dom_d4_0 roots_d4_0 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd4_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd4_0_proper_failG Sd4_0_noRunFull
theorem low_d4_0 : Lower dom_d4_0 roots_d4_0 goalT 9 := Sd4_0_noCircuit

def dom_d2_2 : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
set_option maxRecDepth 100000 in
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 90, 91)] (by decide +kernel) (by decide +kernel) low_d3_2

def dom_d15_11 : Nat := (576469548530665472 * 18446744073709551616 + 576469548530665472)
set_option maxRecDepth 100000 in
def roots_d15_11 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_11 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d15_11 : Lower dom_d15_14 roots_d15_14 (applyMoves isoMv_d15_11 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_14
theorem low_d15_11 : Lower dom_d15_11 roots_d15_11 goalT 4 :=
  lower_iso isoMv_d15_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_11

def dom_d13_9 : Nat := (720586935663331840 * 18446744073709551616 + 720586935663331840)
set_option maxRecDepth 100000 in
def roots_d13_9 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_9 : Lower dom_d13_9 roots_d13_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((576469548530665472 * 18446744073709551616 + 576469548530665472), 57, 59)] (by decide +kernel) (by decide +kernel) low_d15_11

def dom_d41_41 : Nat := (12249977903424471040 * 18446744073709551616 + 12249977903424471040)
set_option maxRecDepth 100000 in
def roots_d41_41 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d41_41 : Lower dom_d41_41 roots_d41_41 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11529390967928913920 * 18446744073709551616 + 11529390967928913920), 105, 109)] (by decide +kernel) (by decide +kernel) low_d45_41

def dom_d15_15 : Nat := (9223512776490647552 * 18446744073709551616 + 9223512776490647552)
set_option maxRecDepth 100000 in
def roots_d15_15 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_15_pairsG : List (Nat × Nat) := [(31, 63), (31, 95), (47, 63), (47, 111), (79, 95), (79, 111)]
set_option maxRecDepth 100000 in
def Sd15_15_r1sG : List Nat := [31, 31, 47, 47, 79, 79]
set_option maxRecDepth 100000 in
def Sd15_15_r2sG : List Nat := [63, 95, 63, 111, 95, 111]
def Sd15_15_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_15_pool6G : List Nat := []
def Sd15_15_xsM : List Nat := roots_d15_15.map (· &&& dom_d15_15)
def Sd15_15_goalM : Nat := goalT &&& dom_d15_15
def Sd15_15_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_15_dictT : Nat → List Nat
  | 0 => [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (9223512774343131136 * 18446744073709551616 + 9223512774343131136), (9223512776490647552 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_15_wireAt (i : Nat) : Nat := (Sd15_15_dictT (i / 64)).getD (i % 64) 0
def Sd15_15_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_15_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_15_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_15_stT_L2
  | 3 => Sd15_15_stT_L3
  | _ => fun _ => []
def Sd15_15_SS (s j : Nat) : List Nat := ((Sd15_15_stT s (j / 64)).getD (j % 64) []).map Sd15_15_wireAt
def Sd15_15_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_15_SS s j).map (fun w => (w, projBit Sd15_15_r1sG w, projBit Sd15_15_r2sG w))
theorem Sd15_15_SD_eq (s j : Nat) :
    Sd15_15_SD s j = (Sd15_15_SS s j).map (fun w => (w, projBit Sd15_15_r1sG w, projBit Sd15_15_r2sG w)) := rfl
def Sd15_15_htAt (s i : Nat) : Nat := hk 0 (Sd15_15_SS s i)
def Sd15_15_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_15_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_15_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_15_btT : Nat → Nat → List Nat
  | 2 => Sd15_15_btT_L2
  | 3 => Sd15_15_btT_L3
  | _ => fun _ => []
def Sd15_15_btAt (s b : Nat) : Nat := (Sd15_15_btT s (b / 64)).getD (b % 64) 0
def Sd15_15_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_15_htAt s) (Sd15_15_NN s) h1 4 (Sd15_15_btAt s (h1 % Sd15_15_BM s))
def Sd15_15_idx (s : Nat) (zs : List Nat) : Nat := Sd15_15_idxH s (hk 0 zs)
def Sd15_15_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_15_CM : Nat → Nat
  | _ => 1
def Sd15_15_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_15_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_15_cbAt (s b : Nat) : Nat := (Sd15_15_cbT s (b / 64)).getD (b % 64) 0
def Sd15_15_cpAt (s i : Nat) : Nat := (Sd15_15_cpT s (i / 64)).getD (i % 64) 0
def Sd15_15_cvAt (k : Nat) : Nat :=
  let e := (Sd15_15_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_15_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_15_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_15_cpAt s) (fun k => Sd15_15_checkCutByIdx s ws (Sd15_15_cvAt k)) (h1 / Sd15_15_CM s) 12
    (Sd15_15_cbAt s (h1 % Sd15_15_CM s)) (Sd15_15_cbAt s (h1 % Sd15_15_CM s + 1))
def Sd15_15_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_15_cutHitH s (hk 0 ws) ws
theorem Sd15_15_cutHitH_sound {u ys} (h : Sd15_15_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_15 Sd15_15_goalM u ys := by
  unfold Sd15_15_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_15_checkCutByIdx u ys (Sd15_15_cvAt k) = true := hk1
  unfold Sd15_15_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_15_cutHit_sound {u ys} (h : Sd15_15_cutHit u ys = true) : ¬ RunD dom_d15_15 Sd15_15_goalM u ys := Sd15_15_cutHitH_sound h
def Sd15_15_symsG : List (List (Nat × Nat)) := []
theorem Sd15_15_symsG_ok : Sd15_15_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_15 == dom_d15_15) && (applyMoves ms Sd15_15_goalM == Sd15_15_goalM)) = true := by decide +kernel
def Sd15_15_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_15_xsG : List Nat := [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (9223512774343131136 * 18446744073709551616 + 9223512774343131136), (9223512776490647552 * 18446744073709551616 + 0)]
def Sd15_15_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_15_symsG cz (hk 0 cz)
def Sd15_15_oriC (zs : List Nat) : List Nat := capply dom_d15_15 Sd15_15_goalM (csel (ckeys Sd15_15_xsG Sd15_15_goalM zs) Sd15_15_netG) zs
def Sd15_15_ori (zs : List Nat) : List Nat := Sd15_15_oriP (Sd15_15_oriC zs)
theorem Sd15_15_ori_ok {u ys} (h : RunD dom_d15_15 Sd15_15_goalM u ys) : RunD dom_d15_15 Sd15_15_goalM u (Sd15_15_ori ys) :=
  pickMin_runD 0 (Sd15_15_oriC ys) (capply_runD (csel (ckeys Sd15_15_xsG Sd15_15_goalM ys) Sd15_15_netG) ys h) Sd15_15_symsG (Sd15_15_oriC ys) (hk 0 (Sd15_15_oriC ys)) Sd15_15_symsG_ok (capply_runD (csel (ckeys Sd15_15_xsG Sd15_15_goalM ys) Sd15_15_netG) ys h)
def Sd15_15_Z (s : Nat) := bar dom_d15_15 Sd15_15_goalM Sd15_15_pairsG Sd15_15_r1sG Sd15_15_r2sG Sd15_15_mpG Sd15_15_SD Sd15_15_SS Sd15_15_NN Sd15_15_htAt Sd15_15_idxH Sd15_15_ori 0 Sd15_15_pool6G Sd15_15_cutHitH s
theorem Sd15_15_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_15_Z 0 i = true := by omega
theorem Sd15_15_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_15_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_15_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_15_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_15_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_15_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_15_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_15_Z 3) 1 0 = true)
theorem Sd15_15_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_15_NN s, Sd15_15_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_15_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_15_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_15_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_15_z3 i (Nat.zero_le i) hi
def Sd15_15_RootG (s : Nat) : Bool :=
  scr dom_d15_15 Sd15_15_goalM s Sd15_15_pool6G Sd15_15_xsM || Sd15_15_cutHit s (Sd15_15_ori Sd15_15_xsM) || found Sd15_15_SS Sd15_15_NN Sd15_15_idx s (Sd15_15_ori Sd15_15_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_15_rootChecked : span Sd15_15_RootG 2 2 = true := by decide +kernel
theorem Sd15_15_proper_failG : ∀ zs ∈ Sd15_15_xsM.sublists, zs ≠ Sd15_15_xsM → unorientedCov Sd15_15_pairsG zs = false := by decide +kernel
theorem Sd15_15_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_15 Sd15_15_goalM s Sd15_15_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_15_rootChecked s hmin (by omega)
  unfold Sd15_15_RootG at hr
  rw [scr_no Sd15_15_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_15_cutHit_sound hcut (Sd15_15_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_15_SD_eq (by decide +kernel) Sd15_15_ori_ok Sd15_15_cutHitH_sound Sd15_15_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_15_ori_ok h))
theorem Sd15_15_noCircuit : Lower dom_d15_15 roots_d15_15 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_15_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_15_proper_failG Sd15_15_noRunFull
theorem low_d15_15 : Lower dom_d15_15 roots_d15_15 goalT 4 := Sd15_15_noCircuit

def dom_d13_13 : Nat := (11529390970613309440 * 18446744073709551616 + 11529390970613309440)
set_option maxRecDepth 100000 in
def roots_d13_13 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_13 : Lower dom_d13_13 roots_d13_13 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 61, 63)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d9_9 : Nat := (12249977906276641280 * 18446744073709551616 + 12249977906276641280)
set_option maxRecDepth 100000 in
def roots_d9_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd9_9_pairsG : List (Nat × Nat) := [(25, 89), (27, 59), (27, 91), (29, 93), (31, 63), (31, 95), (43, 59), (43, 107), (45, 109), (47, 63), (47, 111), (57, 59), (57, 121), (61, 63), (61, 125), (73, 89), (75, 91), (75, 107), (77, 93), (77, 109), (79, 95), (79, 111), (105, 107), (105, 109), (105, 121)]
set_option maxRecDepth 100000 in
def Sd9_9_r1sG : List Nat := [25, 27, 27, 29, 31, 31, 43, 43, 45, 47, 47, 57, 57, 61, 61, 73, 75, 75, 77, 77, 79, 79, 105, 105, 105]
set_option maxRecDepth 100000 in
def Sd9_9_r2sG : List Nat := [89, 59, 91, 93, 63, 95, 59, 107, 109, 63, 111, 59, 121, 63, 125, 89, 91, 107, 93, 109, 95, 111, 107, 109, 121]
def Sd9_9_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd9_9_pool6G : List Nat := []
def Sd9_9_xsM : List Nat := roots_d9_9.map (· &&& dom_d9_9)
def Sd9_9_goalM : Nat := goalT &&& dom_d9_9
def Sd9_9_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd9_9_dictT : Nat → List Nat
  | 0 => [(9799982325021313024 * 18446744073709551616 + 9799982325021313024), (11529390970613309440 * 18446744073709551616 + 11529390970613309440), (12249790989299875840 * 18446744073709551616 + 0), (12249977903424471040 * 18446744073709551616 + 12249790986447749120), (9799982325021313024 * 18446744073709551616 + 9799832791439900672), (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12249977906276641280 * 18446744073709551616 + 0), (12249977906276641280 * 18446744073709551616 + 12249790989299875840), (186916976765440 * 18446744073709551616 + 186916976765440), 12249977906276641280]
  | _ => []
def Sd9_9_wireAt (i : Nat) : Nat := (Sd9_9_dictT (i / 64)).getD (i % 64) 0
def Sd9_9_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd9_9_stT_L4 : Nat → List (List Nat)
  | 0 => [[4, 1, 5, 6, 7], [0, 1, 2, 6, 8], [0, 1, 5, 3, 7]]
  | _ => []
def Sd9_9_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 5, 6, 7], [9, 0, 1, 6, 7], [10, 0, 1, 5, 6, 7], [0, 1, 5, 6, 7, 8], [10, 0, 1, 5, 6], [0, 1, 2, 5, 6, 7]]
  | _ => []
def Sd9_9_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 6, 7]]
  | _ => []
def Sd9_9_stT : Nat → Nat → List (List Nat)
  | 3 => Sd9_9_stT_L3
  | 4 => Sd9_9_stT_L4
  | 5 => Sd9_9_stT_L5
  | 6 => Sd9_9_stT_L6
  | _ => fun _ => []
def Sd9_9_SS (s j : Nat) : List Nat := ((Sd9_9_stT s (j / 64)).getD (j % 64) []).map Sd9_9_wireAt
def Sd9_9_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd9_9_SS s j).map (fun w => (w, projBit Sd9_9_r1sG w, projBit Sd9_9_r2sG w))
theorem Sd9_9_SD_eq (s j : Nat) :
    Sd9_9_SD s j = (Sd9_9_SS s j).map (fun w => (w, projBit Sd9_9_r1sG w, projBit Sd9_9_r2sG w)) := rfl
def Sd9_9_htAt (s i : Nat) : Nat := hk 0 (Sd9_9_SS s i)
def Sd9_9_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd9_9_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd9_9_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3]
  | _ => []
def Sd9_9_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 2, 2, 2, 2, 3]
  | _ => []
def Sd9_9_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd9_9_btT : Nat → Nat → List Nat
  | 3 => Sd9_9_btT_L3
  | 4 => Sd9_9_btT_L4
  | 5 => Sd9_9_btT_L5
  | 6 => Sd9_9_btT_L6
  | _ => fun _ => []
def Sd9_9_btAt (s b : Nat) : Nat := (Sd9_9_btT s (b / 64)).getD (b % 64) 0
def Sd9_9_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd9_9_htAt s) (Sd9_9_NN s) h1 4 (Sd9_9_btAt s (h1 % Sd9_9_BM s))
def Sd9_9_idx (s : Nat) (zs : List Nat) : Nat := Sd9_9_idxH s (hk 0 zs)
def Sd9_9_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (2, 0), (3, 0)]
  | _ => []
def Sd9_9_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd9_9_cpT_L4 : Nat → List Nat
  | 0 => [8806167347200, 19004656189442, 41264983506947, 17927822704641, 17977365364737, 28953588334593, 64948109049859]
  | _ => []
def Sd9_9_cpT_L5 : Nat → List Nat
  | 0 => [4957327261696, 11625413804032, 7259879047168, 12994479259650, 3698160107522, 9275001143298, 15271909982209, 16682633003009, 4481955659777, 5892678680577, 10485644591104, 12529152884737, 14574237777921, 8097345896449, 10928759767042, 13667609477120, 3410023612418, 13091712860161, 14015438848000, 4543470501889, 4494341308417, 11345702223875, 17377329086464, 539509522433, 947131973632, 7341741244417, 12528978231298, 11463697039360, 4260945199106, 4823182016513]
  | _ => []
def Sd9_9_cpT : Nat → Nat → List Nat
  | 4 => Sd9_9_cpT_L4
  | 5 => Sd9_9_cpT_L5
  | _ => fun _ => []
def Sd9_9_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 7, 7, 7]
  | _ => []
def Sd9_9_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 4, 4, 8, 13, 16, 19, 20, 22, 23, 25, 27, 28, 29, 30]
  | _ => []
def Sd9_9_cbT : Nat → Nat → List Nat
  | 4 => Sd9_9_cbT_L4
  | 5 => Sd9_9_cbT_L5
  | _ => fun _ => []
def Sd9_9_cbAt (s b : Nat) : Nat := (Sd9_9_cbT s (b / 64)).getD (b % 64) 0
def Sd9_9_cpAt (s i : Nat) : Nat := (Sd9_9_cpT s (i / 64)).getD (i % 64) 0
def Sd9_9_cvAt (k : Nat) : Nat :=
  let e := (Sd9_9_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd9_9_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d13_9 roots_d13_9 5 s ws hint
  | 1 => checkCutEntry dom_d15_11 roots_d15_11 4 s ws hint
  | 2 => checkCutEntry dom_d41_41 roots_d41_41 5 s ws hint
  | 3 => checkCutEntry dom_d13_13 roots_d13_13 5 s ws hint
  | _ => false
def Sd9_9_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd9_9_cpAt s) (fun k => Sd9_9_checkCutByIdx s ws (Sd9_9_cvAt k)) (h1 / Sd9_9_CM s) 12
    (Sd9_9_cbAt s (h1 % Sd9_9_CM s)) (Sd9_9_cbAt s (h1 % Sd9_9_CM s + 1))
def Sd9_9_cutHit (s : Nat) (ws : List Nat) : Bool := Sd9_9_cutHitH s (hk 0 ws) ws
theorem Sd9_9_cutHitH_sound {u ys} (h : Sd9_9_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d9_9 Sd9_9_goalM u ys := by
  unfold Sd9_9_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd9_9_checkCutByIdx u ys (Sd9_9_cvAt k) = true := hk1
  unfold Sd9_9_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_13 _ hc
  · contradiction
theorem Sd9_9_cutHit_sound {u ys} (h : Sd9_9_cutHit u ys = true) : ¬ RunD dom_d9_9 Sd9_9_goalM u ys := Sd9_9_cutHitH_sound h
def Sd9_9_symsG : List (List (Nat × Nat)) := []
theorem Sd9_9_symsG_ok : Sd9_9_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d9_9 == dom_d9_9) && (applyMoves ms Sd9_9_goalM == Sd9_9_goalM)) = true := by decide +kernel
def Sd9_9_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd9_9_xsG : List Nat := []
def Sd9_9_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd9_9_symsG cz (hk 0 cz)
def Sd9_9_oriC (zs : List Nat) : List Nat := capply dom_d9_9 Sd9_9_goalM (csel (ckeys Sd9_9_xsG Sd9_9_goalM zs) Sd9_9_netG) zs
def Sd9_9_ori (zs : List Nat) : List Nat := Sd9_9_oriP (Sd9_9_oriC zs)
theorem Sd9_9_ori_ok {u ys} (h : RunD dom_d9_9 Sd9_9_goalM u ys) : RunD dom_d9_9 Sd9_9_goalM u (Sd9_9_ori ys) :=
  pickMin_runD 0 (Sd9_9_oriC ys) (capply_runD (csel (ckeys Sd9_9_xsG Sd9_9_goalM ys) Sd9_9_netG) ys h) Sd9_9_symsG (Sd9_9_oriC ys) (hk 0 (Sd9_9_oriC ys)) Sd9_9_symsG_ok (capply_runD (csel (ckeys Sd9_9_xsG Sd9_9_goalM ys) Sd9_9_netG) ys h)
def Sd9_9_Z (s : Nat) := bar dom_d9_9 Sd9_9_goalM Sd9_9_pairsG Sd9_9_r1sG Sd9_9_r2sG Sd9_9_mpG Sd9_9_SD Sd9_9_SS Sd9_9_NN Sd9_9_htAt Sd9_9_idxH Sd9_9_ori 0 Sd9_9_pool6G Sd9_9_cutHitH s
theorem Sd9_9_z0 : ∀ i, 0 ≤ i → i < 0 → Sd9_9_Z 0 i = true := by omega
theorem Sd9_9_z1 : ∀ i, 0 ≤ i → i < 0 → Sd9_9_Z 1 i = true := by omega
theorem Sd9_9_z2 : ∀ i, 0 ≤ i → i < 0 → Sd9_9_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_9_z3 : ∀ i, 0 ≤ i → i < 1 → Sd9_9_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd9_9_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_9_z4 : ∀ i, 0 ≤ i → i < 3 → Sd9_9_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd9_9_Z 4) 3 0 = true)
theorem Sd9_9_z5_0 : span (Sd9_9_Z 5) 4 0 = true := by decide +kernel
theorem Sd9_9_z5_1 : span (Sd9_9_Z 5) 2 4 = true := by decide +kernel
theorem Sd9_9_z5 : ∀ i, 0 ≤ i → i < 6 → Sd9_9_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd9_9_z5_0 i (by omega) (by omega) else span_ok Sd9_9_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_9_z6 : ∀ i, 0 ≤ i → i < 1 → Sd9_9_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd9_9_Z 6) 1 0 = true)
theorem Sd9_9_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd9_9_NN s, Sd9_9_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd9_9_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_9_z6 i (Nat.zero_le i) hi
def Sd9_9_RootG (s : Nat) : Bool :=
  scr dom_d9_9 Sd9_9_goalM s Sd9_9_pool6G Sd9_9_xsM || Sd9_9_cutHit s (Sd9_9_ori Sd9_9_xsM) || found Sd9_9_SS Sd9_9_NN Sd9_9_idx s (Sd9_9_ori Sd9_9_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_9_rootChecked : span Sd9_9_RootG 3 4 = true := by decide +kernel
theorem Sd9_9_proper_failG : ∀ zs ∈ Sd9_9_xsM.sublists, zs ≠ Sd9_9_xsM → unorientedCov Sd9_9_pairsG zs = false := by decide +kernel
theorem Sd9_9_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d9_9 Sd9_9_goalM s Sd9_9_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd9_9_rootChecked s hmin (by omega)
  unfold Sd9_9_RootG at hr
  rw [scr_no Sd9_9_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd9_9_cutHit_sound hcut (Sd9_9_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd9_9_SD_eq (by decide +kernel) Sd9_9_ori_ok Sd9_9_cutHitH_sound Sd9_9_checked s hs _ hf.1 (Run.perm hf.2 (Sd9_9_ori_ok h))
theorem Sd9_9_noCircuit : Lower dom_d9_9 roots_d9_9 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd9_9_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd9_9_proper_failG Sd9_9_noRunFull
theorem low_d9_9 : Lower dom_d9_9 roots_d9_9 goalT 7 := Sd9_9_noCircuit

def dom_d10_8 : Nat := (3674993371882992384 * 18446744073709551616 + 3674993371882992384)
set_option maxRecDepth 100000 in
def roots_d10_8 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_8 : Lower dom_d10_8 roots_d10_8 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449995581255328256 * 18446744073709551616 + 2449995581255328256), 88, 89)] (by decide +kernel) (by decide +kernel) low_d11_8

def dom_d10_10 : Nat := (14699973487531969536 * 18446744073709551616 + 14699973487531969536)
set_option maxRecDepth 100000 in
def roots_d10_10 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_10 : Lower dom_d10_10 roots_d10_10 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982325021313024 * 18446744073709551616 + 9799982325021313024), 90, 91)] (by decide +kernel) (by decide +kernel) low_d11_10

def dom_d40_40 : Nat := (18374966855136706560 * 18446744073709551616 + 18374966855136706560)
set_option maxRecDepth 100000 in
def roots_d40_40 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d40_40 : Lower dom_d40_40 roots_d40_40 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249977903424471040 * 18446744073709551616 + 12249977903424471040), 106, 107)] (by decide +kernel) (by decide +kernel) low_d41_41

def dom_d74_72 : Nat := (3674993371882992384 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d74_72 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d74_72 : Lower dom_d74_72 roots_d74_72 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449995581255328256 * 18446744073709551616 + 0), 88, 89)] (by decide +kernel) (by decide +kernel) low_d75_72

def dom_d76_72 : Nat := (1080880403494997760 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d76_72 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d76_72 : Lower dom_d76_72 roots_d76_72 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((864704322795998208 * 18446744073709551616 + 0), 105, 107)] (by decide +kernel) (by decide +kernel) low_d78_74

def dom_d74_74 : Nat := (14699973487531969536 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d74_74 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d74_74 : Lower dom_d74_74 roots_d74_74 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982325021313024 * 18446744073709551616 + 0), 90, 91)] (by decide +kernel) (by decide +kernel) low_d75_74

def dom_d72_72 : Nat := (18374966859414961920 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d72_72 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd72_72_pairsG : List (Nat × Nat) := [(73, 89), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (106, 122)]
set_option maxRecDepth 100000 in
def Sd72_72_r1sG : List Nat := [73, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 88, 88, 88, 90, 90, 90, 104, 104, 105, 105, 105, 106, 106, 106]
set_option maxRecDepth 100000 in
def Sd72_72_r2sG : List Nat := [89, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 89, 92, 120, 91, 94, 122, 108, 120, 107, 109, 121, 107, 110, 122]
def Sd72_72_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd72_72_pool6G : List Nat := []
def Sd72_72_xsM : List Nat := roots_d72_72.map (· &&& dom_d72_72)
def Sd72_72_goalM : Nat := goalT &&& dom_d72_72
def Sd72_72_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd72_72_dictT : Nat → List Nat
  | 0 => [(12249977906276641280 * 18446744073709551616 + 0), (14699973487531969536 * 18446744073709551616 + 0), (18374950366488883200 * 18446744073709551616 + 0), (18374966859414896640 * 18446744073709551616 + 0), (17294086455919964160 * 18446744073709551616 + 0), (18374686479671623680 * 18446744073709551616 + 0), (18374686483949813760 * 18446744073709551616 + 0), (18374966855136706560 * 18446744073709551616 + 0), (18374873399500515840 * 18446744073709551616 + 0), (4278255360 * 18446744073709551616 + 0), (280375465148160 * 18446744073709551616 + 0)]
  | _ => []
def Sd72_72_wireAt (i : Nat) : Nat := (Sd72_72_dictT (i / 64)).getD (i % 64) 0
def Sd72_72_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd72_72_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 5, 3], [0, 1, 6, 2, 7], [1, 4, 6, 8, 7]]
  | _ => []
def Sd72_72_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 4, 6], [10, 0, 1, 4, 7], [0, 1, 4, 6, 7, 3], [9, 0, 1, 4, 6, 7], [10, 0, 1, 4, 6, 7], [0, 1, 4, 5, 6, 7]]
  | _ => []
def Sd72_72_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 6, 7]]
  | _ => []
def Sd72_72_stT : Nat → Nat → List (List Nat)
  | 3 => Sd72_72_stT_L3
  | 4 => Sd72_72_stT_L4
  | 5 => Sd72_72_stT_L5
  | 6 => Sd72_72_stT_L6
  | _ => fun _ => []
def Sd72_72_SS (s j : Nat) : List Nat := ((Sd72_72_stT s (j / 64)).getD (j % 64) []).map Sd72_72_wireAt
def Sd72_72_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd72_72_SS s j).map (fun w => (w, projBit Sd72_72_r1sG w, projBit Sd72_72_r2sG w))
theorem Sd72_72_SD_eq (s j : Nat) :
    Sd72_72_SD s j = (Sd72_72_SS s j).map (fun w => (w, projBit Sd72_72_r1sG w, projBit Sd72_72_r2sG w)) := rfl
def Sd72_72_htAt (s i : Nat) : Nat := hk 0 (Sd72_72_SS s i)
def Sd72_72_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd72_72_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd72_72_btT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2]
  | _ => []
def Sd72_72_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 3, 3, 5, 5, 5, 5]
  | _ => []
def Sd72_72_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd72_72_btT : Nat → Nat → List Nat
  | 3 => Sd72_72_btT_L3
  | 4 => Sd72_72_btT_L4
  | 5 => Sd72_72_btT_L5
  | 6 => Sd72_72_btT_L6
  | _ => fun _ => []
def Sd72_72_btAt (s b : Nat) : Nat := (Sd72_72_btT s (b / 64)).getD (b % 64) 0
def Sd72_72_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd72_72_htAt s) (Sd72_72_NN s) h1 4 (Sd72_72_btAt s (h1 % Sd72_72_BM s))
def Sd72_72_idx (s : Nat) (zs : List Nat) : Nat := Sd72_72_idxH s (hk 0 zs)
def Sd72_72_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (3, 0), (2, 0)]
  | _ => []
def Sd72_72_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd72_72_cpT_L4 : Nat → List Nat
  | 0 => [37024805945346, 45542325747715, 55524102307840, 17917926506496, 31166314905601, 39580180414464, 56331969036290]
  | _ => []
def Sd72_72_cpT_L5 : Nat → List Nat
  | 0 => [1823956598784, 9828247732224, 13114815545344, 9895045103616, 1219010953216, 5864015593475, 5292912082947, 7080993030147, 12509869899776, 4821739700227, 2699057561600, 11417997082624, 1202568888323, 5116669984770, 13989916508160, 15793089675267, 17027701145603, 4625954045953, 9752292818944, 13412621484032, 14618365198337, 16230571507712, 17004932956161, 3080427667457, 9098863837185, 10809389547521, 13910285877248, 16165267898369, 7608958779395, 15830208479233]
  | _ => []
def Sd72_72_cpT : Nat → Nat → List Nat
  | 4 => Sd72_72_cpT_L4
  | 5 => Sd72_72_cpT_L5
  | _ => fun _ => []
def Sd72_72_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 3, 7, 7]
  | _ => []
def Sd72_72_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 3, 4, 4, 6, 9, 10, 12, 15, 16, 17, 17, 23, 26, 28, 30]
  | _ => []
def Sd72_72_cbT : Nat → Nat → List Nat
  | 4 => Sd72_72_cbT_L4
  | 5 => Sd72_72_cbT_L5
  | _ => fun _ => []
def Sd72_72_cbAt (s b : Nat) : Nat := (Sd72_72_cbT s (b / 64)).getD (b % 64) 0
def Sd72_72_cpAt (s i : Nat) : Nat := (Sd72_72_cpT s (i / 64)).getD (i % 64) 0
def Sd72_72_cvAt (k : Nat) : Nat :=
  let e := (Sd72_72_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd72_72_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d74_72 roots_d74_72 5 s ws hint
  | 1 => checkCutEntry dom_d75_72 roots_d75_72 4 s ws hint
  | 2 => checkCutEntry dom_d76_72 roots_d76_72 5 s ws hint
  | 3 => checkCutEntry dom_d74_74 roots_d74_74 5 s ws hint
  | _ => false
def Sd72_72_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd72_72_cpAt s) (fun k => Sd72_72_checkCutByIdx s ws (Sd72_72_cvAt k)) (h1 / Sd72_72_CM s) 12
    (Sd72_72_cbAt s (h1 % Sd72_72_CM s)) (Sd72_72_cbAt s (h1 % Sd72_72_CM s + 1))
def Sd72_72_cutHit (s : Nat) (ws : List Nat) : Bool := Sd72_72_cutHitH s (hk 0 ws) ws
theorem Sd72_72_cutHitH_sound {u ys} (h : Sd72_72_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d72_72 Sd72_72_goalM u ys := by
  unfold Sd72_72_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd72_72_checkCutByIdx u ys (Sd72_72_cvAt k) = true := hk1
  unfold Sd72_72_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_74 _ hc
  · contradiction
theorem Sd72_72_cutHit_sound {u ys} (h : Sd72_72_cutHit u ys = true) : ¬ RunD dom_d72_72 Sd72_72_goalM u ys := Sd72_72_cutHitH_sound h
def Sd72_72_symsG : List (List (Nat × Nat)) := []
theorem Sd72_72_symsG_ok : Sd72_72_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d72_72 == dom_d72_72) && (applyMoves ms Sd72_72_goalM == Sd72_72_goalM)) = true := by decide +kernel
def Sd72_72_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd72_72_xsG : List Nat := []
def Sd72_72_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd72_72_symsG cz (hk 0 cz)
def Sd72_72_oriC (zs : List Nat) : List Nat := capply dom_d72_72 Sd72_72_goalM (csel (ckeys Sd72_72_xsG Sd72_72_goalM zs) Sd72_72_netG) zs
def Sd72_72_ori (zs : List Nat) : List Nat := Sd72_72_oriP (Sd72_72_oriC zs)
theorem Sd72_72_ori_ok {u ys} (h : RunD dom_d72_72 Sd72_72_goalM u ys) : RunD dom_d72_72 Sd72_72_goalM u (Sd72_72_ori ys) :=
  pickMin_runD 0 (Sd72_72_oriC ys) (capply_runD (csel (ckeys Sd72_72_xsG Sd72_72_goalM ys) Sd72_72_netG) ys h) Sd72_72_symsG (Sd72_72_oriC ys) (hk 0 (Sd72_72_oriC ys)) Sd72_72_symsG_ok (capply_runD (csel (ckeys Sd72_72_xsG Sd72_72_goalM ys) Sd72_72_netG) ys h)
def Sd72_72_Z (s : Nat) := bar dom_d72_72 Sd72_72_goalM Sd72_72_pairsG Sd72_72_r1sG Sd72_72_r2sG Sd72_72_mpG Sd72_72_SD Sd72_72_SS Sd72_72_NN Sd72_72_htAt Sd72_72_idxH Sd72_72_ori 0 Sd72_72_pool6G Sd72_72_cutHitH s
theorem Sd72_72_z0 : ∀ i, 0 ≤ i → i < 0 → Sd72_72_Z 0 i = true := by omega
theorem Sd72_72_z1 : ∀ i, 0 ≤ i → i < 0 → Sd72_72_Z 1 i = true := by omega
theorem Sd72_72_z2 : ∀ i, 0 ≤ i → i < 0 → Sd72_72_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_72_z3 : ∀ i, 0 ≤ i → i < 1 → Sd72_72_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd72_72_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_72_z4 : ∀ i, 0 ≤ i → i < 3 → Sd72_72_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd72_72_Z 4) 3 0 = true)
theorem Sd72_72_z5_0 : span (Sd72_72_Z 5) 4 0 = true := by decide +kernel
theorem Sd72_72_z5_1 : span (Sd72_72_Z 5) 2 4 = true := by decide +kernel
theorem Sd72_72_z5 : ∀ i, 0 ≤ i → i < 6 → Sd72_72_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd72_72_z5_0 i (by omega) (by omega) else span_ok Sd72_72_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_72_z6 : ∀ i, 0 ≤ i → i < 1 → Sd72_72_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd72_72_Z 6) 1 0 = true)
theorem Sd72_72_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd72_72_NN s, Sd72_72_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd72_72_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_72_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_72_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_72_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_72_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_72_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_72_z6 i (Nat.zero_le i) hi
def Sd72_72_RootG (s : Nat) : Bool :=
  scr dom_d72_72 Sd72_72_goalM s Sd72_72_pool6G Sd72_72_xsM || Sd72_72_cutHit s (Sd72_72_ori Sd72_72_xsM) || found Sd72_72_SS Sd72_72_NN Sd72_72_idx s (Sd72_72_ori Sd72_72_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_72_rootChecked : span Sd72_72_RootG 3 4 = true := by decide +kernel
theorem Sd72_72_proper_failG : ∀ zs ∈ Sd72_72_xsM.sublists, zs ≠ Sd72_72_xsM → unorientedCov Sd72_72_pairsG zs = false := by decide +kernel
theorem Sd72_72_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d72_72 Sd72_72_goalM s Sd72_72_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd72_72_rootChecked s hmin (by omega)
  unfold Sd72_72_RootG at hr
  rw [scr_no Sd72_72_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd72_72_cutHit_sound hcut (Sd72_72_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd72_72_SD_eq (by decide +kernel) Sd72_72_ori_ok Sd72_72_cutHitH_sound Sd72_72_checked s hs _ hf.1 (Run.perm hf.2 (Sd72_72_ori_ok h))
theorem Sd72_72_noCircuit : Lower dom_d72_72 roots_d72_72 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd72_72_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd72_72_proper_failG Sd72_72_noRunFull
theorem low_d72_72 : Lower dom_d72_72 roots_d72_72 goalT 7 := Sd72_72_noCircuit

def dom_d24_24 : Nat := (18374686483949813760 * 18446744073709551616 + 18374686483949813760)
set_option maxRecDepth 100000 in
def roots_d24_24 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d24_24 : Lower dom_d24_24 roots_d24_24 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249790989299875840 * 18446744073709551616 + 12249790989299875840), 88, 89)] (by decide +kernel) (by decide +kernel) low_d25_24

def dom_d8_8 : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
set_option maxRecDepth 100000 in
def roots_d8_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd8_8_pairsG : List (Nat × Nat) := [(25, 89), (26, 58), (27, 59), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (42, 58), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (73, 89), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (106, 122)]
set_option maxRecDepth 100000 in
def Sd8_8_r1sG : List Nat := [25, 26, 27, 27, 28, 29, 30, 30, 31, 31, 42, 43, 43, 44, 45, 46, 46, 47, 47, 56, 56, 57, 57, 60, 60, 61, 61, 73, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 88, 88, 88, 90, 90, 90, 104, 104, 105, 105, 105, 106, 106, 106]
set_option maxRecDepth 100000 in
def Sd8_8_r2sG : List Nat := [89, 58, 59, 91, 92, 93, 62, 94, 63, 95, 58, 59, 107, 108, 109, 62, 110, 63, 111, 58, 120, 59, 121, 62, 124, 63, 125, 89, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 89, 92, 120, 91, 94, 122, 108, 120, 107, 109, 121, 107, 110, 122]
def Sd8_8_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd8_8_pool6G : List Nat := []
def Sd8_8_xsM : List Nat := roots_d8_8.map (· &&& dom_d8_8)
def Sd8_8_goalM : Nat := goalT &&& dom_d8_8
def Sd8_8_NN : Nat → Nat
  | 6 => 8
  | 7 => 6
  | 8 => 1
  | _ => 0
def Sd8_8_dictT : Nat → List Nat
  | 0 => [(280379743338240 * 18446744073709551616 + 280379743338240), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (14699973487531969536 * 18446744073709551616 + 14699973487531969536), (17294086455919964160 * 18446744073709551616 + 17294086455919964160), (18374686483949813760 * 18446744073709551616 + 18374686483949813760), (18374966855136706560 * 18446744073709551616 + 18374966855136706560), (18374966859414961920 * 18446744073709551616 + 0), (4278255360 * 18446744073709551616 + 4278255360), (3674993371882992384 * 18446744073709551616 + 3674993371882992384), (280375465148160 * 18446744073709551616 + 280375465148160), (14699973484109365248 * 18446744073709551616 + 14699973484109365248), (18374686479671623680 * 18446744073709551616 + 18374686479671623680), (18374950366488883200 * 18446744073709551616 + 18374950366488883200), (14699749183737298944 * 18446744073709551616 + 14699749183737298944)]
  | _ => []
def Sd8_8_wireAt (i : Nat) : Nat := (Sd8_8_dictT (i / 64)).getD (i % 64) 0
def Sd8_8_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5, 6], [7, 8, 1, 3, 4, 6], [9, 1, 10, 3, 5, 6], [1, 2, 11, 4, 12, 5, 6], [7, 9, 1, 2, 3, 6], [9, 1, 10, 3, 4, 5, 6], [1, 13, 10, 3, 4, 5, 6], [9, 8, 1, 3, 5, 6]]
  | _ => []
def Sd8_8_stT_L7 : Nat → List (List Nat)
  | 0 => [[1, 10, 3, 4, 5, 6], [9, 1, 2, 3, 4, 5, 6], [7, 1, 2, 3, 4, 6], [8, 1, 3, 4, 5, 6], [9, 1, 2, 3, 5, 6], [1, 2, 3, 11, 4, 5, 6]]
  | _ => []
def Sd8_8_stT_L8 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5, 6]]
  | _ => []
def Sd8_8_stT : Nat → Nat → List (List Nat)
  | 6 => Sd8_8_stT_L6
  | 7 => Sd8_8_stT_L7
  | 8 => Sd8_8_stT_L8
  | _ => fun _ => []
def Sd8_8_SS (s j : Nat) : List Nat := ((Sd8_8_stT s (j / 64)).getD (j % 64) []).map Sd8_8_wireAt
def Sd8_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd8_8_SS s j).map (fun w => (w, projBit Sd8_8_r1sG w, projBit Sd8_8_r2sG w))
theorem Sd8_8_SD_eq (s j : Nat) :
    Sd8_8_SD s j = (Sd8_8_SS s j).map (fun w => (w, projBit Sd8_8_r1sG w, projBit Sd8_8_r2sG w)) := rfl
def Sd8_8_htAt (s i : Nat) : Nat := hk 0 (Sd8_8_SS s i)
def Sd8_8_BM : Nat → Nat
  | 6 => 13
  | 7 => 10
  | 8 => 2
  | _ => 1
def Sd8_8_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 4, 5, 6, 6, 6, 6, 6, 6, 7]
  | _ => []
def Sd8_8_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2, 2, 2, 2, 4, 4]
  | _ => []
def Sd8_8_btT_L8 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd8_8_btT : Nat → Nat → List Nat
  | 6 => Sd8_8_btT_L6
  | 7 => Sd8_8_btT_L7
  | 8 => Sd8_8_btT_L8
  | _ => fun _ => []
def Sd8_8_btAt (s b : Nat) : Nat := (Sd8_8_btT s (b / 64)).getD (b % 64) 0
def Sd8_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd8_8_htAt s) (Sd8_8_NN s) h1 4 (Sd8_8_btAt s (h1 % Sd8_8_BM s))
def Sd8_8_idx (s : Nat) (zs : List Nat) : Nat := Sd8_8_idxH s (hk 0 zs)
def Sd8_8_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (2, 0), (823557, 0), (1363968513, 0), (0, 0), (786688, 0), (786689, 0), (57606, 0), (1065222, 0), (4, 0), (6, 0), (5, 0), (8, 0), (803075, 0), (41219, 0), (41216, 0), (1097990, 0), (8448, 0), (819456, 0), (73990, 0), (41217, 0), (8449, 0), (7, 0), (819459, 0), (57603, 0), (819457, 0), (1, 0), (57600, 0), (24838, 0), (57601, 0), (24835, 0)]
  | _ => []
def Sd8_8_CM : Nat → Nat
  | 5 => 6
  | 6 => 49
  | 7 => 21
  | _ => 1
def Sd8_8_cpT_L5 : Nat → List Nat
  | 0 => [8285181771778, 13198532608005, 14300883648513, 19619464937476, 10045533585411, 22937858867201, 46369088995334, 4300407832576, 6953489727489, 12165636751364]
  | _ => []
def Sd8_8_cpT_L6 : Nat → List Nat
  | 0 => [3141121474586, 4911299952651, 5723291385861, 2299023392789, 4367468527631, 1058666184720, 1100011339787, 4235955732485, 491327324172, 723600343053, 2735100723205, 154791378953, 2347383783446, 2553562529792, 2969350897669, 3572490764293, 5657406275594, 1197571571720, 3944931131403, 659248316417, 802457124875, 2072062722061, 3763082428421, 4946445860891, 5010823905281, 2284458213381, 5180696035357, 5415243481089, 2377345073176, 5601298808832, 5042083332119, 30062804999, 1410040987661, 4823384391694, 4520399667228, 904553955342, 2595573661711, 5139397214213, 5394890817566, 414085545994, 1312819052560, 2000942399493, 1389889781778, 2353810898967, 2402383429636, 4044830605330, 498560794629, 770016804879, 1111658397707, 3566154547213, 4486332350469, 5025938341892, 161533132809, 1341523230737, 2122690723853, 4720582524934, 878431436813, 1917231562765, 2252539625473, 5480737800203, 5697536524315, 2636633014297, 5022192304129, 810244964365]
  | 1 => [4388227252231, 2011850735621, 3223552458765, 776917942280, 73673932808, 3318823583759, 3969976696833, 482163359755, 661767782405, 1657685016595, 1902480916489, 3553073758228, 349569810440, 749722796046, 2547327959054, 2532176166936, 4223195873307, 5240059658270, 4398194163723, 4439539318795, 1290023665675, 2925568131083, 4847169634319, 5002330701849, 2203684569089, 2514447564801, 1727516901396, 2456874844176, 3399446691848, 5670236848129, 729239060484, 2064773152785, 3870012211217]
  | _ => []
def Sd8_8_cpT_L7 : Nat → List Nat
  | 0 => [2959600058379, 3725123780608, 1276763045889, 6528870580228, 10406572523521, 12193477296139, 12302660993028, 422908657668, 5605561401348, 8462090698761, 2006458040330, 6787497197568, 12293320278016, 12849244733466, 3522952888320, 3884225527808, 9030028623873, 3378677022724, 7164954607620, 8216453775364, 2650215088138, 8763037515780, 5474450472964, 10054441762817, 10996510687236, 11718448775172, 1785328304132, 5124647747584, 5699036577801, 9766594478090, 9356174557184, 10155579408384, 12097005223946, 13294251933707, 4628885733386, 19547160585, 3284933279745, 6308092444672, 6503417708548, 6669365084160, 10615077732356]
  | _ => []
def Sd8_8_cpT : Nat → Nat → List Nat
  | 5 => Sd8_8_cpT_L5
  | 6 => Sd8_8_cpT_L6
  | 7 => Sd8_8_cpT_L7
  | _ => fun _ => []
def Sd8_8_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 4, 6, 7, 9, 10]
  | _ => []
def Sd8_8_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 5, 8, 10, 11, 11, 15, 17, 18, 19, 25, 26, 28, 30, 31, 31, 31, 34, 35, 38, 39, 40, 40, 41, 42, 46, 46, 49, 51, 52, 56, 61, 61, 63, 65, 67, 68, 71, 71, 76, 79, 82, 84, 87, 87, 88, 90, 94, 97]
  | _ => []
def Sd8_8_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 7, 10, 14, 17, 20, 21, 22, 22, 22, 26, 28, 28, 30, 30, 34, 35, 37, 41]
  | _ => []
def Sd8_8_cbT : Nat → Nat → List Nat
  | 5 => Sd8_8_cbT_L5
  | 6 => Sd8_8_cbT_L6
  | 7 => Sd8_8_cbT_L7
  | _ => fun _ => []
def Sd8_8_cbAt (s b : Nat) : Nat := (Sd8_8_cbT s (b / 64)).getD (b % 64) 0
def Sd8_8_cpAt (s i : Nat) : Nat := (Sd8_8_cpT s (i / 64)).getD (i % 64) 0
def Sd8_8_cvAt (k : Nat) : Nat :=
  let e := (Sd8_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd8_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d9_8 roots_d9_8 7 s ws hint
  | 1 => checkCutEntry dom_d9_9 roots_d9_9 7 s ws hint
  | 2 => checkCutEntry dom_d10_8 roots_d10_8 6 s ws hint
  | 3 => checkCutEntry dom_d12_8 roots_d12_8 7 s ws hint
  | 4 => checkCutEntry dom_d10_10 roots_d10_10 6 s ws hint
  | 5 => checkCutEntry dom_d40_40 roots_d40_40 6 s ws hint
  | 6 => checkCutEntry dom_d72_72 roots_d72_72 7 s ws hint
  | 7 => checkCutEntry dom_d24_24 roots_d24_24 5 s ws hint
  | 8 => checkCutEntry dom_d13_12 roots_d13_12 5 s ws hint
  | _ => false
def Sd8_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd8_8_cpAt s) (fun k => Sd8_8_checkCutByIdx s ws (Sd8_8_cvAt k)) (h1 / Sd8_8_CM s) 12
    (Sd8_8_cbAt s (h1 % Sd8_8_CM s)) (Sd8_8_cbAt s (h1 % Sd8_8_CM s + 1))
def Sd8_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd8_8_cutHitH s (hk 0 ws) ws
theorem Sd8_8_cutHitH_sound {u ys} (h : Sd8_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d8_8 Sd8_8_goalM u ys := by
  unfold Sd8_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd8_8_checkCutByIdx u ys (Sd8_8_cvAt k) = true := hk1
  unfold Sd8_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_12 _ hc
  · contradiction
theorem Sd8_8_cutHit_sound {u ys} (h : Sd8_8_cutHit u ys = true) : ¬ RunD dom_d8_8 Sd8_8_goalM u ys := Sd8_8_cutHitH_sound h
def Sd8_8_symsG : List (List (Nat × Nat)) := []
theorem Sd8_8_symsG_ok : Sd8_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d8_8 == dom_d8_8) && (applyMoves ms Sd8_8_goalM == Sd8_8_goalM)) = true := by decide +kernel
def Sd8_8_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd8_8_xsG : List Nat := []
def Sd8_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd8_8_symsG cz (hk 0 cz)
def Sd8_8_oriC (zs : List Nat) : List Nat := capply dom_d8_8 Sd8_8_goalM (csel (ckeys Sd8_8_xsG Sd8_8_goalM zs) Sd8_8_netG) zs
def Sd8_8_ori (zs : List Nat) : List Nat := Sd8_8_oriP (Sd8_8_oriC zs)
theorem Sd8_8_ori_ok {u ys} (h : RunD dom_d8_8 Sd8_8_goalM u ys) : RunD dom_d8_8 Sd8_8_goalM u (Sd8_8_ori ys) :=
  pickMin_runD 0 (Sd8_8_oriC ys) (capply_runD (csel (ckeys Sd8_8_xsG Sd8_8_goalM ys) Sd8_8_netG) ys h) Sd8_8_symsG (Sd8_8_oriC ys) (hk 0 (Sd8_8_oriC ys)) Sd8_8_symsG_ok (capply_runD (csel (ckeys Sd8_8_xsG Sd8_8_goalM ys) Sd8_8_netG) ys h)
def Sd8_8_Z (s : Nat) := bar dom_d8_8 Sd8_8_goalM Sd8_8_pairsG Sd8_8_r1sG Sd8_8_r2sG Sd8_8_mpG Sd8_8_SD Sd8_8_SS Sd8_8_NN Sd8_8_htAt Sd8_8_idxH Sd8_8_ori 0 Sd8_8_pool6G Sd8_8_cutHitH s
theorem Sd8_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 0 i = true := by omega
theorem Sd8_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 1 i = true := by omega
theorem Sd8_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 2 i = true := by omega
theorem Sd8_8_z3 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 3 i = true := by omega
theorem Sd8_8_z4 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 4 i = true := by omega
theorem Sd8_8_z5 : ∀ i, 0 ≤ i → i < 0 → Sd8_8_Z 5 i = true := by omega
theorem Sd8_8_z6_0 : span (Sd8_8_Z 6) 4 0 = true := by decide +kernel
theorem Sd8_8_z6_1 : span (Sd8_8_Z 6) 4 4 = true := by decide +kernel
theorem Sd8_8_z6 : ∀ i, 0 ≤ i → i < 8 → Sd8_8_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd8_8_z6_0 i (by omega) (by omega) else span_ok Sd8_8_z6_1 i (by omega) (by omega))
theorem Sd8_8_z7_0 : span (Sd8_8_Z 7) 4 0 = true := by decide +kernel
theorem Sd8_8_z7_1 : span (Sd8_8_Z 7) 2 4 = true := by decide +kernel
theorem Sd8_8_z7 : ∀ i, 0 ≤ i → i < 6 → Sd8_8_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd8_8_z7_0 i (by omega) (by omega) else span_ok Sd8_8_z7_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_z8 : ∀ i, 0 ≤ i → i < 1 → Sd8_8_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd8_8_Z 8) 1 0 = true)
theorem Sd8_8_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd8_8_NN s, Sd8_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd8_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd8_8_z8 i (Nat.zero_le i) hi
def Sd8_8_RootG (s : Nat) : Bool :=
  scr dom_d8_8 Sd8_8_goalM s Sd8_8_pool6G Sd8_8_xsM || Sd8_8_cutHit s (Sd8_8_ori Sd8_8_xsM) || found Sd8_8_SS Sd8_8_NN Sd8_8_idx s (Sd8_8_ori Sd8_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd8_8_rootChecked : span Sd8_8_RootG 4 5 = true := by decide +kernel
theorem Sd8_8_proper_failG : ∀ zs ∈ Sd8_8_xsM.sublists, zs ≠ Sd8_8_xsM → unorientedCov Sd8_8_pairsG zs = false := by decide +kernel
theorem Sd8_8_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d8_8 Sd8_8_goalM s Sd8_8_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd8_8_rootChecked s hmin (by omega)
  unfold Sd8_8_RootG at hr
  rw [scr_no Sd8_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd8_8_cutHit_sound hcut (Sd8_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd8_8_SD_eq (by decide +kernel) Sd8_8_ori_ok Sd8_8_cutHitH_sound Sd8_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd8_8_ori_ok h))
theorem Sd8_8_noCircuit : Lower dom_d8_8 roots_d8_8 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd8_8_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd8_8_proper_failG Sd8_8_noRunFull
theorem low_d8_8 : Lower dom_d8_8 roots_d8_8 goalT 9 := Sd8_8_noCircuit

def dom_d64_64 : Nat := (18446744073709551615 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d64_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d64_64 : Lower dom_d64_64 roots_d64_64 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18374966859414961920 * 18446744073709551616 + 0), 81, 89)] (by decide +kernel) (by decide +kernel) low_d72_72

def dom_d18_18 : Nat := (14757170082422194176 * 18446744073709551616 + 14757170082422194176)
set_option maxRecDepth 100000 in
def roots_d18_18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d18_18 : Lower dom_d18_18 roots_d18_18 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113388281462784 * 18446744073709551616 + 9838113388281462784), 90, 91)] (by decide +kernel) (by decide +kernel) low_d19_18

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1224997790627664128 * 18446744073709551616 + 1224997790627664128), 84, 92)] (by decide +kernel) (by decide +kernel) low_d11_8

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 88, 89)] (by decide +kernel) (by decide +kernel) low_d3_0

def dom_d66_64 : Nat := (3689348814741910323 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d66_64 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d66_64 : Lower dom_d66_64 roots_d66_64 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 0), 88, 89)] (by decide +kernel) (by decide +kernel) low_d67_64

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_33 : Lower dom_d33_33 roots_d33_33 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574427651397386240 * 18446744073709551616 + 11574427651397386240), 97, 101)] (by decide +kernel) (by decide +kernel) low_d37_33

def dom_d32_32 : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
set_option maxRecDepth 100000 in
def roots_d32_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d32_32 : Lower dom_d32_32 roots_d32_32 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829379609722880 * 18446744073709551616 + 12297829379609722880), 98, 99)] (by decide +kernel) (by decide +kernel) low_d33_33

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574427654092267680 * 18446744073709551616 + 11574427654092267680), 97, 101)] (by decide +kernel) (by decide +kernel) low_d5_1

def dom_d34_34 : Nat := (14757395255531667456 * 18446744073709551616 + 14757395255531667456)
set_option maxRecDepth 100000 in
def roots_d34_34 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d34_34 : Lower dom_d34_34 roots_d34_34 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263503687778304 * 18446744073709551616 + 9838263503687778304), 98, 99)] (by decide +kernel) (by decide +kernel) low_d35_34

def dom_d63_56 : Nat := (72057594037927936 * 18446744073709551616 + 72057594037927936)
set_option maxRecDepth 100000 in
def roots_d63_56 : List Nat := [xs256.getD 6 0]

theorem low_d63_56 : Lower dom_d63_56 roots_d63_56 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d31_24 : Nat := (72057594054705152 * 18446744073709551616 + 72057594054705152)
set_option maxRecDepth 100000 in
def roots_d31_24 : List Nat := [xs256.getD 5 0, xs256.getD 6 0]

theorem low_d31_24 : Lower dom_d31_24 roots_d31_24 goalT 1 := lower_base (by decide +kernel)

def dom_d27_24 : Nat := (1224979098929987584 * 18446744073709551616 + 1224979098929987584)
set_option maxRecDepth 100000 in
def roots_d27_24 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d27_24 : Lower dom_d27_24 roots_d27_24 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1152921504875282432 * 18446744073709551616 + 1152921504875282432), 88, 92)] (by decide +kernel) (by decide +kernel) low_d31_24

def dom_d26_24 : Nat := (3674937296789962752 * 18446744073709551616 + 3674937296789962752)
set_option maxRecDepth 100000 in
def roots_d26_24 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d26_24 : Lower dom_d26_24 roots_d26_24 goalT 3 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449958197859975168 * 18446744073709551616 + 2449958197859975168), 88, 89)] (by decide +kernel) (by decide +kernel) low_d27_24

def dom_d66_66 : Nat := (14757395258967641292 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d66_66 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d66_66 : Lower dom_d66_66 roots_d66_66 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 0), 90, 91)] (by decide +kernel) (by decide +kernel) low_d67_66

def dom_d95_88 : Nat := (72057594054705152 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d95_88 : List Nat := [xs256.getD 5 0]

theorem low_d95_88 : Lower dom_d95_88 roots_d95_88 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d91_88 : Nat := (1224979098929987584 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d91_88 : List Nat := [xs256.getD 2 0, xs256.getD 5 0]

theorem low_d91_88 : Lower dom_d91_88 roots_d91_88 goalT 1 := lower_base (by decide +kernel)

def dom_d90_88 : Nat := (3674937296789962752 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d90_88 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

theorem low_d90_88 : Lower dom_d90_88 roots_d90_88 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449958197859975168 * 18446744073709551616 + 0), 88, 89)] (by decide +kernel) (by decide +kernel) low_d91_88

def dom_d67_65 : Nat := (2459565876494606882 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_65 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d67_65 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18446744069414584320, 32)]
theorem lowT_d67_65 : Lower dom_d35_34 roots_d35_34 (applyMoves isoMv_d67_65 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d35_34
theorem low_d67_65 : Lower dom_d67_65 roots_d67_65 goalT 4 :=
  lower_iso isoMv_d67_65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d67_65

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 0), 25, 89)] (by decide +kernel) (by decide +kernel) low_d67_65

def dom_d7_7 : Nat := (9259542123273814144 * 18446744073709551616 + 9259542123273814144)
set_option maxRecDepth 100000 in
def roots_d7_7 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_7 : Lower dom_d7_7 roots_d7_7 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 55, 63)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d5_5 : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
set_option maxRecDepth 100000 in
def roots_d5_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_5 : Lower dom_d5_5 roots_d5_5 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 61, 63)] (by decide +kernel) (by decide +kernel) low_d7_7

def dom_d23_23 : Nat := (9259400836029612032 * 18446744073709551616 + 9259400836029612032)
set_option maxRecDepth 100000 in
def roots_d23_23 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_23 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d23_23 : Lower dom_d15_15 roots_d15_15 (applyMoves isoMv_d23_23 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_15
theorem low_d23_23 : Lower dom_d23_23 roots_d23_23 goalT 4 :=
  lower_iso isoMv_d23_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_23

def dom_d21_21 : Nat := (11574251045037015040 * 18446744073709551616 + 11574251045037015040)
set_option maxRecDepth 100000 in
def roots_d21_21 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_21 : Lower dom_d21_21 roots_d21_21 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259400836029612032 * 18446744073709551616 + 9259400836029612032), 61, 63)] (by decide +kernel) (by decide +kernel) low_d23_23

def dom_d111_98 : Nat := (1125917086711808 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d111_98 : List Nat := [xs256.getD 4 0]

theorem low_d111_98 : Lower dom_d111_98 roots_d111_98 goalT 0 := fun _ _ _ _ => Nat.zero_le _

def dom_d107_98 : Nat := (19140590474100736 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d107_98 : List Nat := [xs256.getD 2 0, xs256.getD 4 0]

theorem low_d107_98 : Lower dom_d107_98 roots_d107_98 goalT 1 := lower_base (by decide +kernel)

def dom_d106_98 : Nat := (57421771422302208 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d106_98 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

theorem low_d106_98 : Lower dom_d106_98 roots_d106_98 goalT 2 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((38281180948201472 * 18446744073709551616 + 0), 98, 99)] (by decide +kernel) (by decide +kernel) low_d107_98

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(25, 89), (26, 58), (27, 59), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (42, 58), (43, 59), (46, 62), (47, 63), (50, 58), (51, 59), (54, 62), (55, 63), (56, 58), (57, 59), (60, 62), (61, 63), (67, 99), (68, 100), (69, 101), (70, 102), (71, 103), (73, 89), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (78, 94), (79, 95), (81, 89), (83, 91), (84, 92), (85, 93), (86, 94), (87, 95), (88, 89), (88, 92), (90, 91), (90, 94), (96, 100), (96, 112), (97, 99), (97, 101), (97, 113), (98, 99), (98, 102), (104, 108), (105, 107), (105, 109), (106, 107), (106, 110)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [25, 26, 27, 27, 28, 29, 30, 30, 31, 31, 35, 36, 37, 38, 39, 42, 43, 46, 47, 50, 51, 54, 55, 56, 57, 60, 61, 67, 68, 69, 70, 71, 73, 75, 75, 76, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 88, 90, 90, 96, 96, 97, 97, 97, 98, 98, 104, 105, 105, 106, 106]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [89, 58, 59, 91, 92, 93, 62, 94, 63, 95, 99, 100, 101, 102, 103, 58, 59, 62, 63, 58, 59, 62, 63, 58, 59, 62, 63, 99, 100, 101, 102, 103, 89, 91, 107, 92, 108, 93, 94, 95, 89, 91, 92, 93, 94, 95, 89, 92, 91, 94, 100, 112, 99, 101, 113, 99, 102, 108, 107, 109, 107, 110]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [67273840875835, 91673096645744, 92527913170534, 55217130338170, 67329689795172, 20135736931952, 45531743939429, 89288938124645, 83795843509348, 115806400502873, 99073377005682, 66036589159994, 96977399602234, 108096529317488, 71585065287257, 50913068669292, 67441043271525, 91604529725041, 87249164590706, 67157540959596, 32145001444980, 51033462760560, 115663725096048, 96878213293936]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 71
  | 7 => 162
  | 8 => 92
  | 9 => 15
  | 10 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18446687779573137408 * 18446744073709551616 + 14757395255531667456), (18446744073692774400 * 18446744073709551616 + 18374686483949813760), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (18374686479671623680 * 18446744073709551616 + 18374686479671623680), (18446462603027742720 * 18446744073709551616 + 0), (18446744073692774400 * 18446744073709551616 + 0), (18374686483949813760 * 18446744073709551616 + 18374686483949813760), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 0), (14757395255531667456 * 18446744073709551616 + 14757395255531667456), (18374966859414896640 * 18446744073709551616 + 18374686483949813760), (14757395258967588864 * 18446744073709551616 + 14757170078986272768), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462598732840960 * 18446744073709551616 + 18446462598732840960), (18446744073709486080 * 18446744073709551616 + 0), (18446727516357980400 * 18446744073709551616 + 18446727516357980400), (18446687775278235648 * 18446744073709551616 + 14757395255531667456), (18432332555744182272 * 18446744073709551616 + 14757395255531667456), (18374966859414896640 * 18446744073709551616 + 18374686479671623680), (18446462603011031040 * 18446744073709551616 + 0), (18446744073692774400 * 18446744073709551616 + 18374686479671623680), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0), (18446744073709551615 * 18446744073709551616 + 18446462598732840960), (18374686483949813760 * 18446744073709551616 + 0), (3689348818177884159 * 18446744073709551616 + 3689348818177884159), (281470681743360 * 18446744073709551616 + 18446744069414584320), (281474976645120 * 18446744073709551616 + 281474976645120), (281474976710655 * 18446744073709551616 + 0), (18446687779573189836 * 18446744073709551616 + 14757395258967641292), (18446744073709486080 * 18446744073709551616 + 18446462598732840960), 18446744073709551615, (4294967295 * 18446744073709551616 + 4294967295), (18446744073709486080 * 18446744073709551616 + 18446744069414584320), (18446744073692774400 * 18446744073709551616 + 18446744073692774400), (18446462598732840960 * 18446744073709551616 + 0), (65535 * 18446744073709551616 + 18446744073709551615), (14699749187159851008 * 18446744073709551616 + 14699749187159851008), (18446462603027808255 * 18446744073709551616 + 4294967295), (18446650248717314730 * 18446744073709551616 + 0), (18442505391707320560 * 18446744073709551616 + 18442505391707320560), (18446462598732840960 * 18446744073709551616 + 18446744073709551615), (18446727516357980400 * 18446744073709551616 + 0), (18446650248717314730 * 18446744073709551616 + 18446650248717314730), (18446744073709486080 * 18446744073709551616 + 18446462603027742720), (72057589759737855 * 18446744073709551616 + 72057589759737855), (18374966859414896640 * 18446744073709551616 + 18374966855136706560), (4278190080 * 18446744073709551616 + 18374686483949813760), (281474976710655 * 18446744073709551616 + 281474976710655), (18446462603027808255 * 18446744073709551616 + 18446462603027808255), (4294901760 * 18446744073709551616 + 18446462603027742720), (72057594037927935 * 18446744073709551616 + 72057594037927935), (281470681808895 * 18446744073709551616 + 281470681808895), (3689348814741910323 * 18446744073709551616 + 3689348814741910323), (14757395255531719884 * 18446744073709551616 + 14757395255531719884), (14699749183737298944 * 18446744073709551616 + 14699749183737298944), (18446744073709486080 * 18446744073709551616 + 18446744073709486080), (14757395258954219520 * 18446744073709551616 + 14757395258954219520), (18432332555744182272 * 18446744073709551616 + 18432332555744182272), (281470681808895 * 18446744073709551616 + 18446744073709551615), (18446687779573137408 * 18446744073709551616 + 18446687779573137408), (14757395259826634751 * 18446744073709551616 + 14757395259826634751)]
  | 1 => [(18374966859414896640 * 18446744073709551616 + 18374966859414896640), (4278255360 * 18446744073709551616 + 18374966859414961920), (17293822569102704640 * 18446744073709551616 + 17293822569102704640), (4294967295 * 18446744073709551616 + 18446744073709551615), (72057589759737855 * 18446744073709551616 + 18446744073709551615), (18374686483949879040 * 18446744073709551616 + 18374686483949879040), (14757395258967641292 * 18446744073709551616 + 0), (18432332555757604044 * 18446744073709551616 + 14757395258967641292), (18446744073692774400 * 18446744073709551616 + 18446744069414584320), (18374910784321880064 * 18446744073709551616 + 18374910784321880064), (18374686479671623680 * 18446744073709551616 + 0), (13835058058503389184 * 18446744073709551616 + 13835058058503389184), (18422724875696908970 * 18446744073709551616 + 18422724875696908970), (14757170078986272768 * 18446744073709551616 + 14757170078986272768), (18446744069414649855 * 18446744073709551616 + 18446744069414649855), (14757170082422194176 * 18446744073709551616 + 14757170082422194176), (14757395258967588864 * 18446744073709551616 + 14757395258967588864)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 1, 5, 6, 7], [0, 1, 8, 9, 2, 10], [0, 11, 1, 6, 10, 3], [0, 11, 1, 12, 6, 10], [0, 11, 1, 6, 3], [0, 13, 1, 14, 15, 16], [0, 4, 8, 15, 17, 7], [0, 1, 8, 6, 18, 10], [0, 1, 8, 19, 9, 10], [0, 4, 1, 20, 15, 16], [0, 1, 8, 2, 10], [0, 4, 1, 5, 21, 7], [0, 1, 8, 6, 2, 10], [0, 4, 1, 9, 22]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 11, 8, 15, 17, 23, 24], [0, 4, 8, 15, 17, 10, 24], [0, 4, 8, 17, 23, 25], [0, 11, 1, 8, 6, 10], [0, 1, 14, 6, 9, 2, 10], [0, 11, 1, 26, 8, 9, 10], [27, 0, 1, 14, 9, 16], [28, 0, 4, 1, 8, 24], [0, 1, 8, 9, 2, 23, 24], [29, 0, 4, 1, 14, 24], [30, 0, 4, 1, 8, 23], [0, 1, 14, 15, 6, 31, 10], [0, 11, 1, 14, 15, 6, 10], [0, 4, 1, 8, 15, 6, 10], [0, 4, 1, 8, 15, 7], [0, 4, 1, 14, 15, 16, 32], [0, 1, 8, 19, 9, 23, 24], [33, 0, 4, 8, 17, 23], [34, 0, 4, 8, 17, 24], [0, 4, 1, 5, 9, 7], [0, 4, 1, 8, 6, 10, 35], [0, 4, 1, 5, 8, 6, 10], [0, 4, 1, 15, 3, 24], [0, 1, 8, 6, 2, 23, 24], [0, 4, 1, 5, 6, 36, 24], [0, 1, 8, 37, 31, 23, 24], [38, 0, 4, 1, 14, 15], [0, 4, 1, 8, 21, 23, 7], [0, 39, 4, 1, 9, 23, 7], [0, 4, 1, 8, 15, 7, 24], [0, 4, 1, 8, 40, 23, 24], [0, 4, 8, 15, 17, 36, 24], [0, 1, 8, 2, 23, 24], [0, 11, 8, 17, 23, 24], [0, 4, 1, 12, 6, 10, 23], [0, 4, 1, 5, 9, 7, 24], [4, 1, 8, 15, 41, 23, 24], [0, 4, 5, 42, 9, 36, 24], [0, 1, 8, 6, 18, 23, 24], [0, 4, 1, 14, 15, 32], [0, 11, 1, 8, 15, 10, 24], [0, 11, 1, 12, 9, 10, 24], [0, 4, 1, 6, 10, 23, 3], [0, 4, 1, 8, 40, 24], [0, 11, 1, 8, 6, 9, 10], [0, 4, 1, 26, 8, 15, 10], [0, 4, 14, 15, 6, 17, 10], [0, 4, 1, 8, 43, 23], [0, 11, 1, 8, 9, 7], [0, 4, 8, 44, 23, 24], [0, 4, 1, 5, 26, 9, 10], [4, 1, 14, 15, 6, 45, 10], [0, 4, 1, 6, 23, 3], [0, 1, 8, 31, 35, 24], [0, 11, 1, 14, 6, 10, 46], [0, 11, 1, 9, 3, 24], [4, 1, 8, 15, 45, 10, 24], [0, 4, 26, 8, 17, 23, 24], [0, 4, 1, 8, 6, 23, 7], [47, 0, 4, 17, 23, 24], [0, 1, 8, 6, 31, 10, 23], [0, 4, 8, 15, 44, 23, 24], [0, 1, 14, 9, 2, 10], [38, 0, 11, 1, 14, 9]]
  | 1 => [[0, 1, 14, 6, 9, 18, 10], [0, 4, 1, 48, 6, 9, 10], [0, 11, 1, 8, 6, 10, 23], [0, 11, 1, 9, 23, 3, 24], [0, 11, 1, 9, 10, 3, 24], [49, 0, 4, 1, 9, 23, 24], [50, 0, 4, 1, 14, 16]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[34, 0, 4, 1, 8, 51, 24], [0, 1, 14, 6, 9, 18, 23, 24], [0, 4, 1, 8, 9, 23, 7], [52, 0, 4, 1, 14, 9, 23, 24], [0, 1, 14, 15, 6, 31, 23, 24], [53, 0, 4, 1, 8, 9, 23, 24], [34, 54, 55, 0, 1, 14, 24], [54, 27, 0, 1, 14, 23, 24], [0, 4, 1, 14, 9, 40, 23, 24], [0, 4, 1, 14, 9, 40, 24], [34, 27, 0, 1, 14, 9, 24], [54, 0, 56, 1, 14, 23, 24], [0, 4, 1, 9, 10, 23, 3, 24], [0, 4, 1, 8, 6, 23, 35, 24], [0, 11, 1, 8, 9, 10, 23, 24], [4, 1, 14, 15, 9, 45, 10, 24], [0, 11, 1, 8, 9, 10, 24], [0, 4, 1, 8, 6, 35, 24], [0, 39, 4, 1, 8, 15, 23, 24], [0, 11, 1, 14, 9, 10, 46, 24], [0, 4, 1, 8, 15, 23, 25], [4, 1, 14, 15, 6, 45, 23, 24], [0, 11, 1, 8, 6, 23, 24], [4, 1, 8, 15, 45, 23, 24], [0, 4, 1, 5, 8, 9, 10, 24], [0, 57, 11, 1, 8, 9, 23, 24], [0, 4, 1, 14, 15, 58, 25], [0, 59, 1, 8, 9, 23, 24], [34, 47, 0, 4, 1, 9, 24], [33, 0, 11, 1, 8, 9, 23], [47, 55, 0, 1, 9, 23, 24], [0, 4, 1, 14, 15, 16], [0, 11, 1, 8, 60, 9, 23, 24], [0, 4, 1, 26, 8, 9, 10, 23], [33, 0, 11, 1, 14, 9, 58], [0, 4, 1, 14, 43, 9, 23], [4, 1, 14, 9, 45, 23, 25], [50, 0, 4, 1, 8, 9, 23, 24], [0, 4, 1, 5, 8, 6, 23, 24], [0, 11, 1, 5, 8, 9, 23, 24], [0, 4, 1, 8, 6, 23, 36, 24], [0, 4, 1, 14, 15, 6, 9, 10], [0, 4, 5, 8, 42, 9, 23, 24], [0, 11, 1, 8, 9, 36, 24], [0, 1, 14, 9, 2, 23, 24], [33, 34, 54, 0, 4, 1, 14], [34, 54, 0, 11, 1, 14, 24], [33, 54, 55, 0, 1, 14, 23], [0, 4, 14, 15, 9, 44, 23, 24], [0, 1, 14, 6, 9, 2, 23, 24], [0, 4, 1, 12, 9, 10, 23, 24], [0, 4, 1, 5, 9, 36, 24], [33, 34, 55, 0, 1, 14, 9], [61, 0, 4, 1, 8, 23, 24], [0, 4, 1, 26, 8, 15, 23, 24], [34, 0, 4, 1, 8, 15, 24], [0, 11, 1, 8, 62, 23, 24], [55, 0, 1, 8, 15, 23, 24], [34, 54, 0, 63, 1, 14, 24], [61, 0, 4, 1, 8, 6, 23, 24], [0, 11, 1, 14, 9, 16, 24], [33, 0, 4, 1, 64, 9, 23], [0, 4, 14, 15, 9, 17, 10, 24], [0, 4, 1, 8, 9, 35, 24]]
  | 1 => [[0, 4, 1, 8, 37, 23, 24], [50, 0, 4, 1, 8, 15, 23, 24], [0, 4, 1, 9, 23, 3, 24], [0, 4, 1, 14, 6, 9, 10, 35], [0, 4, 8, 15, 17, 23, 24], [65, 0, 4, 1, 9, 10, 23, 24], [0, 4, 14, 15, 6, 17, 23, 24], [47, 0, 4, 1, 6, 23, 24], [0, 11, 4, 1, 8, 15, 23, 24], [0, 4, 1, 8, 37, 6, 23, 24], [0, 11, 14, 15, 9, 17, 23, 24], [0, 4, 66, 1, 8, 9, 23, 24], [33, 47, 0, 4, 1, 9, 23], [47, 0, 11, 1, 9, 23, 24], [47, 0, 4, 1, 8, 6, 23, 24], [0, 1, 14, 9, 31, 35, 24], [0, 4, 1, 8, 6, 10, 23], [47, 0, 11, 1, 8, 9, 23, 24], [0, 11, 1, 8, 6, 9, 23, 24], [0, 11, 1, 14, 6, 9, 10, 23], [0, 4, 14, 9, 17, 23, 25], [0, 11, 1, 14, 6, 9, 10], [67, 0, 11, 1, 14, 9, 24], [0, 4, 1, 14, 6, 10, 23, 46], [54, 0, 11, 1, 14, 10, 24], [68, 0, 4, 1, 8, 9, 23, 24], [0, 4, 1, 8, 15, 10, 23, 24], [0, 1, 8, 6, 31, 23, 24], [0, 4, 1, 8, 15, 10, 24], [34, 0, 4, 1, 69, 9, 24], [0, 70, 4, 1, 8, 15, 23, 24], [0, 4, 1, 14, 15, 6, 35, 24], [0, 11, 1, 14, 15, 9, 10, 24], [33, 54, 0, 11, 1, 14, 23], [0, 4, 1, 14, 15, 10, 46, 24], [34, 54, 0, 4, 1, 8, 24], [0, 1, 26, 8, 71, 9, 23, 24], [33, 34, 0, 11, 1, 14, 9], [0, 4, 1, 48, 6, 9, 23, 24], [0, 4, 1, 8, 9, 23, 7, 24], [34, 55, 0, 1, 8, 9, 24], [27, 0, 1, 8, 9, 23, 24], [0, 11, 1, 14, 15, 6, 23, 24], [33, 0, 4, 1, 8, 15, 23], [0, 11, 1, 8, 15, 23, 24], [61, 0, 4, 1, 8, 9, 23, 24], [27, 0, 1, 14, 9, 58, 24], [33, 0, 4, 1, 14, 15, 58], [33, 34, 0, 63, 1, 14, 9], [0, 4, 1, 8, 9, 72, 24], [34, 0, 4, 14, 9, 17, 24], [0, 11, 1, 73, 9, 23, 24], [0, 4, 1, 74, 8, 9, 23, 24], [4, 1, 14, 15, 9, 41, 23, 24], [0, 4, 1, 8, 15, 36, 24], [0, 75, 4, 1, 8, 9, 23, 24], [61, 0, 1, 14, 9, 31, 23, 24], [0, 4, 1, 8, 37, 9, 23, 24], [38, 0, 4, 1, 14, 9, 23], [0, 11, 1, 14, 9, 16], [0, 39, 4, 1, 9, 23, 36, 24], [28, 0, 4, 1, 14, 9, 24], [65, 0, 4, 1, 9, 23, 24], [0, 4, 1, 8, 6, 9, 10, 23]]
  | 2 => [[54, 0, 4, 1, 14, 35, 24], [67, 0, 4, 1, 8, 9, 23, 24], [0, 4, 1, 14, 15, 16, 24], [30, 0, 4, 1, 14, 9, 23], [0, 1, 14, 37, 9, 31, 23, 24], [55, 0, 1, 14, 9, 35, 24], [0, 4, 14, 9, 44, 23, 24], [0, 4, 1, 8, 15, 9, 10, 24], [0, 1, 14, 6, 9, 31, 10, 23], [34, 0, 4, 1, 8, 6, 23, 24], [34, 0, 4, 1, 8, 6, 24], [33, 54, 0, 4, 1, 8, 23], [54, 0, 11, 1, 8, 23, 24], [33, 34, 0, 4, 1, 8, 9], [0, 11, 1, 26, 8, 9, 23, 24], [34, 0, 11, 1, 8, 9, 24], [4, 1, 5, 8, 76, 9, 23, 24], [55, 0, 1, 8, 6, 23, 24], [47, 0, 4, 1, 15, 23, 24], [0, 4, 1, 8, 37, 15, 23, 24], [33, 55, 0, 1, 8, 9, 23], [50, 0, 4, 1, 8, 23, 24], [47, 0, 4, 1, 8, 15, 23, 24], [0, 4, 1, 8, 15, 6, 23, 24], [0, 4, 1, 14, 15, 6, 10, 23], [50, 0, 4, 1, 14, 58, 24], [0, 4, 1, 14, 15, 6, 10], [0, 4, 1, 5, 26, 9, 23, 24], [0, 11, 1, 8, 15, 9, 23, 24], [0, 4, 8, 17, 23, 24], [0, 77, 4, 1, 8, 15, 23, 24], [34, 0, 63, 1, 8, 9, 24], [33, 0, 4, 14, 9, 17, 23], [0, 11, 14, 9, 17, 23, 24]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 4, 1, 8, 15, 23, 24], [0, 11, 1, 14, 9, 58, 24], [33, 54, 0, 4, 1, 14, 9, 23], [0, 4, 1, 14, 6, 9, 23, 35, 24], [0, 11, 4, 1, 14, 15, 9, 23, 24], [0, 11, 1, 14, 9, 10, 24], [55, 0, 1, 14, 15, 9, 23, 24], [0, 1, 14, 6, 9, 31, 23, 24], [34, 0, 70, 4, 1, 14, 9, 24], [54, 0, 4, 1, 8, 23, 24], [34, 0, 63, 1, 14, 9, 24], [0, 4, 1, 8, 6, 9, 23, 24], [0, 39, 4, 1, 8, 9, 23, 24], [0, 4, 1, 14, 6, 9, 10, 23], [0, 77, 4, 1, 14, 15, 9, 23, 24], [27, 0, 1, 14, 9, 23, 24], [0, 4, 1, 14, 15, 9, 10, 24], [0, 4, 1, 14, 9, 23, 16], [55, 0, 1, 14, 9, 10, 23, 24], [34, 54, 0, 4, 1, 14, 24], [34, 0, 4, 1, 14, 6, 9, 24], [0, 11, 1, 14, 9, 62, 23, 24], [0, 11, 1, 8, 9, 23, 24], [50, 0, 4, 1, 14, 9, 23, 24], [0, 4, 1, 14, 37, 6, 9, 23, 24], [0, 4, 1, 14, 15, 6, 23, 24], [33, 34, 0, 4, 1, 14, 9, 23], [33, 0, 4, 1, 14, 9, 23, 58], [34, 0, 11, 1, 14, 9, 24], [33, 55, 0, 1, 14, 9, 23], [0, 70, 4, 1, 8, 9, 23, 24], [54, 0, 4, 1, 14, 23, 78, 24], [54, 0, 4, 1, 14, 6, 23, 24], [34, 0, 4, 1, 14, 15, 9, 24], [47, 0, 4, 1, 8, 9, 23, 24], [0, 4, 1, 8, 9, 10, 23, 24], [50, 0, 4, 1, 14, 15, 9, 23, 24], [0, 4, 1, 14, 6, 9, 35, 24], [67, 0, 4, 1, 14, 9, 10, 23, 24], [34, 55, 0, 1, 14, 9, 23, 24], [61, 0, 4, 1, 14, 6, 9, 23, 24], [0, 4, 1, 14, 37, 15, 9, 23, 24], [0, 4, 1, 14, 9, 35, 24], [34, 0, 4, 1, 14, 9, 51, 24], [34, 54, 0, 4, 1, 14, 9, 24], [34, 0, 4, 1, 14, 9, 10, 24], [67, 0, 4, 1, 14, 9, 23, 24], [54, 0, 11, 1, 14, 23, 24], [0, 11, 1, 14, 6, 9, 23, 24], [0, 4, 1, 5, 8, 9, 23, 24], [0, 4, 1, 14, 15, 9, 23, 25], [54, 0, 4, 1, 14, 15, 23, 24], [0, 4, 1, 14, 15, 6, 9, 23, 24], [54, 0, 70, 4, 1, 14, 23, 24], [0, 4, 1, 8, 15, 9, 23, 24], [0, 4, 1, 64, 9, 23, 24], [33, 34, 0, 4, 1, 14, 9], [34, 0, 4, 1, 8, 9, 23, 24], [0, 4, 1, 14, 9, 10, 23, 46, 24], [0, 4, 1, 14, 37, 9, 23, 24], [0, 11, 4, 1, 8, 9, 23, 24], [54, 0, 4, 1, 14, 10, 23, 24], [0, 11, 1, 14, 15, 9, 23, 24], [0, 4, 1, 14, 9, 23, 16, 24]]
  | 1 => [[34, 0, 11, 4, 1, 14, 9, 24], [34, 55, 0, 1, 14, 9, 24], [4, 1, 14, 15, 9, 45, 23, 24], [0, 70, 4, 1, 14, 15, 9, 23, 24], [54, 0, 11, 1, 14, 9, 23, 24], [34, 0, 79, 4, 1, 14, 9, 24], [0, 11, 1, 14, 9, 10, 23, 24], [33, 54, 0, 4, 1, 14, 23], [61, 0, 4, 1, 14, 9, 23, 24], [33, 0, 4, 1, 8, 9, 23], [0, 4, 1, 14, 15, 58, 24], [0, 4, 14, 9, 17, 23, 24], [0, 4, 1, 14, 15, 9, 10, 23, 24], [0, 4, 1, 8, 6, 23, 24], [0, 4, 1, 8, 9, 23, 36, 24], [34, 54, 0, 4, 1, 14, 23, 24], [34, 0, 4, 1, 14, 6, 9, 23, 24], [33, 0, 11, 1, 14, 9, 23], [54, 0, 11, 4, 1, 14, 23, 24], [0, 4, 1, 26, 8, 9, 23, 24], [54, 55, 0, 1, 14, 23, 24], [55, 0, 1, 14, 6, 9, 23, 24], [34, 0, 4, 1, 8, 9, 24], [47, 0, 4, 1, 9, 23, 24], [0, 4, 14, 15, 9, 17, 23, 24], [33, 0, 4, 1, 14, 15, 9, 23], [55, 0, 1, 8, 9, 23, 24], [0, 80, 1, 14, 9, 23, 24]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[33, 0, 4, 1, 14, 9, 23], [0, 11, 1, 14, 9, 23, 24], [54, 0, 4, 1, 14, 9, 23, 24], [0, 4, 1, 14, 9, 10, 23, 24], [0, 4, 1, 14, 9, 23, 58, 24], [0, 4, 1, 14, 15, 9, 23, 24], [0, 79, 4, 1, 14, 9, 23, 24], [0, 11, 4, 1, 14, 9, 23, 24], [0, 70, 4, 1, 14, 9, 23, 24], [34, 0, 4, 1, 14, 9, 23, 24], [55, 0, 1, 14, 9, 23, 24], [0, 4, 1, 14, 6, 9, 23, 24], [54, 0, 4, 1, 14, 23, 24], [0, 4, 1, 8, 9, 23, 24], [34, 0, 4, 1, 14, 9, 24]]
  | _ => []
def S127_stT_L10 : Nat → List (List Nat)
  | 0 => [[0, 4, 1, 14, 9, 23, 24]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
  | 4 => S127_stT_L4
  | 5 => S127_stT_L5
  | 6 => S127_stT_L6
  | 7 => S127_stT_L7
  | 8 => S127_stT_L8
  | 9 => S127_stT_L9
  | 10 => S127_stT_L10
  | _ => fun _ => []
def S127_SS (s j : Nat) : List Nat := ((S127_stT s (j / 64)).getD (j % 64) []).map S127_wireAt
def S127_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w))
theorem S127_SD_eq (s j : Nat) :
    S127_SD s j = (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w)) := rfl
def S127_htAt (s i : Nat) : Nat := hk 0 (S127_SS s i)
def S127_BM : Nat → Nat
  | 4 => 2
  | 5 => 22
  | 6 => 107
  | 7 => 244
  | 8 => 139
  | 9 => 23
  | 10 => 2
  | _ => 1
def S127_btT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3, 4, 5, 6, 7, 7, 7, 7, 7, 7, 9, 9, 11, 11, 12, 13, 13, 13]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3, 6, 6, 7, 7, 7, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 14, 15, 15, 18, 18, 20, 20, 20, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 26, 26, 26, 26, 26, 26, 26, 28, 29, 30, 32, 33, 35, 37, 39, 39, 39, 39, 39]
  | 1 => [39, 41, 42, 43, 44, 46, 49, 49, 50, 51, 51, 51, 52, 54, 54, 54, 54, 54, 54, 54, 55, 55, 56, 57, 59, 60, 60, 60, 60, 61, 63, 64, 64, 65, 66, 67, 67, 67, 68, 68, 68, 70, 70]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 6, 6, 7, 9, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 14, 15, 17, 17, 17, 18, 19, 19, 19, 19, 19, 19, 19, 19, 20, 21, 21, 23, 26, 28, 29, 31, 31, 32, 33, 35, 35, 35, 35, 36, 37, 37, 38]
  | 1 => [40, 40, 40, 41, 43, 43, 43, 43, 44, 44, 45, 45, 45, 45, 45, 47, 49, 50, 51, 53, 53, 53, 53, 56, 56, 56, 56, 57, 58, 58, 60, 61, 61, 61, 61, 62, 63, 63, 64, 64, 64, 64, 65, 65, 66, 67, 67, 68, 69, 69, 69, 72, 73, 74, 74, 78, 79, 79, 79, 79, 82, 83, 83, 84]
  | 2 => [86, 86, 86, 86, 89, 89, 89, 89, 89, 89, 89, 91, 93, 93, 93, 95, 95, 95, 96, 98, 98, 98, 98, 98, 99, 101, 102, 104, 104, 105, 107, 109, 110, 110, 111, 112, 112, 112, 112, 112, 112, 113, 113, 113, 114, 116, 116, 116, 116, 117, 118, 119, 120, 120, 121, 122, 122, 122, 122, 122, 122, 123, 123, 124]
  | 3 => [125, 125, 125, 125, 126, 128, 128, 128, 128, 130, 131, 131, 132, 134, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 136, 136, 138, 139, 141, 141, 141, 145, 146, 147, 147, 148, 149, 150, 151, 152, 152, 154, 156, 157, 157, 159, 160, 160, 162, 162, 162]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 6, 8, 8, 11, 14, 15, 15, 15, 15, 17, 17, 17, 18, 18, 18, 20, 21, 21, 22, 23, 23, 23, 23, 23, 23, 24, 27, 27, 28, 28, 28, 29, 31, 31, 31, 31, 31, 31, 32, 32, 35, 35, 37, 38, 38, 39]
  | 1 => [40, 40, 41, 41, 43, 44, 44, 44, 46, 48, 50, 50, 50, 51, 51, 51, 51, 51, 52, 53, 53, 53, 54, 55, 55, 57, 57, 59, 60, 60, 60, 60, 62, 62, 63, 63, 63, 63, 63, 63, 63, 64, 64, 64, 65, 66, 66, 68, 71, 72, 73, 73, 73, 73, 74, 75, 76, 77, 78, 79, 79, 79, 79, 80]
  | 2 => [81, 82, 82, 82, 83, 85, 86, 86, 87, 89, 91]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7, 7, 8, 8, 8, 8, 10, 12, 14, 15]
  | _ => []
def S127_btT_L10 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
  | 4 => S127_btT_L4
  | 5 => S127_btT_L5
  | 6 => S127_btT_L6
  | 7 => S127_btT_L7
  | 8 => S127_btT_L8
  | 9 => S127_btT_L9
  | 10 => S127_btT_L10
  | _ => fun _ => []
def S127_btAt (s b : Nat) : Nat := (S127_btT s (b / 64)).getD (b % 64) 0
def S127_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (S127_htAt s) (S127_NN s) h1 4 (S127_btAt s (h1 % S127_BM s))
def S127_idx (s : Nat) (zs : List Nat) : Nat := S127_idxH s (hk 0 zs)
def S127_hdT : Nat → List (Nat × Nat)
  | 0 => [(25, 0), (1448133124, 0), (1550059116987392, 0), (1479170396800001, 0), (1964210438916, 0), (1479776540836867, 0), (1500068987652, 0), (1549337277514753, 0), (1549320382612481, 0), (819468, 0), (2380787111429120, 0), (1981390275331, 0), (803085, 0), (13, 0), (2380787111445505, 0), (1479776540820480, 0), (1102085, 0), (1069316, 0), (1179927044, 0), (17, 0), (7, 0), (1097988, 0), (11, 0), (1414578692, 0), (1225425732356, 0), (1549320432944128, 0), (2380770166211584, 0), (1483207656196, 0), (819463, 0), (1495773512449, 0), (2380787111478272, 0), (1479776540836865, 0), (1632944643, 0), (1549337277498368, 0), (1549320382612480, 0), (823568, 0), (1097992, 0), (1443938820, 0), (1946745078530, 0), (2380770182988801, 0), (2380787111478273, 0), (5, 0), (1946745078528, 0), (1065219, 0), (1495777936128, 0), (1495777985280, 0), (1393328641, 0), (1224905605889, 0), (1426769068801, 0), (16, 0), (819471, 0), (1225509339904, 0), (839909888, 0), (1124893184, 0), (819462, 0), (3, 0), (1495828038400, 0), (1414550020, 0), (1162641927, 0), (540948, 0), (1947013513985, 0), (859098391296, 0), (2032929637122, 0), (1410384388, 0)]
  | 1 => [(1414857220, 0), (1393328640, 0), (2032913105667, 0), (1942504637185, 0), (262410, 0), (1376516, 0), (10, 0), (819458, 0), (2032913089280, 0), (524560, 0), (839926273, 0), (1225509339905, 0), (1112588808, 0), (1496281301760, 0), (838935042, 0), (1208061035265, 0), (1981390308099, 0), (1496264524545, 0), (1444502586115, 0), (1444502618883, 0), (1495828038401, 0), (22, 0), (1929833644800, 0), (1616183812, 0), (949264089856, 0), (1129628163, 0), (4, 0), (1224905589504, 0), (1208010703616, 0), (1443948937985, 0), (1444233904897, 0), (1208010703617, 0), (2032929637121, 0), (839909897, 0), (1495777952513, 0), (1495777985281, 0), (12, 0), (1125401092, 0), (1649738244, 0), (819457, 0), (1444502340353, 0), (1443938817, 0), (1495777952515, 0), (1495777985283, 0), (932847813376, 0), (1393328649, 0), (1649459715, 0), (807173, 0), (1124893193, 0), (1097987, 0), (1124893186, 0), (1959416300288, 0), (1616167433, 0), (1443938816, 0), (2032929637120, 0), (819456, 0), (1151891145472, 0), (1662325252, 0), (819465, 0), (1179959811, 0), (1360131, 0), (24, 0), (2032913105665, 0), (1065217, 0)]
  | 2 => [(1929565209345, 0), (1426769052416, 0), (2, 0), (1151891161857, 0), (1393328642, 0), (1666515459, 0), (803075, 0), (1929565209346, 0), (1208061035264, 0), (1129366019, 0), (1959416316673, 0), (23, 0), (1615905283, 0), (790789, 0), (1444502586113, 0), (1444502618881, 0), (1925324768000, 0), (932847829761, 0), (1124893185, 0), (1090609665, 0), (1443948921600, 0), (1444233904896, 0), (14, 0), (1129333251, 0), (1095811588, 0), (109871618, 0), (110117377, 0), (1090593283, 0), (838935041, 0), (1443942915, 0), (1645269505, 0), (373367299, 0), (25223681, 0), (1102083, 0), (1129316864, 0), (1129366016, 0), (1125138947, 0), (1179959809, 0), (1632682498, 0), (1410335232, 0), (58810883, 0), (90377, 0), (1410351617, 0), (1443942914, 0), (57600, 0), (1090593281, 0), (1410646529, 0), (1410384385, 0), (838935040, 0), (838869504, 0), (373367297, 0), (58794496, 0), (90372, 0), (838885889, 0), (838918656, 0), (1410646531, 0), (911213056, 0), (58794497, 0), (1090576899, 0), (1360137, 0), (8, 0), (1048841, 0), (1410351619, 0), (58810881, 0)]
  | 3 => [(1097993, 0), (1628492289, 0), (109871617, 0), (24836, 0), (1393574403, 0), (1645269506, 0), (1179419137, 0), (57602, 0), (25240065, 0), (1628492291, 0), (73988, 0), (1048832, 0), (1360130, 0), (18, 0), (109871616, 0), (1097985, 0), (73984, 0), (58794499, 0), (1097984, 0), (838951424, 0), (1090576897, 0), (911229441, 0), (838951425, 0), (1125122560, 0), (1327364, 0), (90369, 0), (1360129, 0), (840188417, 0), (1410105856, 0), (1632682496, 0), (1443942913, 0), (911229443, 0), (1628209665, 0), (1175224833, 0), (1, 0), (1179419136, 0), (75588097, 0), (19, 0), (1380612, 0), (104931840, 0), (1410105857, 0), (1443660288, 0), (1443942912, 0), (6, 0), (1410384387, 0), (1615905281, 0), (73986, 0), (24835, 0), (1097986, 0), (90370, 0), (1129366017, 0), (1179959808, 0), (1393558016, 0), (1393607168, 0), (57609, 0), (110100992, 0), (1645269504, 0), (57603, 0), (1611432448, 0), (8446464, 0), (8479232, 0), (1443660289, 0), (1125138945, 0), (25256449, 0)]
  | 4 => [(90371, 0), (840172032, 0), (1393574401, 0), (0, 0), (1615905282, 0), (1175224832, 0), (25256451, 0), (1129333249, 0), (73993, 0), (1611715072, 0), (1376512, 0), (8462848, 0), (838918657, 0), (1310985, 0), (1616167424, 0), (1073799680, 0), (1073832448, 0), (20, 0), (838951426, 0), (1632944641, 0), (1393607169, 0), (1090609667, 0), (1073816064, 0), (90368, 0), (1125433859, 0), (1410384384, 0), (110117379, 0), (8448, 0), (25223683, 0), (58810880, 0), (15, 0), (73987, 0), (9, 0), (1360128, 0), (25240067, 0), (75588096, 0), (1410105858, 0), (1085704, 0), (21, 0), (910238208, 0), (75588099, 0), (8457, 0), (1129366018, 0), (110428675, 0), (1376513, 0), (1327363, 0), (803073, 0), (1327361, 0), (786688, 0), (73985, 0), (57601, 0), (24833, 0), (1310976, 0), (1102081, 0), (1376515, 0), (1102082, 0), (1102080, 0), (1376514, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 4 => 2
  | 5 => 35
  | 6 => 181
  | 7 => 456
  | 8 => 362
  | 9 => 24
  | _ => 1
def S127_cpT_L4 : Nat → List Nat
  | 0 => [94253644775424, 32327864483840]
  | _ => []
def S127_cpT_L5 : Nat → List Nat
  | 0 => [1545626320907, 6322073370630, 3990485008403, 5080090345501, 615892320261, 1759332663310, 1925789319176, 6954242342948, 7322533625869, 5236547452958, 3589927206926, 225695694850, 792170856457, 3958061531159, 4352162856987, 7129738182677, 7497474637845, 7718635307047, 4006639370265, 7073277214742, 4287281299482, 6059691737122, 2285334233103, 7481407438852, 573204987908, 753142464518, 2341575000080, 3628998000653, 180998897665, 3865176899605, 3991626186776, 5236207321098, 6259767771149, 3708358885396, 2977183236107, 1023822004225, 1688175116301, 783046606856, 6059351605281, 7590207619110, 1040773808134, 3380774043666, 3514852638739, 5052599697416, 6536577482786, 7223756652581, 5681710235660, 5752659771423, 5754132561952, 6259427639308, 4710441811996, 2067875627013, 6780887892004, 7808369754152, 1687834984460, 4735537643524, 782706475015, 5052259565575, 6679592173603, 7610907033622, 6780547760164, 7808029622286, 435149733891, 3192119558161]
  | 1 => [4732669853710, 1301315846154, 3938855682070, 15956049920, 6994254102535]
  | _ => []
def S127_cpT_L6 : Nat → List Nat
  | 0 => [508691808292, 1457875583125, 121077432383, 554493476905, 644887740444, 814795980871, 1100264570921, 220797927506, 322030796890, 788151009402, 1549226934308, 71067893780, 816531374093, 1131715166263, 345314361438, 1067393941630, 1257909977129, 1501984587867, 801812709418, 1031714111536, 116653555774, 326436782140, 749482082367, 1490010046513, 1255763345552, 192602505291, 389423366191, 1246126211131, 1379458089002, 1371867316265, 58616447017, 255766757461, 873564143717, 940771246099, 1503628361879, 1554366398618, 11374100524, 143202123843, 649196011623, 782097842212, 614989865, 936692613194, 126686330945, 165103272007, 306785288233, 958107811872, 6538395684, 13018988590, 94466342948, 520695382119, 762032947241, 712813051994, 8711307286, 1195031592973, 1398470213660, 1465677316246, 1130887839781, 196128342093, 770129264676, 1165689749616, 674961358947, 896903086189, 673607319667, 794211647611]
  | 1 => [909105037440, 1338904936543, 1370404814944, 761749045368, 792520491036, 632832131183, 1324551045252, 540799008822, 905690873892, 501568176210, 1206062546953, 1173593325645, 1177146884235, 346701561874, 453399674938, 814557429869, 105967779901, 453923242082, 351753863204, 95556665402, 779703222371, 1421411221616, 495685992470, 1546376577117, 15123087401, 110523842573, 1240791253094, 61921493012, 79086551076, 764924199033, 54420766773, 114873139249, 1101789593622, 1116156461194, 1214095491214, 40576024625, 542939283497, 1204298186883, 66914025526, 126615158848, 1116654469161, 252617359444, 122637647873, 1263187656739, 1467024080971, 727851335777, 625159897124, 981081915523, 1436801564713, 1092338122820, 70816301111, 1300222967849, 217672056912, 92318597177, 1414478037056, 618071195756, 648461680753, 985675137025, 1096282013810, 490551836774, 316031041549, 1359776841740, 3174694954, 715436916855]
  | 2 => [660611203094, 1275189854327, 1549015187477, 566393438314, 643455451137, 953518784602, 965863538724, 324267147355, 748752928804, 1422539292775, 203036950596, 502531686436, 255866175574, 566286680158, 1105051254920, 1304017895466, 105069150229, 193137934412, 795450081376, 930734997633, 1430961848369, 1547686248601, 610395684911, 1346378727460, 1449186951169, 276510474241, 1457809784980, 116680425493, 189259317322, 872499249279, 901667880988, 1081906823267, 364174442563, 1106695028873, 1329385177130, 265582739543, 579810885700, 1212733980813, 45294157860, 345248563293, 371793854486, 211292913700, 430391820333, 1553920884749, 1425699635201, 1528507858945, 164050567224, 387769630738, 749416284261, 927345016900, 1133104726037, 1378457288755, 1426634637385, 342094250055, 692085653621, 487840874559, 617214115841, 854065414189, 391253458953, 451114762260, 684627460212, 1403832369298, 1547600396367, 223406719041]
  | 3 => [265896067147, 283859091505, 1536365559927, 55012032513, 403872415816, 919739629682, 1446045417594, 1109754314790, 1373284139056, 1499831009383, 1194965794828, 1475486023702, 220863660115, 557178028137, 620477874285, 99463069755, 133894242370, 674895560802, 1260071420005, 496315596838, 1078771777572, 1150067867696, 1369446416438, 1502050320476, 48192618546, 533948858409, 1338839138351, 539392606312, 606599708756, 21551513643, 389489098847, 905625075748, 1477218336875, 817447633020, 58682179625, 775301955630, 1337128779914, 11439833133, 146582339585, 754125635585, 1162518331482, 1218025619542, 1425270505603, 442293223460, 649740484612, 843930665085, 921551372309, 1284382195794, 706883289206, 846421557374, 1434444496937, 220571172945, 351289475089, 1070453686359, 1333312094276, 455753334884, 779637424226, 917738881043, 105464397884, 626465439854, 772754767940, 1112707432469, 228226564132, 671517638684]
  | 4 => [54354968628, 455401144338, 1479806550068, 175944237128, 673085390962, 760764694532, 822783705156, 1134230372365, 1491511214121, 526338883655, 349589078065, 485699026964, 1098620076081, 357023612969, 35440951343, 152144969796, 153044779077, 451426123873, 962843508749, 1398904127501, 315379810393, 1248774455332, 130544893993, 8756396075, 453988974691, 568930205732, 1034263527558, 499399786519, 1020504244265, 1149432430688, 121952731149, 217606258699, 53615263795, 967414906934, 1030946029701, 616436400156, 1432203886676, 1547362042008, 155781103637, 1021521100902, 1130509762650, 1399707402308, 1214161223823, 1533155868726, 213462351951, 308842135584, 1088725581956, 1281592656017, 148628897860, 1344330072131, 39146094640, 1482444177544, 625225629732, 566220882013, 730320863295, 489253896211, 1446148898963, 180537327689, 781624541197, 1138826346597, 153929121862, 360808382485, 1220764631082, 343781867521]
  | 5 => [409977225312, 625803395140, 854894706791, 915347079236, 273071013889, 735891554357, 871316783167, 645571412080, 1076217446535, 481438662677, 1081841025122, 1359842574349, 208011591758, 486868385867, 527701377062, 270679539721, 509797924902, 566459170923, 646894845953, 965929271332, 1029590089860, 324332879964, 430326022188, 712480784494, 838274187283, 1351809368165, 963256516738, 71835058232, 487775076453, 1467773878390, 853999616044, 941905805391, 1205751119894, 400037707782, 553557295169, 1448935620663, 560900276252, 827572027476, 1206367289484, 272004546648, 610461417567]
  | _ => []
def S127_cpT_L7_g0 : Nat → List Nat
  | 0 => [431969599529, 481167343762, 4525064311, 87216554004, 548242915374, 288080855306, 427749605522, 494825177134, 35306405962, 527022358754, 28243853478, 378530758814, 75135582318, 274963038471, 112883400861, 146926928066, 174052540469, 77137510585, 241128112193, 355578347639, 383283495163, 578536079414, 114046271598, 437292695836, 235889229980, 394625351914, 458381393961, 288512016437, 448587563230, 355587588161, 128218300436, 615223787541, 272908157018, 319971197055, 442918567990, 108257280146, 248865095904, 567237148746, 603799748709, 175332851758, 123099807796, 376364925204, 451956703378, 78730362932, 20125188117, 363542413386, 371288965161, 303686418590, 559341043831, 71188676789, 239818440778, 578083553555, 38966198336, 519679312106, 599075455004, 2823225396, 139050221763, 528488792292, 37749260301, 131859284087, 447041110281, 376981749914, 467576553513, 530306760903]
  | 1 => [226408202418, 298939449612, 319323111511, 378789429469, 393853534279, 400326393986, 501050310857, 2949709927, 25484787875, 45509115953, 105190523084, 437971124423, 126244356266, 207549693984, 240759472386, 366800994506, 117531279568, 445044359338, 98325364924, 150117875934, 375143596226, 560884613308, 98874163241, 265622716579, 315560099911, 325866029329, 336989454390, 212258586677, 250641121513, 186507198699, 266220798098, 273361928213, 279334158401, 319631917193, 333296369710, 387623419978, 423276576869, 585020801170, 98626044104, 197604606193, 5403115644, 422611386420, 460323029057, 433252663337, 87487938752, 500328235049, 154563510459, 203490525378, 320707952861, 524202344711, 227482271757, 260219338773, 291511402599, 326376816825, 373022916673, 547952197813, 261212405773, 404237713604, 438067855576, 477081764064, 374073000184, 584025440311, 323734798377, 396184059945]
  | 2 => [538204176572, 564813824041, 288380551322, 324133388407, 217365086460, 580274880590, 29464854569, 266762256433, 293938397376, 497440588063, 130395340821, 271374287110, 554366927048, 108957597901, 170114875622, 379228061918, 570122043538, 53879439380, 339333218423, 95383060636, 405360279604, 564585496854, 216559583273, 309821767949, 445115859229, 521159377084, 395021582585, 417591656636, 421434425399, 511370592277, 27545174181, 550032506965, 499125059752, 152395448543, 191307186412, 261486149820, 320427983029, 592525787247, 158530470113, 378517848100, 501807382668, 34826682414, 45342392494, 177985028312, 377898926343, 82512707638, 40133853355, 10500374686, 64879394994, 431505539333, 463450865692, 548178755852, 43181604905, 590626947202, 99312271434, 477877633060, 388464312527, 76572262584, 302727168190, 483286057125, 606663999610, 131489988629, 266370941189, 515155558422]
  | 3 => [608467550249, 76413141163, 133021040854, 611228975156, 7800684701, 358913999069, 551626408142, 272052715761, 540170977316, 354793685267, 449522630684, 511316066418, 106126966930, 163057041638, 255071551725, 578391638148, 6665142313, 19927924782, 412279046392, 550490865913, 94856872134, 133602279639, 428453920814, 454914474220, 466241257630, 200677851380, 362673537287, 373268217897, 428289097996, 196861296786, 200275263731, 1325007003, 104381874379, 263936868398, 113835638979, 164848009401, 273295605887, 386335899668, 34334048359, 42342350958, 184479842537, 588093784284, 191919882303, 457730162853, 258995453973, 323599728796, 80678879421, 255824035943, 600148803800, 160458408164, 130228879450, 269573423175, 8951365786, 24965021728, 128733151301, 265145483496, 392649900192, 518271926304, 592883548337, 167311507687, 205862338631, 110006501422, 116254179369, 195967778962]
  | 4 => [199332266054, 225554661417, 324284449039, 556538921219, 89101369501, 197284987056, 263043350574, 135107772604, 207181643964, 464075424020, 550229573686, 89082888319, 180220985380, 431001567333, 494762000537, 123338686674, 609784561878, 154052329696, 504436162790, 91664548035, 158899175605, 327528939594, 114406523087, 178104172585, 525173260581, 531077071086, 375776411689, 595336954154, 229103173888, 339488276481, 400796352553, 464883351588, 610712092746, 169117745204, 585576612015, 433601314962, 467951157436, 494107623473, 41901686907, 77263470778, 319415320778, 500676886574, 561183195185, 103396016199, 167771570334, 464692248730, 578538307772, 386649948428, 397260947617, 423292764201, 291238969571, 292527996956, 397541310685, 478167040021, 560825827559, 464616882225, 550518456433, 190901452841, 581553225978, 76006359114, 188148744209, 257977024553, 414618419383, 470112272594]
  | 5 => [480142557351, 444960538677, 450906357801, 537187844385, 586889298010, 608241909976, 347338637353, 351181406263, 382260347094, 456407515329, 512036110401, 517981929513, 185216073962, 360472707142, 398978383908, 529102471238, 453598773446, 547140993077, 322339995775, 589359022190, 614216564801, 405964849340, 446091690074, 298668392611, 433043669275, 584298463362, 413837754409, 582467518505, 35332489362, 61828890695, 539906736148, 102408060974, 588223479857, 135673217240, 274989121778, 189140238356, 98045067463, 563556843652, 565077999706, 446365040851, 386576547930, 396881756318, 395441864896, 256796786759, 379788722359, 497952948395, 538020806697, 24958992521, 314712064270, 358683967529, 342725230613, 605669425382, 520766357525, 563562020935, 63869681801, 258424176900, 268189892865, 3578069046, 35873947794, 335275098310, 368740532295, 567263232146, 603825831999, 344226594956]
  | 6 => [78756446261, 226731491583, 145832017985, 363568496786, 371315048489, 519921533047, 111772106958, 275125436487, 430644068398, 438390620201, 40701788326, 200144781554, 2849308725, 267075780741, 573951901869, 69924880449, 133112856628, 301011108056, 454482264255, 176202121404, 317740810472, 94066835653, 200115355684, 468018462955, 25454379169, 186678050857, 334246445097, 176750919721, 155456962601, 199320404039, 418777596135, 544707444749, 337556865135, 135609319495, 39753482286, 43524751532, 24318836777, 272056320052, 292953981002, 121127501893, 213710274810, 285122822257, 556477776167, 390921912361, 550071959822, 79502835753, 572445818949, 253192634592, 315586183282, 83149783061, 382661755012, 24619516064, 28964225095, 232751890545, 303089647668, 387649503378, 423302660159, 127986565140, 275140641032, 290995437835, 454725074990, 490378231829, 330543333417, 17069113390]
  | 7 => [53631713301, 407627038939, 275689439332, 53390016622, 524228428018, 492714918118, 195683287279, 485741428737, 203231723644, 518746210483, 356234625060, 404263797016, 432432152783, 326312525879, 402280743191, 323760881705, 398004060201, 18004246658, 167176372412, 423434060025, 475472920864, 267969167401, 480360399008, 494876033303, 428845957156, 24935727207, 128606928997, 468207140885, 490578968847, 363579506864, 549865979957, 405386362933, 616941551681, 68586569908, 216585666601, 271725232337, 321784119349, 408749932814, 472461934657, 544588169402, 468232896548, 219914567923, 475970797823, 88377131201, 119156965430, 58998915222, 22251700314, 398315290812, 321449820430, 149504721117, 496942579834, 512797376689, 194768928966, 14851506230, 429801209875, 499855917097, 178011111493, 377925009650, 3325689908, 36466655303, 177340874932, 201806839996, 202869768440, 559757000767]
  | _ => []
def S127_cpT_L7_g1 : Nat → List Nat
  | 0 => [99302047906, 91265761474, 581840863273, 41464627228, 477903716388, 178484150346, 302753251564, 60228239536, 177234641128, 496570269765, 544118014145, 611255058485, 203967954985, 246345695448, 462241595558, 567566729319, 178627936276, 351510593770, 81194319913, 569958072422, 405519794333, 474121109524, 536728109286, 515606642885, 3980591223, 394020323566, 308737409187, 527445000213, 200703934709, 362699620594, 359991738404, 561023811772, 392641577001, 64157450292, 239060844596, 266388373744, 314363084854, 56017420463, 205921517741, 267120869595, 86451880127, 167835729991, 185433981108, 399142813717, 103639810122, 115352731689, 568029282498, 201320759543, 73241264311, 89882951754, 123278459062, 119521280049, 162943140069, 422985597126, 340349944082, 361785262330, 508901916742, 471753097257, 504183521351, 376880824595, 29167386791, 192092242157, 205436420237, 344240947236]
  | 1 => [503479533756, 245648326849, 611373547819, 61060939841, 83176587454, 324660560144, 457070543047, 274566283307, 278066626766, 467640123678, 590224359465, 183983079640, 364353945621, 132660330709, 212625195257, 378669760789, 422670762033, 428021252186, 101220417557, 159179604194, 169143828533, 256059506743, 405451309288, 236219400257, 253507862569, 338242437308, 511323668739, 528783114281, 6053429369, 292874354941, 595858685993, 152418975847, 437529477358, 585072115943, 103839367209, 481141194826, 76032442514, 143108014126, 427723456586, 407235919893, 547348676663, 414440292393, 141072007387, 555150672166, 608723468511, 174026391604, 261534056638, 145816354836, 37977981002, 252233187541, 309509554306, 457289957643, 495337537755, 61538325, 310296117289, 442031866081, 478925881385, 602941751337, 288485867572, 441458688130, 511299158306, 607794889002, 249808617546, 365898105070]
  | 2 => [432751181837, 511587844137, 293340119282, 590653030697, 44392710317, 256822870130, 323898441860, 309263204606, 93709729857, 376338776322, 89142722662, 496046899249, 510049648875, 338721964073, 403350945846, 221131112664, 360140767485, 6409617527, 160266584225, 531973734454, 21811626143, 13939507241, 525141344446, 183270506532, 238666449126, 264822915142, 58073874522, 103331135689, 386209087731, 108086100107, 275151519858, 460002885686, 342227091588, 440218288251, 499945373908, 604313223406, 315799240925, 321233748023, 372945911964, 609021132930, 25458639010, 102195593257, 107966693417, 133138939957, 320322928676, 587237622044, 77527515323, 188170830028, 200214511681, 369808441454, 379912519734, 511977586926, 240827564291, 440807456948, 186704134185, 118053929001, 178976260290, 369164288248, 98848014377, 265596567714, 400615145513, 198960021720, 212232437812, 250106740777]
  | 3 => [67771039923, 220662006014, 266194649162, 319605768343, 95350226985, 142013104317, 272082403381, 287737577730, 301207584809, 584994652234, 196040392817, 339157975105, 78980120752, 121780240593, 263115964540, 276636500152, 492853264579, 79528919081, 42061725767, 146604490793, 96837566505, 125222191310, 267196563527, 552502558823, 201134113014, 216988909819, 535365877831, 303115730997, 335411609746, 79641378886, 370191302721, 538178027708, 195640295662, 323791290439, 463148417065, 360876998878, 490162684126, 64735346709, 133006426153, 411344175316, 553546874900, 271626993774, 525069713700, 570095894602, 3213426825, 61822206129, 309963522148, 427745411085, 110846869661, 301525696737, 409915621657, 540339142859, 61840621671, 279498129596, 521133228220, 143904735250, 498796593441, 498858066034, 519122321699, 220072640747, 469028045087, 128633012287, 367615279351, 193829732393]
  | 4 => [195708583957, 289572978870, 573131522344, 394861805590, 406366715950, 421624480026, 378491699236, 457069821973, 459731370103, 490372989203, 553402826773, 570309345321, 584660484209, 500946370755, 280746524937, 510237540554, 335165325329, 340999995622, 219634598141, 614955941959, 286032658654, 584899625031, 586679517407, 103167623181, 103334346954, 38533791914, 3351773237, 16724852807, 232633925703, 608441401385, 70427344961, 99328131235, 202189504565, 334026965139, 287433031874, 343161110618, 268468944937, 569844957308, 208845471815, 601546948711, 232439742620, 511289917511, 178510233746, 245585805358, 511343329510, 62154407990, 116509835335, 45339705365, 80671604924, 216495226916, 309412626659, 196835147850, 81220403241, 594438521010, 451907878948, 125996892201, 295221330039, 589735198958, 339943686357, 138981802202, 191893733477, 250980728887, 37713674281, 159614107875]
  | 5 => [389371199712, 529742364897, 305821319209, 35215704233, 470379790455, 610116305118, 415592874164, 421256364272, 549182177496, 411476951053, 131914989780, 239086927925, 466656362696, 4915527836, 28362997890, 84600815657, 111427453130, 306162499649, 396973703422, 176755507271, 271735914662, 356419240170, 398290911510, 464049275138, 245425766547, 142079819996, 103665893522, 238085144617, 170741465134, 385813053511, 389418713137, 447851266301, 196943544391, 239916351692, 302978760747, 465112858695, 7855145116, 504209604722, 26439844004, 302473543721, 571285176452, 93515415748, 189025878204, 433575166026, 503505617084, 123654570195, 303017689101, 31800295592, 587655872724, 460656410780, 507506262086, 190875303977, 141973258292, 196313415920, 4052090933, 263388987596, 231966048513, 287773098154, 137451274457, 267285561434, 348844916957, 350438293623, 363522949319, 395575492773]
  | 6 => [444934389812, 446844043388, 174272741552, 583266271379, 110413938818, 177092952133, 268342591671, 532874461390, 536672338114, 71777321142, 200648294421, 334600208438, 466410078263, 547114844212]
  | _ => []
def S127_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L7_g0 (c % 8)
  | 1 => S127_cpT_L7_g1 (c % 8)
  | _ => []
def S127_cpT_L8_g0 : Nat → List Nat
  | 0 => [333614022863, 130153775314, 214097526825, 174073381052, 198701744435, 76284624986, 391045906604, 609149976881, 625100783719, 159135039601, 299307499738, 409103761624, 445625663789, 676053188914, 320818970873, 393531424975, 476636381394, 511273533719, 581271552130, 745781199154, 449326153984, 565052833882, 120628248706, 450238545961, 491966234751, 608959725878, 749391970591, 142125957361, 516001824972, 274470863154, 688560472272, 329901801513, 166208733387, 520346730537, 742970687607, 519079395455, 695337681145, 216252547202, 559376957564, 276590035161, 75390779564, 123903869231, 143258157259, 252480192818, 438187589911, 164147822809, 104788197606, 3419799642, 177053040843, 261596315809, 298385735919, 528518479915, 562272010261, 657186423010, 731354693762, 27892645929, 744148435074, 544999538937, 39624048929, 66594210009, 155902869525, 258020081705, 352689717436, 269447069900]
  | 1 => [573810344242, 17683513645, 370350096556, 430024360238, 685534871713, 209866850563, 399331361017, 653057458465, 251424801073, 455024771331, 589594886185, 447491801201, 539810005248, 633727746354, 716832702636, 609482506447, 364192596095, 379580842118, 640709558313, 189651419338, 376274026752, 518068371580, 91161559329, 488415428663, 762110476476, 48374153404, 524352356559, 679938425142, 443603091659, 671308316799, 744439677018, 218512818380, 496780706041, 108711313479, 229242699910, 659662766385, 294270664963, 695388668217, 753650892988, 53619589423, 697242616097, 731369504994, 54593257776, 122770030799, 557070090550, 268088967209, 333905264848, 620864798763, 726754132185, 738763800886, 418132000881, 676760125745, 317970907438, 345728024814, 401075863856, 678821822554, 752644915403, 178007310463, 378703249498, 110991704167, 681342861520, 731346305307, 110931804400, 433865687170]
  | 2 => [684472271157, 409100747001, 729338413264, 30748770591, 687688122617, 66399174783, 386670854431, 735586943079, 153011945596, 470526656555, 245395882191, 6467420287, 225969700905, 448833913145, 45734494380, 372040466562, 428189810927, 645861474507, 295877214411, 126993236098, 123999223938, 197337677865, 723748716615, 297400991979, 764548677938, 405134114906, 559254863999, 642359820491, 35400057039, 511753977946, 294793773294, 577301905612, 284216197379, 672178766059, 29175513157, 124429271248, 352139608105, 499444023415, 717684211920, 203705679962, 270548402442, 362966352178, 484269555920, 414705385599, 770513633414, 506078101760, 597102297397, 24914821250, 515109748954, 521870311707, 658328322297, 88947884235, 345079873649, 139288510753, 351128125639, 367274492193, 648216969319, 138991698050, 287844598072, 392660582519, 419741106393, 55438409841, 431802744959, 641992425493]
  | 3 => [703349457199, 173083394337, 524548833404, 436385480907, 126823432364, 229292900639, 485592203570, 216148214001, 377591955764, 448791839022, 90415693865, 168614428880, 345703842097, 317351723267, 110389821749, 544170901559, 645210374271, 47209513262, 190591664255, 635329839330, 665364791337, 275596378418, 566055469339, 695559979215, 743144882483, 161504493671, 332398788918, 638223188255, 20039991468, 336654893255, 269371834570, 342571483270, 360222949594, 451825959002, 667033993521, 463573745872, 594079449375, 37862703383, 720265281708, 378496090300, 650893590618, 746132406327, 492555010335, 737596080437, 657660051659, 584520958042, 690075795583, 726951395633, 741329076534, 148627849404, 165213962481, 183184588919, 414592008448, 585276195065, 239312175307, 281256919250, 439633445153, 169835364654, 282875068596, 10676994348, 21824798959, 643943760151, 288493469823, 594047467647]
  | 4 => [294224461954, 168115962164, 616718795018, 48673718510, 497314889932, 738925019443, 680316108995, 753617993916, 583855439915, 408265818315, 273946968259, 318675353866, 418834677976, 748675268897, 67912990946, 195289809026, 431508816112, 543603949611, 366331822170, 497596236025, 257818820679, 428820201596, 703546982618, 95441518800, 100746461311, 523898519665, 474883948657, 99713089792, 404459159671, 411119321215, 1427308732, 44757876777, 219140259930, 528106913980, 2497773786, 288072204343, 383922602291, 269519356038, 641891828001, 758753656962, 257305280801, 393265807403, 648256553148, 389390532911, 402883543095, 163523264814, 340846575719, 422076612735, 102471696425, 218616365259, 220219769081, 303362932995, 493629603930, 30980505803, 46738374786, 101071781929, 524003049713, 41549365338, 184954061040, 247597629483, 339646939177, 393361686767, 500417101865, 481994014847]
  | 5 => [496012689511, 565098971339, 681909879085, 568564449490, 31838568620, 37917688024, 337245438055, 507260436788, 54546399362, 410735739098, 461810893017, 481169375458, 746656301367, 433575362673, 510803312683, 85989654807, 567947952247, 671705137351, 84978237729, 770638086447, 6668550354, 456190001457, 705702461460, 119784538391, 127796510761, 427833098458, 715080270073, 168875720807, 432415834401, 751551971615, 134019809520, 598336864386, 54754869451, 116355236075, 568370790712, 42014540035, 216503156777, 444351774958, 718172782800, 115465125978, 612749607122, 308446298395, 228793122919, 311898079351, 619485462647, 195327361196, 232633205042, 373018984636, 220047081680, 372278362353, 425150382279, 459381538906, 578815852849, 622752301339, 22679388290, 702479925552, 731764752619, 128903676112, 306924093657, 398527103066, 181884617004, 535954391083, 571885682914, 697945096319]
  | 6 => [746836721735, 679529349424, 617488122139, 458541432875, 487016694065, 68518936689, 368820027697, 653690405153, 113263640784, 386334589207, 362595483828, 371214516244, 161259192528, 235342528801, 246864871596, 720610656386, 612814946431, 703651184949, 630681436386, 727010246725, 264331591963, 661387870332, 766261068083, 158061625623, 590077821146, 282018316329, 458961977399, 510704681243, 630221176993, 26013860075, 320641105989, 590122582316, 760036524227, 354479440107, 374216130759, 211232620671, 231638827169, 492808896752, 749648347177, 678499844383, 465701371994, 695376412951, 109393543298, 264365080842, 111572681014, 42111860946, 208459792425, 506594590763, 539634303100, 81256120375, 444744204391, 493003931952, 605303603402, 663365681457, 53323628585, 4507172983, 96776814810, 98568962178, 199394394242, 430616740047, 499876692271, 308499382581, 54795501778, 279548592435]
  | 7 => [342068756610, 588592972055, 530844352771, 706454618242, 333858472063, 359614054503, 389296160892, 581874614573, 33482145833, 88590385362, 271908864235, 440055824497, 308715258105, 374942203959, 418106966234, 214646718753, 296645951795, 350677500034, 616497742136, 72123613490, 264227061948, 771513975073, 58459291778, 168740847750, 185775161579, 243627982972, 465733812412, 301228687643, 123862646911, 622502543663, 734287888587, 478024368346, 561129324833, 633665356002, 667612414071, 666358776113, 714278502702, 117638103256, 560837427402, 156434038874, 357436883161, 33948041306, 54889087242, 733005217991, 349108633690, 701407297655, 752959553744, 150834381104, 275729940687, 31679381783, 615915258143, 156950331700, 542738612526, 125062217936, 374534242521, 433542463531, 80657580135, 126406033657, 429530087467, 477943562546, 670813061426, 173057769777, 628402946286, 133334237303]
  | _ => []
def S127_cpT_L8_g1 : Nat → List Nat
  | 0 => [299743248514, 326922338610, 329385836732, 213745926452, 244940472447, 294991823020, 355140436178, 152186060972, 522503258395, 764928786670, 61449634097, 112385589289, 209927536847, 254181376172, 328786706604, 465577115935, 680252145913, 722186535213, 104155382043, 415815893232, 221020160188, 410732527671, 276163658028, 290927673552, 458890674483, 478247518298, 11006116127, 106970153090, 664182259922, 698660028623, 129226899617, 531984744572, 597637070938, 618461200425, 554305323313, 637410279632, 693975449818, 52244774955, 723689603113, 327738458347, 492528336965, 234242375723, 288551010512, 408447156463, 600391549207, 78386168114, 515926262066, 518374031598, 327129956570, 353669546004, 557398819026, 5645205676, 383302172693, 608845299930, 685992050971, 536778965209, 747337613613, 258109014255, 595336757420, 255153930281, 479707005237, 207262974170, 32501137616, 197889032322]
  | 1 => [286919819571, 527499329577, 743637123331, 83459571995, 340088520912, 454529581097, 661544763651, 131920167036, 486335447296, 569022415083, 475153432617, 530821677159, 112440836335, 502624944252, 32132694146, 43477958873, 326242730191, 519971405954, 700977512489, 346837221683, 429942178075, 195424747724, 467439780078, 737529561371, 743886422188, 640260898857, 763880341783, 485228754, 563346538539, 291772432404, 335997305088, 448109543527, 329888825562, 343340089551, 163984638258, 105136324911, 161347862807, 347922825426, 763523760358, 158201086258, 259693281592, 562187469112, 186723533059, 264706850857, 6160253058, 710583779418, 43593629899, 570079576274, 711371587894, 424725512409, 507830468887, 685126254897, 119893000410, 215655842103, 273416650882, 613302141047, 54692806957, 4367515703, 113668456538, 401938907423, 657027039435, 235075797105, 259030974625, 266770513991]
  | 2 => [391724728361, 3356557599, 283543929137, 439628595483, 533056389140, 651271471417, 165347262769, 541983309879, 562060722306, 356735647951, 578905899295, 384004063467, 508053160241, 566439051570, 429572817020, 497321377922, 590861500642, 625662427316, 654061076660, 95131140299, 562788303155, 569197396178, 209910956332, 240681549996, 386649817388, 80217112881, 150849519826, 59086733332, 200881078292, 222482399362, 481838301488, 583536410930, 406169780529, 505584812239, 76187828532, 131765436506, 352711475512, 20215758919, 588119146668, 764036710705, 477658153267, 635422310441, 701212197067, 665155338281, 775453999339, 388215472336, 403826147447, 310421291196, 501898477856, 478685888768, 455141294193, 511126470786, 766693474431, 6718750955, 76075827507, 478352834865, 569355075833, 763666432119, 422010355920, 773475795231, 248785207495, 505235832956, 590326267994, 12283805903]
  | 3 => [447326060564, 250682212654, 371437797615, 300370690068, 732686188754, 339838697698, 127994560700, 388897833050, 449301250178, 723122258123, 156981526571, 555546443993, 299279843628, 304803151985, 573986046261, 31205556396, 60246196265, 505853772063, 770859860275]
  | _ => []
def S127_cpT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L8_g0 (c % 8)
  | 1 => S127_cpT_L8_g1 (c % 8)
  | _ => []
def S127_cpT_L9 : Nat → List Nat
  | 0 => [848546103351, 2138727514338, 2832856514819, 3076792516738, 8707954049283, 9334867886339, 2393259180087, 7811779330138, 1950415585335, 4219438629123, 4051024019715, 6609329520730, 7556996792546, 6134954393826, 479928320090, 1000293335299, 4885898133763, 675602563298, 8198214516995, 241039573047, 4575724634371, 9223496532194, 9393181032578, 822304899298, 2806424338487, 7379034767619, 1579356717282, 8405209579575, 3269496209634, 6694942015747, 7472299507971, 564419690722, 9044936622210, 9772001919031, 2281100345399, 2508639830071, 3552572539106, 10161439244418, 891427815683, 5661674176771, 7905666138338, 4228985979139, 9647029551363, 2152182710402, 4836618928354, 11073103134946, 11530642325730]
  | _ => []
def S127_cpT : Nat → Nat → List Nat
  | 4 => S127_cpT_L4
  | 5 => S127_cpT_L5
  | 6 => S127_cpT_L6
  | 7 => S127_cpT_L7
  | 8 => S127_cpT_L8
  | 9 => S127_cpT_L9
  | _ => fun _ => []
def S127_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2]
  | _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 3, 4, 9, 10, 11, 18, 20, 22, 24, 28, 33, 34, 35, 37, 40, 45, 46, 50, 51, 54, 56, 57, 59, 60, 60, 60, 62, 65, 65, 67, 69, 69]
  | _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 7, 11, 14, 18, 20, 21, 24, 25, 25, 29, 30, 31, 36, 40, 42, 46, 51, 52, 56, 57, 60, 62, 64, 67, 69, 71, 72, 72, 73, 75, 77, 80, 80, 81, 82, 83, 84, 86, 87, 88, 91, 94, 96, 99, 100, 102, 102, 105, 106, 109, 110, 113, 114, 115, 115, 116, 117, 119, 122, 123]
  | 1 => [124, 126, 126, 128, 131, 135, 138, 139, 139, 139, 140, 142, 143, 144, 145, 145, 150, 153, 155, 159, 160, 163, 166, 167, 169, 172, 174, 179, 181, 181, 183, 184, 186, 191, 195, 199, 199, 201, 202, 203, 204, 207, 211, 216, 219, 219, 219, 219, 221, 225, 226, 229, 229, 235, 240, 241, 243, 247, 250, 254, 255, 255, 256, 259]
  | 2 => [265, 266, 269, 269, 269, 270, 276, 277, 278, 279, 283, 283, 286, 288, 291, 294, 297, 298, 298, 300, 300, 300, 302, 304, 304, 306, 308, 309, 311, 312, 313, 316, 317, 319, 324, 327, 329, 332, 335, 336, 336, 341, 346, 347, 347, 347, 347, 348, 350, 353, 356, 357, 359, 361]
  | _ => []
def S127_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 5, 7, 8, 8, 10, 12, 14, 16, 17, 22, 22, 23, 24, 27, 29, 30, 32, 32, 33, 35, 35, 35, 39, 40, 42, 43, 44, 44, 47, 47, 49, 52, 55, 56, 56, 57, 58, 61, 64, 67, 71, 71, 76, 80, 82, 83, 83, 86, 88, 91, 93, 98, 102, 104, 106, 107, 108, 110, 114, 116, 117, 120]
  | 1 => [124, 124, 126, 130, 132, 132, 134, 137, 138, 141, 145, 146, 147, 150, 154, 158, 160, 161, 161, 164, 164, 166, 169, 171, 173, 174, 175, 178, 179, 180, 182, 184, 185, 186, 189, 193, 196, 197, 199, 200, 201, 204, 208, 210, 212, 217, 221, 223, 226, 230, 231, 234, 236, 238, 239, 239, 240, 241, 242, 244, 251, 253, 260, 263]
  | 2 => [267, 271, 273, 274, 275, 276, 276, 278, 282, 284, 289, 291, 294, 299, 303, 306, 307, 311, 313, 315, 318, 318, 321, 326, 332, 333, 336, 338, 341, 343, 344, 346, 348, 351, 353, 355, 356, 359, 360, 362, 363, 367, 369, 370, 372, 374, 374, 375, 376, 376, 377, 383, 383, 383, 384, 386, 387, 390, 394, 395, 396, 396, 399, 403]
  | 3 => [405, 408, 411, 412, 416, 417, 418, 420, 423, 425, 427, 428, 429, 431, 433, 435, 438, 441, 446, 447, 450, 451, 452, 453, 454, 456, 458, 461, 461, 463, 465, 465, 465, 469, 472, 473, 475, 475, 477, 479, 481, 488, 489, 491, 493, 494, 496, 497, 500, 501, 504, 506, 506, 509, 512, 513, 514, 515, 517, 517, 518, 519, 523, 524]
  | 4 => [528, 530, 531, 532, 535, 535, 536, 538, 540, 542, 542, 543, 544, 544, 545, 545, 549, 550, 552, 556, 556, 557, 559, 560, 563, 566, 568, 569, 571, 572, 577, 579, 580, 583, 587, 589, 594, 594, 599, 601, 604, 607, 608, 609, 610, 611, 612, 613, 615, 616, 616, 617, 618, 620, 621, 623, 624, 624, 629, 629, 634, 638, 639, 640]
  | 5 => [640, 640, 642, 644, 646, 647, 648, 650, 651, 653, 653, 655, 657, 659, 660, 661, 661, 663, 666, 669, 670, 672, 674, 676, 680, 683, 686, 692, 694, 695, 698, 701, 702, 704, 708, 714, 716, 719, 721, 721, 722, 724, 728, 731, 733, 735, 735, 735, 736, 739, 741, 744, 745, 746, 747, 748, 752, 753, 756, 759, 761, 763, 765, 767]
  | 6 => [771, 773, 774, 781, 782, 782, 782, 784, 785, 786, 788, 790, 791, 791, 793, 794, 798, 799, 802, 804, 806, 808, 810, 811, 813, 815, 818, 819, 820, 822, 823, 826, 827, 830, 834, 834, 835, 835, 838, 838, 840, 841, 842, 845, 851, 856, 857, 858, 860, 861, 864, 865, 868, 868, 868, 870, 873, 877, 877, 878, 879, 881, 882, 883]
  | 7 => [884, 886, 888, 890, 897, 898, 900, 905, 910]
  | _ => []
def S127_cbT_L8 : Nat → List Nat
  | 0 => [0, 1, 3, 5, 9, 10, 13, 14, 20, 22, 22, 26, 27, 29, 31, 32, 35, 37, 39, 39, 40, 44, 45, 45, 46, 47, 54, 55, 57, 58, 62, 63, 65, 68, 69, 69, 72, 75, 75, 79, 80, 80, 83, 86, 86, 86, 88, 89, 89, 89, 90, 92, 95, 97, 100, 101, 103, 106, 109, 111, 111, 114, 114, 116]
  | 1 => [121, 123, 126, 129, 131, 132, 133, 134, 136, 138, 139, 142, 146, 147, 148, 149, 149, 151, 153, 156, 158, 160, 162, 164, 167, 170, 170, 171, 173, 175, 179, 179, 179, 181, 185, 187, 189, 192, 193, 195, 196, 199, 199, 202, 205, 205, 206, 208, 209, 209, 213, 217, 220, 222, 223, 227, 229, 231, 234, 235, 236, 237, 240, 241]
  | 2 => [246, 249, 251, 253, 254, 256, 257, 259, 262, 264, 265, 265, 266, 270, 274, 276, 278, 279, 282, 283, 284, 286, 288, 290, 293, 296, 299, 299, 301, 304, 309, 309, 313, 319, 319, 319, 323, 324, 325, 325, 328, 332, 333, 333, 335, 338, 340, 341, 343, 343, 347, 347, 347, 350, 352, 353, 355, 359, 361, 362, 364, 365, 367, 368]
  | 3 => [374, 377, 380, 382, 385, 385, 386, 387, 388, 389, 392, 392, 394, 396, 400, 402, 404, 407, 409, 413, 417, 419, 423, 424, 426, 428, 429, 433, 435, 438, 439, 444, 445, 445, 446, 449, 450, 452, 453, 456, 460, 462, 463, 464, 467, 470, 475, 476, 479, 483, 485, 487, 489, 492, 494, 495, 497, 498, 498, 499, 501, 504, 509, 510]
  | 4 => [511, 515, 519, 520, 522, 525, 526, 530, 532, 534, 535, 536, 537, 538, 541, 542, 546, 549, 551, 553, 553, 557, 558, 560, 562, 562, 563, 564, 567, 568, 569, 569, 569, 571, 573, 574, 579, 583, 586, 588, 590, 590, 595, 597, 601, 603, 603, 605, 606, 606, 608, 610, 611, 612, 614, 615, 618, 620, 622, 625, 628, 632, 633, 633]
  | 5 => [636, 637, 641, 646, 647, 647, 648, 649, 651, 654, 659, 662, 662, 662, 665, 667, 669, 669, 672, 674, 677, 680, 683, 684, 685, 687, 689, 690, 693, 698, 700, 703, 705, 705, 707, 709, 710, 714, 715, 716, 718, 719, 723]
  | _ => []
def S127_cbT_L9 : Nat → List Nat
  | 0 => [0, 2, 6, 8, 8, 10, 13, 14, 15, 15, 17, 19, 23, 26, 26, 26, 28, 31, 32, 34, 36, 38, 41, 43, 47]
  | _ => []
def S127_cbT : Nat → Nat → List Nat
  | 4 => S127_cbT_L4
  | 5 => S127_cbT_L5
  | 6 => S127_cbT_L6
  | 7 => S127_cbT_L7
  | 8 => S127_cbT_L8
  | 9 => S127_cbT_L9
  | _ => fun _ => []
def S127_cbAt (s b : Nat) : Nat := (S127_cbT s (b / 64)).getD (b % 64) 0
def S127_cpAt (s i : Nat) : Nat := (S127_cpT s (i / 64)).getD (i % 64) 0
def S127_cvAt (k : Nat) : Nat :=
  let e := (S127_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def S127_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d1_0 roots_d1_0 9 s ws hint
  | 1 => checkCutEntry dom_d4_0 roots_d4_0 9 s ws hint
  | 2 => checkCutEntry dom_d2_2 roots_d2_2 8 s ws hint
  | 3 => checkCutEntry dom_d8_8 roots_d8_8 9 s ws hint
  | 4 => checkCutEntry dom_d64_64 roots_d64_64 8 s ws hint
  | 5 => checkCutEntry dom_d18_18 roots_d18_18 6 s ws hint
  | 6 => checkCutEntry dom_d2_0 roots_d2_0 7 s ws hint
  | 7 => checkCutEntry dom_d66_64 roots_d66_64 6 s ws hint
  | 8 => checkCutEntry dom_d32_32 roots_d32_32 7 s ws hint
  | 9 => checkCutEntry dom_d1_1 roots_d1_1 8 s ws hint
  | 10 => checkCutEntry dom_d7_6 roots_d7_6 5 s ws hint
  | 11 => checkCutEntry dom_d34_34 roots_d34_34 5 s ws hint
  | 12 => checkCutEntry dom_d33_33 roots_d33_33 6 s ws hint
  | 13 => checkCutEntry dom_d24_24 roots_d24_24 5 s ws hint
  | 14 => checkCutEntry dom_d26_24 roots_d26_24 3 s ws hint
  | 15 => checkCutEntry dom_d66_66 roots_d66_66 6 s ws hint
  | 16 => checkCutEntry dom_d21_20 roots_d21_20 5 s ws hint
  | 17 => checkCutEntry dom_d90_88 roots_d90_88 2 s ws hint
  | 18 => checkCutEntry dom_d21_17 roots_d21_17 5 s ws hint
  | 19 => checkCutEntry dom_d3_1 roots_d3_1 5 s ws hint
  | 20 => checkCutEntry dom_d5_5 roots_d5_5 6 s ws hint
  | 21 => checkCutEntry dom_d21_21 roots_d21_21 5 s ws hint
  | 22 => checkCutEntry dom_d23_22 roots_d23_22 4 s ws hint
  | 23 => checkCutEntry dom_d40_40 roots_d40_40 6 s ws hint
  | 24 => checkCutEntry dom_d72_72 roots_d72_72 7 s ws hint
  | 25 => checkCutEntry dom_d106_98 roots_d106_98 2 s ws hint
  | _ => false
def S127_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (S127_cpAt s) (fun k => S127_checkCutByIdx s ws (S127_cvAt k)) (h1 / S127_CM s) 12
    (S127_cbAt s (h1 % S127_CM s)) (S127_cbAt s (h1 % S127_CM s + 1))
def S127_cutHit (s : Nat) (ws : List Nat) : Bool := S127_cutHitH s (hk 0 ws) ws
theorem S127_cutHitH_sound {u ys} (h : S127_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 S127_goalM u ys := by
  unfold S127_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : S127_checkCutByIdx u ys (S127_cvAt k) = true := hk1
  unfold S127_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d64_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d26_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d90_88 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d40_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d106_98 _ hc
  · contradiction
theorem S127_cutHit_sound {u ys} (h : S127_cutHit u ys = true) : ¬ RunD dom_127 S127_goalM u ys := S127_cutHitH_sound h
def S127_symsG : List (List (Nat × Nat)) := []
theorem S127_symsG_ok : S127_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms S127_goalM == S127_goalM)) = true := by decide +kernel
def S127_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def S127_xsG : List Nat := []
def S127_oriP (cz : List Nat) : List Nat := pickMin 0 cz S127_symsG cz (hk 0 cz)
def S127_oriC (zs : List Nat) : List Nat := capply dom_127 S127_goalM (csel (ckeys S127_xsG S127_goalM zs) S127_netG) zs
def S127_ori (zs : List Nat) : List Nat := S127_oriP (S127_oriC zs)
theorem S127_ori_ok {u ys} (h : RunD dom_127 S127_goalM u ys) : RunD dom_127 S127_goalM u (S127_ori ys) :=
  pickMin_runD 0 (S127_oriC ys) (capply_runD (csel (ckeys S127_xsG S127_goalM ys) S127_netG) ys h) S127_symsG (S127_oriC ys) (hk 0 (S127_oriC ys)) S127_symsG_ok (capply_runD (csel (ckeys S127_xsG S127_goalM ys) S127_netG) ys h)
def S127_Z (s : Nat) := bar dom_127 S127_goalM S127_pairsG S127_r1sG S127_r2sG S127_mpG S127_SD S127_SS S127_NN S127_htAt S127_idxH S127_ori 0 S127_pool6G S127_cutHitH s
theorem S127_z0 : ∀ i, 0 ≤ i → i < 0 → S127_Z 0 i = true := by omega
theorem S127_z1 : ∀ i, 0 ≤ i → i < 0 → S127_Z 1 i = true := by omega
theorem S127_z2 : ∀ i, 0 ≤ i → i < 0 → S127_Z 2 i = true := by omega
theorem S127_z3 : ∀ i, 0 ≤ i → i < 0 → S127_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z4 : ∀ i, 0 ≤ i → i < 1 → S127_Z 4 i = true :=
  span_ok (by decide +kernel : span (S127_Z 4) 1 0 = true)
theorem S127_z5_0 : span (S127_Z 5) 4 0 = true := by decide +kernel
theorem S127_z5_1 : span (S127_Z 5) 4 4 = true := by decide +kernel
theorem S127_z5_2 : span (S127_Z 5) 4 8 = true := by decide +kernel
theorem S127_z5_3 : span (S127_Z 5) 2 12 = true := by decide +kernel
theorem S127_z5 : ∀ i, 0 ≤ i → i < 14 → S127_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok S127_z5_0 i (by omega) (by omega) else span_ok S127_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok S127_z5_2 i (by omega) (by omega) else span_ok S127_z5_3 i (by omega) (by omega)))
theorem S127_z6_0 : span (S127_Z 6) 4 0 = true := by decide +kernel
theorem S127_z6_1 : span (S127_Z 6) 4 4 = true := by decide +kernel
theorem S127_z6_2 : span (S127_Z 6) 4 8 = true := by decide +kernel
theorem S127_z6_3 : span (S127_Z 6) 4 12 = true := by decide +kernel
theorem S127_z6_4 : span (S127_Z 6) 4 16 = true := by decide +kernel
theorem S127_z6_5 : span (S127_Z 6) 4 20 = true := by decide +kernel
theorem S127_z6_6 : span (S127_Z 6) 4 24 = true := by decide +kernel
theorem S127_z6_7 : span (S127_Z 6) 4 28 = true := by decide +kernel
theorem S127_z6_8 : span (S127_Z 6) 4 32 = true := by decide +kernel
theorem S127_z6_9 : span (S127_Z 6) 4 36 = true := by decide +kernel
theorem S127_z6_10 : span (S127_Z 6) 4 40 = true := by decide +kernel
theorem S127_z6_11 : span (S127_Z 6) 4 44 = true := by decide +kernel
theorem S127_z6_12 : span (S127_Z 6) 4 48 = true := by decide +kernel
theorem S127_z6_13 : span (S127_Z 6) 4 52 = true := by decide +kernel
theorem S127_z6_14 : span (S127_Z 6) 4 56 = true := by decide +kernel
theorem S127_z6_15 : span (S127_Z 6) 4 60 = true := by decide +kernel
theorem S127_z6_16 : span (S127_Z 6) 4 64 = true := by decide +kernel
theorem S127_z6_17 : span (S127_Z 6) 3 68 = true := by decide +kernel
theorem S127_z6 : ∀ i, 0 ≤ i → i < 71 → S127_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 36 then (if h1 : i < 16 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok S127_z6_0 i (by omega) (by omega) else span_ok S127_z6_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok S127_z6_2 i (by omega) (by omega) else span_ok S127_z6_3 i (by omega) (by omega))) else (if h2 : i < 24 then (if h3 : i < 20 then span_ok S127_z6_4 i (by omega) (by omega) else span_ok S127_z6_5 i (by omega) (by omega)) else (if h3 : i < 28 then span_ok S127_z6_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok S127_z6_7 i (by omega) (by omega) else span_ok S127_z6_8 i (by omega) (by omega))))) else (if h1 : i < 52 then (if h2 : i < 44 then (if h3 : i < 40 then span_ok S127_z6_9 i (by omega) (by omega) else span_ok S127_z6_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok S127_z6_11 i (by omega) (by omega) else span_ok S127_z6_12 i (by omega) (by omega))) else (if h2 : i < 60 then (if h3 : i < 56 then span_ok S127_z6_13 i (by omega) (by omega) else span_ok S127_z6_14 i (by omega) (by omega)) else (if h3 : i < 64 then span_ok S127_z6_15 i (by omega) (by omega) else (if h4 : i < 68 then span_ok S127_z6_16 i (by omega) (by omega) else span_ok S127_z6_17 i (by omega) (by omega))))))
theorem S127_z7_0 : span (S127_Z 7) 4 0 = true := by decide +kernel
theorem S127_z7_1 : span (S127_Z 7) 4 4 = true := by decide +kernel
theorem S127_z7_2 : span (S127_Z 7) 4 8 = true := by decide +kernel
theorem S127_z7_3 : span (S127_Z 7) 4 12 = true := by decide +kernel
theorem S127_z7_4 : span (S127_Z 7) 4 16 = true := by decide +kernel
theorem S127_z7_5 : span (S127_Z 7) 4 20 = true := by decide +kernel
theorem S127_z7_6 : span (S127_Z 7) 4 24 = true := by decide +kernel
theorem S127_z7_7 : span (S127_Z 7) 4 28 = true := by decide +kernel
theorem S127_z7_8 : span (S127_Z 7) 4 32 = true := by decide +kernel
theorem S127_z7_9 : span (S127_Z 7) 4 36 = true := by decide +kernel
theorem S127_z7_10 : span (S127_Z 7) 4 40 = true := by decide +kernel
theorem S127_z7_11 : span (S127_Z 7) 4 44 = true := by decide +kernel
theorem S127_z7_12 : span (S127_Z 7) 4 48 = true := by decide +kernel
theorem S127_z7_13 : span (S127_Z 7) 4 52 = true := by decide +kernel
theorem S127_z7_14 : span (S127_Z 7) 4 56 = true := by decide +kernel
theorem S127_z7_15 : span (S127_Z 7) 4 60 = true := by decide +kernel
theorem S127_z7_16 : span (S127_Z 7) 4 64 = true := by decide +kernel
theorem S127_z7_17 : span (S127_Z 7) 4 68 = true := by decide +kernel
theorem S127_z7_18 : span (S127_Z 7) 4 72 = true := by decide +kernel
theorem S127_z7_19 : span (S127_Z 7) 4 76 = true := by decide +kernel
theorem S127_z7_20 : span (S127_Z 7) 4 80 = true := by decide +kernel
theorem S127_z7_21 : span (S127_Z 7) 4 84 = true := by decide +kernel
theorem S127_z7_22 : span (S127_Z 7) 4 88 = true := by decide +kernel
theorem S127_z7_23 : span (S127_Z 7) 4 92 = true := by decide +kernel
theorem S127_z7_24 : span (S127_Z 7) 4 96 = true := by decide +kernel
theorem S127_z7_25 : span (S127_Z 7) 4 100 = true := by decide +kernel
theorem S127_z7_26 : span (S127_Z 7) 4 104 = true := by decide +kernel
theorem S127_z7_27 : span (S127_Z 7) 4 108 = true := by decide +kernel
theorem S127_z7_28 : span (S127_Z 7) 4 112 = true := by decide +kernel
theorem S127_z7_29 : span (S127_Z 7) 4 116 = true := by decide +kernel
theorem S127_z7_30 : span (S127_Z 7) 4 120 = true := by decide +kernel
theorem S127_z7_31 : span (S127_Z 7) 4 124 = true := by decide +kernel
theorem S127_z7_32 : span (S127_Z 7) 4 128 = true := by decide +kernel
theorem S127_z7_33 : span (S127_Z 7) 4 132 = true := by decide +kernel
theorem S127_z7_34 : span (S127_Z 7) 4 136 = true := by decide +kernel
theorem S127_z7_35 : span (S127_Z 7) 4 140 = true := by decide +kernel
theorem S127_z7_36 : span (S127_Z 7) 4 144 = true := by decide +kernel
theorem S127_z7_37 : span (S127_Z 7) 4 148 = true := by decide +kernel
theorem S127_z7_38 : span (S127_Z 7) 4 152 = true := by decide +kernel
theorem S127_z7_39 : span (S127_Z 7) 4 156 = true := by decide +kernel
theorem S127_z7_40 : span (S127_Z 7) 2 160 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 162 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 80 then (if h1 : i < 40 then (if h2 : i < 20 then (if h3 : i < 8 then (if h4 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else span_ok S127_z7_1 i (by omega) (by omega)) else (if h4 : i < 12 then span_ok S127_z7_2 i (by omega) (by omega) else (if h5 : i < 16 then span_ok S127_z7_3 i (by omega) (by omega) else span_ok S127_z7_4 i (by omega) (by omega)))) else (if h3 : i < 28 then (if h4 : i < 24 then span_ok S127_z7_5 i (by omega) (by omega) else span_ok S127_z7_6 i (by omega) (by omega)) else (if h4 : i < 32 then span_ok S127_z7_7 i (by omega) (by omega) else (if h5 : i < 36 then span_ok S127_z7_8 i (by omega) (by omega) else span_ok S127_z7_9 i (by omega) (by omega))))) else (if h2 : i < 60 then (if h3 : i < 48 then (if h4 : i < 44 then span_ok S127_z7_10 i (by omega) (by omega) else span_ok S127_z7_11 i (by omega) (by omega)) else (if h4 : i < 52 then span_ok S127_z7_12 i (by omega) (by omega) else (if h5 : i < 56 then span_ok S127_z7_13 i (by omega) (by omega) else span_ok S127_z7_14 i (by omega) (by omega)))) else (if h3 : i < 68 then (if h4 : i < 64 then span_ok S127_z7_15 i (by omega) (by omega) else span_ok S127_z7_16 i (by omega) (by omega)) else (if h4 : i < 72 then span_ok S127_z7_17 i (by omega) (by omega) else (if h5 : i < 76 then span_ok S127_z7_18 i (by omega) (by omega) else span_ok S127_z7_19 i (by omega) (by omega)))))) else (if h1 : i < 120 then (if h2 : i < 100 then (if h3 : i < 88 then (if h4 : i < 84 then span_ok S127_z7_20 i (by omega) (by omega) else span_ok S127_z7_21 i (by omega) (by omega)) else (if h4 : i < 92 then span_ok S127_z7_22 i (by omega) (by omega) else (if h5 : i < 96 then span_ok S127_z7_23 i (by omega) (by omega) else span_ok S127_z7_24 i (by omega) (by omega)))) else (if h3 : i < 108 then (if h4 : i < 104 then span_ok S127_z7_25 i (by omega) (by omega) else span_ok S127_z7_26 i (by omega) (by omega)) else (if h4 : i < 112 then span_ok S127_z7_27 i (by omega) (by omega) else (if h5 : i < 116 then span_ok S127_z7_28 i (by omega) (by omega) else span_ok S127_z7_29 i (by omega) (by omega))))) else (if h2 : i < 140 then (if h3 : i < 128 then (if h4 : i < 124 then span_ok S127_z7_30 i (by omega) (by omega) else span_ok S127_z7_31 i (by omega) (by omega)) else (if h4 : i < 132 then span_ok S127_z7_32 i (by omega) (by omega) else (if h5 : i < 136 then span_ok S127_z7_33 i (by omega) (by omega) else span_ok S127_z7_34 i (by omega) (by omega)))) else (if h3 : i < 152 then (if h4 : i < 144 then span_ok S127_z7_35 i (by omega) (by omega) else (if h5 : i < 148 then span_ok S127_z7_36 i (by omega) (by omega) else span_ok S127_z7_37 i (by omega) (by omega))) else (if h4 : i < 156 then span_ok S127_z7_38 i (by omega) (by omega) else (if h5 : i < 160 then span_ok S127_z7_39 i (by omega) (by omega) else span_ok S127_z7_40 i (by omega) (by omega)))))))
theorem S127_z8_0 : span (S127_Z 8) 4 0 = true := by decide +kernel
theorem S127_z8_1 : span (S127_Z 8) 4 4 = true := by decide +kernel
theorem S127_z8_2 : span (S127_Z 8) 4 8 = true := by decide +kernel
theorem S127_z8_3 : span (S127_Z 8) 4 12 = true := by decide +kernel
theorem S127_z8_4 : span (S127_Z 8) 4 16 = true := by decide +kernel
theorem S127_z8_5 : span (S127_Z 8) 4 20 = true := by decide +kernel
theorem S127_z8_6 : span (S127_Z 8) 4 24 = true := by decide +kernel
theorem S127_z8_7 : span (S127_Z 8) 4 28 = true := by decide +kernel
theorem S127_z8_8 : span (S127_Z 8) 4 32 = true := by decide +kernel
theorem S127_z8_9 : span (S127_Z 8) 4 36 = true := by decide +kernel
theorem S127_z8_10 : span (S127_Z 8) 4 40 = true := by decide +kernel
theorem S127_z8_11 : span (S127_Z 8) 4 44 = true := by decide +kernel
theorem S127_z8_12 : span (S127_Z 8) 4 48 = true := by decide +kernel
theorem S127_z8_13 : span (S127_Z 8) 4 52 = true := by decide +kernel
theorem S127_z8_14 : span (S127_Z 8) 4 56 = true := by decide +kernel
theorem S127_z8_15 : span (S127_Z 8) 4 60 = true := by decide +kernel
theorem S127_z8_16 : span (S127_Z 8) 4 64 = true := by decide +kernel
theorem S127_z8_17 : span (S127_Z 8) 4 68 = true := by decide +kernel
theorem S127_z8_18 : span (S127_Z 8) 4 72 = true := by decide +kernel
theorem S127_z8_19 : span (S127_Z 8) 4 76 = true := by decide +kernel
theorem S127_z8_20 : span (S127_Z 8) 4 80 = true := by decide +kernel
theorem S127_z8_21 : span (S127_Z 8) 4 84 = true := by decide +kernel
theorem S127_z8_22 : span (S127_Z 8) 4 88 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 92 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 44 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else span_ok S127_z8_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok S127_z8_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok S127_z8_3 i (by omega) (by omega) else span_ok S127_z8_4 i (by omega) (by omega)))) else (if h2 : i < 32 then (if h3 : i < 24 then span_ok S127_z8_5 i (by omega) (by omega) else (if h4 : i < 28 then span_ok S127_z8_6 i (by omega) (by omega) else span_ok S127_z8_7 i (by omega) (by omega))) else (if h3 : i < 36 then span_ok S127_z8_8 i (by omega) (by omega) else (if h4 : i < 40 then span_ok S127_z8_9 i (by omega) (by omega) else span_ok S127_z8_10 i (by omega) (by omega))))) else (if h1 : i < 68 then (if h2 : i < 56 then (if h3 : i < 48 then span_ok S127_z8_11 i (by omega) (by omega) else (if h4 : i < 52 then span_ok S127_z8_12 i (by omega) (by omega) else span_ok S127_z8_13 i (by omega) (by omega))) else (if h3 : i < 60 then span_ok S127_z8_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok S127_z8_15 i (by omega) (by omega) else span_ok S127_z8_16 i (by omega) (by omega)))) else (if h2 : i < 80 then (if h3 : i < 72 then span_ok S127_z8_17 i (by omega) (by omega) else (if h4 : i < 76 then span_ok S127_z8_18 i (by omega) (by omega) else span_ok S127_z8_19 i (by omega) (by omega))) else (if h3 : i < 84 then span_ok S127_z8_20 i (by omega) (by omega) else (if h4 : i < 88 then span_ok S127_z8_21 i (by omega) (by omega) else span_ok S127_z8_22 i (by omega) (by omega))))))
theorem S127_z9_0 : span (S127_Z 9) 4 0 = true := by decide +kernel
theorem S127_z9_1 : span (S127_Z 9) 4 4 = true := by decide +kernel
theorem S127_z9_2 : span (S127_Z 9) 4 8 = true := by decide +kernel
theorem S127_z9_3 : span (S127_Z 9) 3 12 = true := by decide +kernel
theorem S127_z9 : ∀ i, 0 ≤ i → i < 15 → S127_Z 9 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok S127_z9_0 i (by omega) (by omega) else span_ok S127_z9_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok S127_z9_2 i (by omega) (by omega) else span_ok S127_z9_3 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z10 : ∀ i, 0 ≤ i → i < 1 → S127_Z 10 i = true :=
  span_ok (by decide +kernel : span (S127_Z 10) 1 0 = true)
theorem S127_checked (s : Nat) (hs : s ≤ 10) : ∀ i < S127_NN s, S127_Z s i = true := by
  interval_cases s
  · exact fun i hi => S127_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z8 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z9 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z10 i (Nat.zero_le i) hi
def S127_RootG (s : Nat) : Bool :=
  scr dom_127 S127_goalM s S127_pool6G S127_xsM || S127_cutHit s (S127_ori S127_xsM) || found S127_SS S127_NN S127_idx s (S127_ori S127_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_rootChecked : span S127_RootG 5 6 = true := by decide +kernel
theorem S127_proper_failG : ∀ zs ∈ S127_xsM.sublists, zs ≠ S127_xsM → unorientedCov S127_pairsG zs = false := by decide +kernel
theorem S127_noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 S127_goalM s S127_xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok S127_rootChecked s hmin (by omega)
  unfold S127_RootG at hr
  rw [scr_no S127_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S127_cutHit_sound hcut (S127_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S127_SD_eq (by decide +kernel) S127_ori_ok S127_cutHitH_sound S127_checked s hs _ hf.1 (Run.perm hf.2 (S127_ori_ok h))
theorem S127_noCircuit : Lower dom_127 roots_127 goalT 11 :=
  noCircuit_gen (cap := 10) (pairs := S127_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) S127_proper_failG S127_noRunFull
theorem low_127 : Lower dom_127 roots_127 goalT 11 := S127_noCircuit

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 13]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112673__k11_aux

theorem PEqualNP.Outside.V_meta_112673__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282224387617190257602955417590169600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282224387617190257602955417590169600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112673__k11_aux.upper, PEqualNP.Outside.V_meta_112673__k11_aux.lower⟩
