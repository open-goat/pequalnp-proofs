import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113346__k11_aux

def tabT : ℕ := 0xffffffffffeeff80 * 2 ^ 64 + 0xfffff0c000000000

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

def dom_d13_4 : Nat := (22518341739479120 * 18446744073709551616 + 22518341739479120)
set_option maxRecDepth 100000 in
def roots_d13_4 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd13_4_pairsG : List (Nat × Nat) := [(6, 38), (20, 52), (22, 54), (22, 86), (36, 38), (36, 52), (36, 100), (68, 100), (70, 86), (70, 102), (84, 86), (84, 116)]
set_option maxRecDepth 100000 in
def Sd13_4_r1sG : List Nat := [6, 20, 22, 22, 36, 36, 36, 68, 70, 70, 84, 84]
set_option maxRecDepth 100000 in
def Sd13_4_r2sG : List Nat := [38, 52, 54, 86, 38, 52, 100, 100, 86, 102, 86, 116]
def Sd13_4_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd13_4_pool6G : List Nat := []
def Sd13_4_xsM : List Nat := roots_d13_4.map (· &&& dom_d13_4)
def Sd13_4_goalM : Nat := goalT &&& dom_d13_4
def Sd13_4_NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def Sd13_4_dictT : Nat → List Nat
  | 0 => [(18014673391583296 * 18446744073709551616 + 18014673391583296), (22517998142095360 * 18446744073709551616 + 22517998142095360), (22518341734236160 * 18446744073709551616 + 22518341734236160), (22518341739479120 * 18446744073709551616 + 18014673387388928), (22518341739479040 * 18446744073709551616 + 0), (22518341739479120 * 18446744073709551616 + 0), (22518341734236160 * 18446744073709551616 + 0), (22518341739479120 * 18446744073709551616 + 22518341734236160), (22517998142095360 * 18446744073709551616 + 0), (22518341739479120 * 18446744073709551616 + 22517998142095360), 22518341739479120, (5242960 * 18446744073709551616 + 5242960), (22518341738430528 * 18446744073709551616 + 22518341738430528)]
  | _ => []
def Sd13_4_wireAt (i : Nat) : Nat := (Sd13_4_dictT (i / 64)).getD (i % 64) 0
def Sd13_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 6, 7], [0, 8, 2, 9]]
  | _ => []
def Sd13_4_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 6, 2, 5], [10, 0, 1, 2], [10, 0, 1, 2, 5], [0, 8, 1, 2, 5], [0, 1, 2, 5, 9], [0, 1, 2, 5], [11, 0, 1, 2, 5], [11, 0, 1, 5], [0, 1, 2, 12, 5]]
  | _ => []
def Sd13_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 5]]
  | _ => []
def Sd13_4_stT : Nat → Nat → List (List Nat)
  | 3 => Sd13_4_stT_L3
  | 4 => Sd13_4_stT_L4
  | 5 => Sd13_4_stT_L5
  | _ => fun _ => []
def Sd13_4_SS (s j : Nat) : List Nat := ((Sd13_4_stT s (j / 64)).getD (j % 64) []).map Sd13_4_wireAt
def Sd13_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd13_4_SS s j).map (fun w => (w, projBit Sd13_4_r1sG w, projBit Sd13_4_r2sG w))
theorem Sd13_4_SD_eq (s j : Nat) :
    Sd13_4_SD s j = (Sd13_4_SS s j).map (fun w => (w, projBit Sd13_4_r1sG w, projBit Sd13_4_r2sG w)) := rfl
def Sd13_4_htAt (s i : Nat) : Nat := hk 0 (Sd13_4_SS s i)
def Sd13_4_BM : Nat → Nat
  | 3 => 8
  | 4 => 14
  | 5 => 2
  | _ => 1
def Sd13_4_btT_L3 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 2, 3, 4]
  | _ => []
def Sd13_4_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 3, 4, 4, 4, 6, 7, 8, 8, 8, 9]
  | _ => []
def Sd13_4_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd13_4_btT : Nat → Nat → List Nat
  | 3 => Sd13_4_btT_L3
  | 4 => Sd13_4_btT_L4
  | 5 => Sd13_4_btT_L5
  | _ => fun _ => []
def Sd13_4_btAt (s b : Nat) : Nat := (Sd13_4_btT s (b / 64)).getD (b % 64) 0
def Sd13_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd13_4_htAt s) (Sd13_4_NN s) h1 4 (Sd13_4_btAt s (h1 % Sd13_4_BM s))
def Sd13_4_idx (s : Nat) (zs : List Nat) : Nat := Sd13_4_idxH s (hk 0 zs)
def Sd13_4_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd13_4_CM : Nat → Nat
  | _ => 1
def Sd13_4_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd13_4_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd13_4_cbAt (s b : Nat) : Nat := (Sd13_4_cbT s (b / 64)).getD (b % 64) 0
def Sd13_4_cpAt (s i : Nat) : Nat := (Sd13_4_cpT s (i / 64)).getD (i % 64) 0
def Sd13_4_cvAt (k : Nat) : Nat :=
  let e := (Sd13_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd13_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd13_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd13_4_cpAt s) (fun k => Sd13_4_checkCutByIdx s ws (Sd13_4_cvAt k)) (h1 / Sd13_4_CM s) 12
    (Sd13_4_cbAt s (h1 % Sd13_4_CM s)) (Sd13_4_cbAt s (h1 % Sd13_4_CM s + 1))
def Sd13_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd13_4_cutHitH s (hk 0 ws) ws
theorem Sd13_4_cutHitH_sound {u ys} (h : Sd13_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d13_4 Sd13_4_goalM u ys := by
  unfold Sd13_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd13_4_checkCutByIdx u ys (Sd13_4_cvAt k) = true := hk1
  unfold Sd13_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd13_4_cutHit_sound {u ys} (h : Sd13_4_cutHit u ys = true) : ¬ RunD dom_d13_4 Sd13_4_goalM u ys := Sd13_4_cutHitH_sound h
def Sd13_4_symsG : List (List (Nat × Nat)) := []
theorem Sd13_4_symsG_ok : Sd13_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d13_4 == dom_d13_4) && (applyMoves ms Sd13_4_goalM == Sd13_4_goalM)) = true := by decide +kernel
def Sd13_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14), (1, 2, 18446462603027742720, 48), (0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14)]
set_option maxRecDepth 100000 in
def Sd13_4_xsG : List Nat := [(18014673391583296 * 18446744073709551616 + 18014673391583296), (22517998142095360 * 18446744073709551616 + 22517998142095360), (22518341739479120 * 18446744073709551616 + 0)]
def Sd13_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd13_4_symsG cz (hk 0 cz)
def Sd13_4_oriC (zs : List Nat) : List Nat := capply dom_d13_4 Sd13_4_goalM (csel (ckeys Sd13_4_xsG Sd13_4_goalM zs) Sd13_4_netG) zs
def Sd13_4_ori (zs : List Nat) : List Nat := Sd13_4_oriP (Sd13_4_oriC zs)
theorem Sd13_4_ori_ok {u ys} (h : RunD dom_d13_4 Sd13_4_goalM u ys) : RunD dom_d13_4 Sd13_4_goalM u (Sd13_4_ori ys) :=
  pickMin_runD 0 (Sd13_4_oriC ys) (capply_runD (csel (ckeys Sd13_4_xsG Sd13_4_goalM ys) Sd13_4_netG) ys h) Sd13_4_symsG (Sd13_4_oriC ys) (hk 0 (Sd13_4_oriC ys)) Sd13_4_symsG_ok (capply_runD (csel (ckeys Sd13_4_xsG Sd13_4_goalM ys) Sd13_4_netG) ys h)
def Sd13_4_Z (s : Nat) := bar dom_d13_4 Sd13_4_goalM Sd13_4_pairsG Sd13_4_r1sG Sd13_4_r2sG Sd13_4_mpG Sd13_4_SD Sd13_4_SS Sd13_4_NN Sd13_4_htAt Sd13_4_idxH Sd13_4_ori 0 Sd13_4_pool6G Sd13_4_cutHitH s
theorem Sd13_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd13_4_Z 0 i = true := by omega
theorem Sd13_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd13_4_Z 1 i = true := by omega
theorem Sd13_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd13_4_Z 2 i = true := by omega
theorem Sd13_4_z3_0 : span (Sd13_4_Z 3) 4 0 = true := by decide +kernel
theorem Sd13_4_z3_1 : span (Sd13_4_Z 3) 1 4 = true := by decide +kernel
theorem Sd13_4_z3 : ∀ i, 0 ≤ i → i < 5 → Sd13_4_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd13_4_z3_0 i (by omega) (by omega) else span_ok Sd13_4_z3_1 i (by omega) (by omega))
theorem Sd13_4_z4_0 : span (Sd13_4_Z 4) 4 0 = true := by decide +kernel
theorem Sd13_4_z4_1 : span (Sd13_4_Z 4) 4 4 = true := by decide +kernel
theorem Sd13_4_z4_2 : span (Sd13_4_Z 4) 1 8 = true := by decide +kernel
theorem Sd13_4_z4 : ∀ i, 0 ≤ i → i < 9 → Sd13_4_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd13_4_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd13_4_z4_1 i (by omega) (by omega) else span_ok Sd13_4_z4_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd13_4_z5 : ∀ i, 0 ≤ i → i < 1 → Sd13_4_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd13_4_Z 5) 1 0 = true)
theorem Sd13_4_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd13_4_NN s, Sd13_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd13_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd13_4_z5 i (Nat.zero_le i) hi
def Sd13_4_RootG (s : Nat) : Bool :=
  scr dom_d13_4 Sd13_4_goalM s Sd13_4_pool6G Sd13_4_xsM || Sd13_4_cutHit s (Sd13_4_ori Sd13_4_xsM) || found Sd13_4_SS Sd13_4_NN Sd13_4_idx s (Sd13_4_ori Sd13_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd13_4_rootChecked : span Sd13_4_RootG 3 3 = true := by decide +kernel
theorem Sd13_4_proper_failG : ∀ zs ∈ Sd13_4_xsM.sublists, zs ≠ Sd13_4_xsM → unorientedCov Sd13_4_pairsG zs = false := by decide +kernel
theorem Sd13_4_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d13_4 Sd13_4_goalM s Sd13_4_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd13_4_rootChecked s hmin (by omega)
  unfold Sd13_4_RootG at hr
  rw [scr_no Sd13_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd13_4_cutHit_sound hcut (Sd13_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd13_4_SD_eq (by decide +kernel) Sd13_4_ori_ok Sd13_4_cutHitH_sound Sd13_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd13_4_ori_ok h))
theorem Sd13_4_noCircuit : Lower dom_d13_4 roots_d13_4 goalT 6 :=
  noCircuit_gen (cap := 5) (pairs := Sd13_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd13_4_proper_failG Sd13_4_noRunFull
theorem low_d13_4 : Lower dom_d13_4 roots_d13_4 goalT 6 := Sd13_4_noCircuit

def dom_d23_4 : Nat := (17660905525264 * 18446744073709551616 + 17660905525264)
set_option maxRecDepth 100000 in
def roots_d23_4 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd23_4_pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (36, 44), (36, 100), (68, 76), (68, 100)]
set_option maxRecDepth 100000 in
def Sd23_4_r1sG : List Nat := [12, 12, 36, 36, 68, 68]
set_option maxRecDepth 100000 in
def Sd23_4_r2sG : List Nat := [44, 76, 44, 100, 76, 100]
def Sd23_4_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd23_4_pool6G : List Nat := []
def Sd23_4_xsM : List Nat := roots_d23_4.map (· &&& dom_d23_4)
def Sd23_4_goalM : Nat := goalT &&& dom_d23_4
def Sd23_4_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd23_4_dictT : Nat → List Nat
  | 0 => [(17592186048512 * 18446744073709551616 + 17592186048512), (17660905521152 * 18446744073709551616 + 17660905521152), (17660905525264 * 18446744073709551616 + 0)]
  | _ => []
def Sd23_4_wireAt (i : Nat) : Nat := (Sd23_4_dictT (i / 64)).getD (i % 64) 0
def Sd23_4_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_4_stT : Nat → Nat → List (List Nat)
  | 2 => Sd23_4_stT_L2
  | 3 => Sd23_4_stT_L3
  | _ => fun _ => []
def Sd23_4_SS (s j : Nat) : List Nat := ((Sd23_4_stT s (j / 64)).getD (j % 64) []).map Sd23_4_wireAt
def Sd23_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd23_4_SS s j).map (fun w => (w, projBit Sd23_4_r1sG w, projBit Sd23_4_r2sG w))
theorem Sd23_4_SD_eq (s j : Nat) :
    Sd23_4_SD s j = (Sd23_4_SS s j).map (fun w => (w, projBit Sd23_4_r1sG w, projBit Sd23_4_r2sG w)) := rfl
def Sd23_4_htAt (s i : Nat) : Nat := hk 0 (Sd23_4_SS s i)
def Sd23_4_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd23_4_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_4_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_4_btT : Nat → Nat → List Nat
  | 2 => Sd23_4_btT_L2
  | 3 => Sd23_4_btT_L3
  | _ => fun _ => []
def Sd23_4_btAt (s b : Nat) : Nat := (Sd23_4_btT s (b / 64)).getD (b % 64) 0
def Sd23_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd23_4_htAt s) (Sd23_4_NN s) h1 4 (Sd23_4_btAt s (h1 % Sd23_4_BM s))
def Sd23_4_idx (s : Nat) (zs : List Nat) : Nat := Sd23_4_idxH s (hk 0 zs)
def Sd23_4_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd23_4_CM : Nat → Nat
  | _ => 1
def Sd23_4_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_4_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_4_cbAt (s b : Nat) : Nat := (Sd23_4_cbT s (b / 64)).getD (b % 64) 0
def Sd23_4_cpAt (s i : Nat) : Nat := (Sd23_4_cpT s (i / 64)).getD (i % 64) 0
def Sd23_4_cvAt (k : Nat) : Nat :=
  let e := (Sd23_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd23_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd23_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd23_4_cpAt s) (fun k => Sd23_4_checkCutByIdx s ws (Sd23_4_cvAt k)) (h1 / Sd23_4_CM s) 12
    (Sd23_4_cbAt s (h1 % Sd23_4_CM s)) (Sd23_4_cbAt s (h1 % Sd23_4_CM s + 1))
def Sd23_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd23_4_cutHitH s (hk 0 ws) ws
theorem Sd23_4_cutHitH_sound {u ys} (h : Sd23_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d23_4 Sd23_4_goalM u ys := by
  unfold Sd23_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd23_4_checkCutByIdx u ys (Sd23_4_cvAt k) = true := hk1
  unfold Sd23_4_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd23_4_cutHit_sound {u ys} (h : Sd23_4_cutHit u ys = true) : ¬ RunD dom_d23_4 Sd23_4_goalM u ys := Sd23_4_cutHitH_sound h
def Sd23_4_symsG : List (List (Nat × Nat)) := []
theorem Sd23_4_symsG_ok : Sd23_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d23_4 == dom_d23_4) && (applyMoves ms Sd23_4_goalM == Sd23_4_goalM)) = true := by decide +kernel
def Sd23_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24), (1, 2, 18446744069414584320, 32), (0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd23_4_xsG : List Nat := [(17592186048512 * 18446744073709551616 + 17592186048512), (17660905521152 * 18446744073709551616 + 17660905521152), (17660905525264 * 18446744073709551616 + 0)]
def Sd23_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd23_4_symsG cz (hk 0 cz)
def Sd23_4_oriC (zs : List Nat) : List Nat := capply dom_d23_4 Sd23_4_goalM (csel (ckeys Sd23_4_xsG Sd23_4_goalM zs) Sd23_4_netG) zs
def Sd23_4_ori (zs : List Nat) : List Nat := Sd23_4_oriP (Sd23_4_oriC zs)
theorem Sd23_4_ori_ok {u ys} (h : RunD dom_d23_4 Sd23_4_goalM u ys) : RunD dom_d23_4 Sd23_4_goalM u (Sd23_4_ori ys) :=
  pickMin_runD 0 (Sd23_4_oriC ys) (capply_runD (csel (ckeys Sd23_4_xsG Sd23_4_goalM ys) Sd23_4_netG) ys h) Sd23_4_symsG (Sd23_4_oriC ys) (hk 0 (Sd23_4_oriC ys)) Sd23_4_symsG_ok (capply_runD (csel (ckeys Sd23_4_xsG Sd23_4_goalM ys) Sd23_4_netG) ys h)
def Sd23_4_Z (s : Nat) := bar dom_d23_4 Sd23_4_goalM Sd23_4_pairsG Sd23_4_r1sG Sd23_4_r2sG Sd23_4_mpG Sd23_4_SD Sd23_4_SS Sd23_4_NN Sd23_4_htAt Sd23_4_idxH Sd23_4_ori 0 Sd23_4_pool6G Sd23_4_cutHitH s
theorem Sd23_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd23_4_Z 0 i = true := by omega
theorem Sd23_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd23_4_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_4_z2 : ∀ i, 0 ≤ i → i < 1 → Sd23_4_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd23_4_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_4_z3 : ∀ i, 0 ≤ i → i < 1 → Sd23_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd23_4_Z 3) 1 0 = true)
theorem Sd23_4_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd23_4_NN s, Sd23_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd23_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_4_z3 i (Nat.zero_le i) hi
def Sd23_4_RootG (s : Nat) : Bool :=
  scr dom_d23_4 Sd23_4_goalM s Sd23_4_pool6G Sd23_4_xsM || Sd23_4_cutHit s (Sd23_4_ori Sd23_4_xsM) || found Sd23_4_SS Sd23_4_NN Sd23_4_idx s (Sd23_4_ori Sd23_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_4_rootChecked : span Sd23_4_RootG 2 2 = true := by decide +kernel
theorem Sd23_4_proper_failG : ∀ zs ∈ Sd23_4_xsM.sublists, zs ≠ Sd23_4_xsM → unorientedCov Sd23_4_pairsG zs = false := by decide +kernel
theorem Sd23_4_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d23_4 Sd23_4_goalM s Sd23_4_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd23_4_rootChecked s hmin (by omega)
  unfold Sd23_4_RootG at hr
  rw [scr_no Sd23_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd23_4_cutHit_sound hcut (Sd23_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd23_4_SD_eq (by decide +kernel) Sd23_4_ori_ok Sd23_4_cutHitH_sound Sd23_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd23_4_ori_ok h))
theorem Sd23_4_noCircuit : Lower dom_d23_4 roots_d23_4 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd23_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd23_4_proper_failG Sd23_4_noRunFull
theorem low_d23_4 : Lower dom_d23_4 roots_d23_4 goalT 4 := Sd23_4_noCircuit

def dom_d21_4 : Nat := (88304527626320 * 18446744073709551616 + 88304527626320)
set_option maxRecDepth 100000 in
def roots_d21_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_4 : Lower dom_d21_4 roots_d21_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((70643622101056 * 18446744073709551616 + 70643622101056), 36, 38)] (by decide +kernel) (by decide +kernel) low_d23_4

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_4_pairsG : List (Nat × Nat) := [(6, 38), (12, 44), (12, 76), (14, 46), (14, 78), (20, 52), (22, 54), (22, 86), (28, 60), (28, 92), (30, 62), (30, 94), (36, 38), (36, 44), (36, 52), (36, 100), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (84, 86), (84, 92), (84, 116)]
set_option maxRecDepth 100000 in
def Sd5_4_r1sG : List Nat := [6, 12, 12, 14, 14, 20, 22, 22, 28, 28, 30, 30, 36, 36, 36, 36, 68, 68, 70, 70, 70, 84, 84, 84]
set_option maxRecDepth 100000 in
def Sd5_4_r2sG : List Nat := [38, 44, 76, 46, 78, 52, 54, 86, 60, 92, 62, 94, 38, 44, 52, 100, 76, 100, 78, 86, 102, 86, 92, 116]
def Sd5_4_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd5_4_pool6G : List Nat := []
def Sd5_4_xsM : List Nat := roots_d5_4.map (· &&& dom_d5_4)
def Sd5_4_goalM : Nat := goalT &&& dom_d5_4
def Sd5_4_NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 19
  | 5 => 27
  | 6 => 9
  | 7 => 1
  | _ => 0
def Sd5_4_dictT : Nat → List Nat
  | 0 => [(5787213827045085248 * 18446744073709551616 + 5782710158698238016), (5787213827046133760 * 18446744073709551616 + 5787213483448750080), (5787213827046133840 * 18446744073709551616 + 5787213825698693120), (5764695485306654720 * 18446744073709551616 + 5764695485306654720), (5787213826776645696 * 18446744073709551616 + 4629771061636907072), (5787213827046113280 * 18446744073709551616 + 5787125522518507520), (4629771061636907072 * 18446744073709551616 + 4629771061636907072), (5787125522518507520 * 18446744073709551616 + 5787125522518507520), (5787213827040890880 * 18446744073709551616 + 5782710158694043648), (5787213827040890880 * 18446744073709551616 + 5764695485306654720), (4629771061636907072 * 18446744073709551616 + 4629771060558954496), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (5787213827046133840 * 18446744073709551616 + 0), (5787213825698693120 * 18446744073709551616 + 4629771060558954496), (5787125522518511632 * 18446744073709551616 + 5787125522518511632), (5787213827046113280 * 18446744073709551616 + 5787196166140592128), (5787213825698693120 * 18446744073709551616 + 0), (5764695485306654720 * 18446744073709551616 + 5764695485311897680), (5787125522518507520 * 18446744073709551616 + 5787125522518528080), (5787213826776645696 * 18446744073709551616 + 5787213826776645696), (5787213826776645696 * 18446744073709551616 + 0), (5787213827046133840 * 18446744073709551616 + 4629771061636907072), (5787213825698693120 * 18446744073709551616 + 5787213827046133840), (1347440720 * 18446744073709551616 + 1347440720), (88304527626320 * 18446744073709551616 + 88304527626320), (5787125522518507520 * 18446744073709551616 + 5787213827046133840), (5787213827046133840 * 18446744073709551616 + 1347440720), 5787213827046133840, 88304527626320, (1347440720 * 18446744073709551616 + 0), 1347440720, (269488144 * 18446744073709551616 + 269488144), (5787213827046133840 * 18446744073709551616 + 5787213826776645696), (4629771061906395216 * 18446744073709551616 + 4629771061906395216), (5787213827046113280 * 18446744073709551616 + 0), 5787213825698693120, (1347440720 * 18446744073709551616 + 5787213827046133840)]
  | _ => []
def Sd5_4_wireAt (i : Nat) : Nat := (Sd5_4_dictT (i / 64)).getD (i % 64) 0
def Sd5_4_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd5_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[3, 4, 5, 2], [6, 7, 8, 2], [6, 9, 5, 2], [10, 7, 9, 2], [7, 9, 0, 2], [11, 0, 1, 12]]
  | _ => []
def Sd5_4_stT_L4 : Nat → List (List Nat)
  | 0 => [[6, 3, 7, 13, 2], [6, 7, 11, 9, 2], [6, 3, 14, 11, 12], [6, 3, 11, 15, 12], [6, 7, 9, 12, 2], [6, 11, 9, 5, 12], [6, 3, 16, 5, 2], [10, 3, 7, 16, 2], [6, 17, 7, 11, 12], [6, 3, 18, 11, 12], [3, 11, 4, 5, 12], [6, 3, 11, 5, 2], [6, 3, 11, 5, 12], [3, 7, 13, 19, 12], [7, 11, 9, 0, 12], [6, 7, 11, 8, 12], [6, 7, 16, 9, 2], [3, 7, 11, 20, 21], [6, 7, 9, 2]]
  | _ => []
def Sd5_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[6, 3, 7, 13, 11, 12], [6, 3, 7, 16, 2], [6, 3, 7, 16, 12, 2], [6, 3, 11, 5, 12], [6, 3, 7, 11, 22, 12], [23, 24, 6, 3, 12], [6, 3, 7, 25, 11, 12], [6, 3, 7, 11, 12, 26], [27, 23, 6, 3, 7], [28, 6, 3, 7, 11, 12], [6, 7, 11, 9, 12], [29, 6, 3, 7, 11, 12], [6, 3, 7, 16, 11, 2], [3, 7, 11, 19, 12, 21], [30, 6, 3, 7, 11, 12], [6, 3, 16, 11, 5, 12], [31, 6, 3, 7, 11, 12], [6, 7, 16, 11, 9, 12], [6, 3, 7, 11, 21, 2], [6, 3, 7, 11, 12, 32], [6, 33, 3, 7, 11, 12], [6, 3, 7, 11, 5, 12], [6, 3, 7, 11, 34, 12], [35, 6, 3, 7, 11, 12], [27, 24, 6, 3, 11], [10, 3, 7, 11, 12, 2], [36, 6, 3, 7, 11, 12]]
  | _ => []
def Sd5_4_stT_L6 : Nat → List (List Nat)
  | 0 => [[6, 3, 7, 16, 11, 12], [6, 3, 7, 11, 12, 2], [6, 3, 7, 11, 12, 21], [6, 3, 7, 11, 19, 12], [27, 6, 3, 7, 11, 12], [23, 6, 3, 7, 12], [27, 6, 3, 7, 11], [23, 6, 3, 7, 11, 12], [24, 6, 3, 11, 12]]
  | _ => []
def Sd5_4_stT_L7 : Nat → List (List Nat)
  | 0 => [[6, 3, 7, 11, 12]]
  | _ => []
def Sd5_4_stT : Nat → Nat → List (List Nat)
  | 2 => Sd5_4_stT_L2
  | 3 => Sd5_4_stT_L3
  | 4 => Sd5_4_stT_L4
  | 5 => Sd5_4_stT_L5
  | 6 => Sd5_4_stT_L6
  | 7 => Sd5_4_stT_L7
  | _ => fun _ => []
def Sd5_4_SS (s j : Nat) : List Nat := ((Sd5_4_stT s (j / 64)).getD (j % 64) []).map Sd5_4_wireAt
def Sd5_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd5_4_SS s j).map (fun w => (w, projBit Sd5_4_r1sG w, projBit Sd5_4_r2sG w))
theorem Sd5_4_SD_eq (s j : Nat) :
    Sd5_4_SD s j = (Sd5_4_SS s j).map (fun w => (w, projBit Sd5_4_r1sG w, projBit Sd5_4_r2sG w)) := rfl
def Sd5_4_htAt (s i : Nat) : Nat := hk 0 (Sd5_4_SS s i)
def Sd5_4_BM : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 29
  | 5 => 41
  | 6 => 14
  | 7 => 2
  | _ => 1
def Sd5_4_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd5_4_btT_L3 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 2, 4, 5, 5, 5]
  | _ => []
def Sd5_4_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 4, 5, 5, 5, 5, 6, 7, 7, 7, 7, 9, 12, 12, 12, 13, 13, 13, 13, 15, 16, 16, 18, 18, 19]
  | _ => []
def Sd5_4_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 2, 2, 3, 4, 7, 7, 8, 10, 10, 11, 11, 11, 11, 11, 12, 13, 15, 15, 16, 16, 18, 18, 19, 20, 21, 21, 21, 22, 22, 24, 24, 25, 25, 26, 26, 26]
  | _ => []
def Sd5_4_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 2, 2, 3, 3, 4, 5, 5, 8, 9]
  | _ => []
def Sd5_4_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_4_btT : Nat → Nat → List Nat
  | 2 => Sd5_4_btT_L2
  | 3 => Sd5_4_btT_L3
  | 4 => Sd5_4_btT_L4
  | 5 => Sd5_4_btT_L5
  | 6 => Sd5_4_btT_L6
  | 7 => Sd5_4_btT_L7
  | _ => fun _ => []
def Sd5_4_btAt (s b : Nat) : Nat := (Sd5_4_btT s (b / 64)).getD (b % 64) 0
def Sd5_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_4_htAt s) (Sd5_4_NN s) h1 4 (Sd5_4_btAt s (h1 % Sd5_4_BM s))
def Sd5_4_idx (s : Nat) (zs : List Nat) : Nat := Sd5_4_idxH s (hk 0 zs)
def Sd5_4_hdT : Nat → List (Nat × Nat)
  | 0 => [(843874816, 0), (2, 0), (0, 0), (790785, 0), (1078755840, 0), (1095533056, 0), (1074565632, 0), (1, 0), (823552, 0), (57600, 0), (41216, 0), (545024, 0), (528640, 0), (807168, 0), (24832, 0), (819456, 0), (790784, 0)]
  | _ => []
def Sd5_4_CM : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 28
  | 6 => 8
  | _ => 1
def Sd5_4_cpT_L3 : Nat → List Nat
  | 0 => [194128877518848]
  | _ => []
def Sd5_4_cpT_L4 : Nat → List Nat
  | 0 => [20738967732225, 12442659651589, 16858255589376, 3935073665025, 27435686363142, 8986772504578, 9205721071619, 9663144787972, 12107675074561, 28172538609666, 29922864201730, 30911275466759, 8448230359040, 27905846411265, 16257047265281, 18321408065536]
  | _ => []
def Sd5_4_cpT_L5 : Nat → List Nat
  | 0 => [2445874495502, 9244328525839, 2871772708871, 3682221031425, 9088058589185, 446896996362, 2084886413319, 5067928895498, 5250464612354, 6643803815937, 9618063491074, 4041364275201, 5831426244617, 6070807101455, 8872935292942, 9856747831298, 7194963673102, 333030948872, 496429891592, 1120158285825, 5434315440130, 2996616888328, 6293350383626, 6690172043265, 1559353032711, 2988739330062, 1901221838860, 3512845991937, 8173211746306, 751822438407, 9492911882256, 1720123195401, 1962489872397, 2461052370957, 3931391918089, 591640002561, 5212671901697, 8341175402497, 26130841608, 6499310174209, 8573865164803, 224734740489, 1008002203656, 4701778149378, 8844016091143, 202879205378, 1768584773634, 8236584861703, 9513915121674, 451865673739, 2801945477132, 2856070873095, 5231461269505, 7566576582665, 8979851509770]
  | _ => []
def Sd5_4_cpT_L6 : Nat → List Nat
  | 0 => [18102270296066, 25109827747847, 34282334060546, 4732194390017, 6397209608194, 5944365547522, 32155003125762, 28326491193346, 33703985610754, 3380485095426, 9903444787201, 13411414114305, 33663222218754, 24083409600514, 31055273525255]
  | _ => []
def Sd5_4_cpT : Nat → Nat → List Nat
  | 3 => Sd5_4_cpT_L3
  | 4 => Sd5_4_cpT_L4
  | 5 => Sd5_4_cpT_L5
  | 6 => Sd5_4_cpT_L6
  | _ => fun _ => []
def Sd5_4_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd5_4_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 5, 6, 12, 14, 15, 16, 16]
  | _ => []
def Sd5_4_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 5, 8, 11, 13, 15, 16, 17, 17, 20, 21, 24, 26, 27, 29, 31, 33, 33, 35, 38, 41, 45, 46, 49, 50, 55]
  | _ => []
def Sd5_4_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 5, 7, 8, 9, 13, 14, 15]
  | _ => []
def Sd5_4_cbT : Nat → Nat → List Nat
  | 3 => Sd5_4_cbT_L3
  | 4 => Sd5_4_cbT_L4
  | 5 => Sd5_4_cbT_L5
  | 6 => Sd5_4_cbT_L6
  | _ => fun _ => []
def Sd5_4_cbAt (s b : Nat) : Nat := (Sd5_4_cbT s (b / 64)).getD (b % 64) 0
def Sd5_4_cpAt (s i : Nat) : Nat := (Sd5_4_cpT s (i / 64)).getD (i % 64) 0
def Sd5_4_cvAt (k : Nat) : Nat :=
  let e := (Sd5_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd5_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d13_4 roots_d13_4 6 s ws hint
  | 1 => checkCutEntry dom_d21_4 roots_d21_4 5 s ws hint
  | 2 => checkCutEntry dom_d23_4 roots_d23_4 4 s ws hint
  | _ => false
def Sd5_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd5_4_cpAt s) (fun k => Sd5_4_checkCutByIdx s ws (Sd5_4_cvAt k)) (h1 / Sd5_4_CM s) 12
    (Sd5_4_cbAt s (h1 % Sd5_4_CM s)) (Sd5_4_cbAt s (h1 % Sd5_4_CM s + 1))
def Sd5_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd5_4_cutHitH s (hk 0 ws) ws
theorem Sd5_4_cutHitH_sound {u ys} (h : Sd5_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d5_4 Sd5_4_goalM u ys := by
  unfold Sd5_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd5_4_checkCutByIdx u ys (Sd5_4_cvAt k) = true := hk1
  unfold Sd5_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_4 _ hc
  · contradiction
theorem Sd5_4_cutHit_sound {u ys} (h : Sd5_4_cutHit u ys = true) : ¬ RunD dom_d5_4 Sd5_4_goalM u ys := Sd5_4_cutHitH_sound h
def Sd5_4_symsG : List (List (Nat × Nat)) := []
theorem Sd5_4_symsG_ok : Sd5_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_4 == dom_d5_4) && (applyMoves ms Sd5_4_goalM == Sd5_4_goalM)) = true := by decide +kernel
def Sd5_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14)]
set_option maxRecDepth 100000 in
def Sd5_4_xsG : List Nat := [(4629771061636907072 * 18446744073709551616 + 4629771061636907072), (5787125522518507520 * 18446744073709551616 + 5787125522518507520)]
def Sd5_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_4_symsG cz (hk 0 cz)
def Sd5_4_oriC (zs : List Nat) : List Nat := capply dom_d5_4 Sd5_4_goalM (csel (ckeys Sd5_4_xsG Sd5_4_goalM zs) Sd5_4_netG) zs
def Sd5_4_ori (zs : List Nat) : List Nat := Sd5_4_oriP (Sd5_4_oriC zs)
theorem Sd5_4_ori_ok {u ys} (h : RunD dom_d5_4 Sd5_4_goalM u ys) : RunD dom_d5_4 Sd5_4_goalM u (Sd5_4_ori ys) :=
  pickMin_runD 0 (Sd5_4_oriC ys) (capply_runD (csel (ckeys Sd5_4_xsG Sd5_4_goalM ys) Sd5_4_netG) ys h) Sd5_4_symsG (Sd5_4_oriC ys) (hk 0 (Sd5_4_oriC ys)) Sd5_4_symsG_ok (capply_runD (csel (ckeys Sd5_4_xsG Sd5_4_goalM ys) Sd5_4_netG) ys h)
def Sd5_4_Z (s : Nat) := bar dom_d5_4 Sd5_4_goalM Sd5_4_pairsG Sd5_4_r1sG Sd5_4_r2sG Sd5_4_mpG Sd5_4_SD Sd5_4_SS Sd5_4_NN Sd5_4_htAt Sd5_4_idxH Sd5_4_ori 0 Sd5_4_pool6G Sd5_4_cutHitH s
theorem Sd5_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 0 i = true := by omega
theorem Sd5_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_z2 : ∀ i, 0 ≤ i → i < 1 → Sd5_4_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd5_4_Z 2) 1 0 = true)
theorem Sd5_4_z3_0 : span (Sd5_4_Z 3) 4 0 = true := by decide +kernel
theorem Sd5_4_z3_1 : span (Sd5_4_Z 3) 2 4 = true := by decide +kernel
theorem Sd5_4_z3 : ∀ i, 0 ≤ i → i < 6 → Sd5_4_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_4_z3_0 i (by omega) (by omega) else span_ok Sd5_4_z3_1 i (by omega) (by omega))
theorem Sd5_4_z4_0 : span (Sd5_4_Z 4) 4 0 = true := by decide +kernel
theorem Sd5_4_z4_1 : span (Sd5_4_Z 4) 4 4 = true := by decide +kernel
theorem Sd5_4_z4_2 : span (Sd5_4_Z 4) 4 8 = true := by decide +kernel
theorem Sd5_4_z4_3 : span (Sd5_4_Z 4) 4 12 = true := by decide +kernel
theorem Sd5_4_z4_4 : span (Sd5_4_Z 4) 3 16 = true := by decide +kernel
theorem Sd5_4_z4 : ∀ i, 0 ≤ i → i < 19 → Sd5_4_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd5_4_z4_0 i (by omega) (by omega) else span_ok Sd5_4_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd5_4_z4_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd5_4_z4_3 i (by omega) (by omega) else span_ok Sd5_4_z4_4 i (by omega) (by omega))))
theorem Sd5_4_z5_0 : span (Sd5_4_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_4_z5_1 : span (Sd5_4_Z 5) 4 4 = true := by decide +kernel
theorem Sd5_4_z5_2 : span (Sd5_4_Z 5) 4 8 = true := by decide +kernel
theorem Sd5_4_z5_3 : span (Sd5_4_Z 5) 4 12 = true := by decide +kernel
theorem Sd5_4_z5_4 : span (Sd5_4_Z 5) 4 16 = true := by decide +kernel
theorem Sd5_4_z5_5 : span (Sd5_4_Z 5) 4 20 = true := by decide +kernel
theorem Sd5_4_z5_6 : span (Sd5_4_Z 5) 3 24 = true := by decide +kernel
theorem Sd5_4_z5 : ∀ i, 0 ≤ i → i < 27 → Sd5_4_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd5_4_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd5_4_z5_1 i (by omega) (by omega) else span_ok Sd5_4_z5_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd5_4_z5_3 i (by omega) (by omega) else span_ok Sd5_4_z5_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd5_4_z5_5 i (by omega) (by omega) else span_ok Sd5_4_z5_6 i (by omega) (by omega))))
theorem Sd5_4_z6_0 : span (Sd5_4_Z 6) 4 0 = true := by decide +kernel
theorem Sd5_4_z6_1 : span (Sd5_4_Z 6) 4 4 = true := by decide +kernel
theorem Sd5_4_z6_2 : span (Sd5_4_Z 6) 1 8 = true := by decide +kernel
theorem Sd5_4_z6 : ∀ i, 0 ≤ i → i < 9 → Sd5_4_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_4_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd5_4_z6_1 i (by omega) (by omega) else span_ok Sd5_4_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_z7 : ∀ i, 0 ≤ i → i < 1 → Sd5_4_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd5_4_Z 7) 1 0 = true)
theorem Sd5_4_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd5_4_NN s, Sd5_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd5_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_4_z7 i (Nat.zero_le i) hi
def Sd5_4_RootG (s : Nat) : Bool :=
  scr dom_d5_4 Sd5_4_goalM s Sd5_4_pool6G Sd5_4_xsM || Sd5_4_cutHit s (Sd5_4_ori Sd5_4_xsM) || found Sd5_4_SS Sd5_4_NN Sd5_4_idx s (Sd5_4_ori Sd5_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_rootChecked : span Sd5_4_RootG 4 4 = true := by decide +kernel
theorem Sd5_4_proper_failG : ∀ zs ∈ Sd5_4_xsM.sublists, zs ≠ Sd5_4_xsM → unorientedCov Sd5_4_pairsG zs = false := by decide +kernel
theorem Sd5_4_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d5_4 Sd5_4_goalM s Sd5_4_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd5_4_rootChecked s hmin (by omega)
  unfold Sd5_4_RootG at hr
  rw [scr_no Sd5_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd5_4_cutHit_sound hcut (Sd5_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd5_4_SD_eq (by decide +kernel) Sd5_4_ori_ok Sd5_4_cutHitH_sound Sd5_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd5_4_ori_ok h))
theorem Sd5_4_noCircuit : Lower dom_d5_4 roots_d5_4 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd5_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd5_4_proper_failG Sd5_4_noRunFull
theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 8 := Sd5_4_noCircuit

def dom_d29_5 : Nat := (687194767520 * 18446744073709551616 + 687194767520)
set_option maxRecDepth 100000 in
def roots_d29_5 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd29_5_pairsG : List (Nat × Nat) := [(7, 39), (7, 71), (37, 39), (37, 101), (69, 71), (69, 101)]
set_option maxRecDepth 100000 in
def Sd29_5_r1sG : List Nat := [7, 7, 37, 37, 69, 69]
set_option maxRecDepth 100000 in
def Sd29_5_r2sG : List Nat := [39, 71, 39, 101, 71, 101]
def Sd29_5_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd29_5_pool6G : List Nat := []
def Sd29_5_xsM : List Nat := roots_d29_5.map (· &&& dom_d29_5)
def Sd29_5_goalM : Nat := goalT &&& dom_d29_5
def Sd29_5_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd29_5_dictT : Nat → List Nat
  | 0 => [(549755814016 * 18446744073709551616 + 549755814016), (687194767360 * 18446744073709551616 + 687194767360), (687194767520 * 18446744073709551616 + 0)]
  | _ => []
def Sd29_5_wireAt (i : Nat) : Nat := (Sd29_5_dictT (i / 64)).getD (i % 64) 0
def Sd29_5_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd29_5_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd29_5_stT : Nat → Nat → List (List Nat)
  | 2 => Sd29_5_stT_L2
  | 3 => Sd29_5_stT_L3
  | _ => fun _ => []
def Sd29_5_SS (s j : Nat) : List Nat := ((Sd29_5_stT s (j / 64)).getD (j % 64) []).map Sd29_5_wireAt
def Sd29_5_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd29_5_SS s j).map (fun w => (w, projBit Sd29_5_r1sG w, projBit Sd29_5_r2sG w))
theorem Sd29_5_SD_eq (s j : Nat) :
    Sd29_5_SD s j = (Sd29_5_SS s j).map (fun w => (w, projBit Sd29_5_r1sG w, projBit Sd29_5_r2sG w)) := rfl
def Sd29_5_htAt (s i : Nat) : Nat := hk 0 (Sd29_5_SS s i)
def Sd29_5_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd29_5_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd29_5_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd29_5_btT : Nat → Nat → List Nat
  | 2 => Sd29_5_btT_L2
  | 3 => Sd29_5_btT_L3
  | _ => fun _ => []
def Sd29_5_btAt (s b : Nat) : Nat := (Sd29_5_btT s (b / 64)).getD (b % 64) 0
def Sd29_5_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd29_5_htAt s) (Sd29_5_NN s) h1 4 (Sd29_5_btAt s (h1 % Sd29_5_BM s))
def Sd29_5_idx (s : Nat) (zs : List Nat) : Nat := Sd29_5_idxH s (hk 0 zs)
def Sd29_5_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd29_5_CM : Nat → Nat
  | _ => 1
def Sd29_5_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd29_5_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd29_5_cbAt (s b : Nat) : Nat := (Sd29_5_cbT s (b / 64)).getD (b % 64) 0
def Sd29_5_cpAt (s i : Nat) : Nat := (Sd29_5_cpT s (i / 64)).getD (i % 64) 0
def Sd29_5_cvAt (k : Nat) : Nat :=
  let e := (Sd29_5_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd29_5_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd29_5_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd29_5_cpAt s) (fun k => Sd29_5_checkCutByIdx s ws (Sd29_5_cvAt k)) (h1 / Sd29_5_CM s) 12
    (Sd29_5_cbAt s (h1 % Sd29_5_CM s)) (Sd29_5_cbAt s (h1 % Sd29_5_CM s + 1))
def Sd29_5_cutHit (s : Nat) (ws : List Nat) : Bool := Sd29_5_cutHitH s (hk 0 ws) ws
theorem Sd29_5_cutHitH_sound {u ys} (h : Sd29_5_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d29_5 Sd29_5_goalM u ys := by
  unfold Sd29_5_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd29_5_checkCutByIdx u ys (Sd29_5_cvAt k) = true := hk1
  unfold Sd29_5_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd29_5_cutHit_sound {u ys} (h : Sd29_5_cutHit u ys = true) : ¬ RunD dom_d29_5 Sd29_5_goalM u ys := Sd29_5_cutHitH_sound h
def Sd29_5_symsG : List (List (Nat × Nat)) := []
theorem Sd29_5_symsG_ok : Sd29_5_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d29_5 == dom_d29_5) && (applyMoves ms Sd29_5_goalM == Sd29_5_goalM)) = true := by decide +kernel
def Sd29_5_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30), (1, 2, 18446744069414584320, 32), (0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30)]
set_option maxRecDepth 100000 in
def Sd29_5_xsG : List Nat := [(549755814016 * 18446744073709551616 + 549755814016), (687194767360 * 18446744073709551616 + 687194767360), (687194767520 * 18446744073709551616 + 0)]
def Sd29_5_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd29_5_symsG cz (hk 0 cz)
def Sd29_5_oriC (zs : List Nat) : List Nat := capply dom_d29_5 Sd29_5_goalM (csel (ckeys Sd29_5_xsG Sd29_5_goalM zs) Sd29_5_netG) zs
def Sd29_5_ori (zs : List Nat) : List Nat := Sd29_5_oriP (Sd29_5_oriC zs)
theorem Sd29_5_ori_ok {u ys} (h : RunD dom_d29_5 Sd29_5_goalM u ys) : RunD dom_d29_5 Sd29_5_goalM u (Sd29_5_ori ys) :=
  pickMin_runD 0 (Sd29_5_oriC ys) (capply_runD (csel (ckeys Sd29_5_xsG Sd29_5_goalM ys) Sd29_5_netG) ys h) Sd29_5_symsG (Sd29_5_oriC ys) (hk 0 (Sd29_5_oriC ys)) Sd29_5_symsG_ok (capply_runD (csel (ckeys Sd29_5_xsG Sd29_5_goalM ys) Sd29_5_netG) ys h)
def Sd29_5_Z (s : Nat) := bar dom_d29_5 Sd29_5_goalM Sd29_5_pairsG Sd29_5_r1sG Sd29_5_r2sG Sd29_5_mpG Sd29_5_SD Sd29_5_SS Sd29_5_NN Sd29_5_htAt Sd29_5_idxH Sd29_5_ori 0 Sd29_5_pool6G Sd29_5_cutHitH s
theorem Sd29_5_z0 : ∀ i, 0 ≤ i → i < 0 → Sd29_5_Z 0 i = true := by omega
theorem Sd29_5_z1 : ∀ i, 0 ≤ i → i < 0 → Sd29_5_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_5_z2 : ∀ i, 0 ≤ i → i < 1 → Sd29_5_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd29_5_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_5_z3 : ∀ i, 0 ≤ i → i < 1 → Sd29_5_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd29_5_Z 3) 1 0 = true)
theorem Sd29_5_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd29_5_NN s, Sd29_5_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd29_5_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_5_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_5_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_5_z3 i (Nat.zero_le i) hi
def Sd29_5_RootG (s : Nat) : Bool :=
  scr dom_d29_5 Sd29_5_goalM s Sd29_5_pool6G Sd29_5_xsM || Sd29_5_cutHit s (Sd29_5_ori Sd29_5_xsM) || found Sd29_5_SS Sd29_5_NN Sd29_5_idx s (Sd29_5_ori Sd29_5_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_5_rootChecked : span Sd29_5_RootG 2 2 = true := by decide +kernel
theorem Sd29_5_proper_failG : ∀ zs ∈ Sd29_5_xsM.sublists, zs ≠ Sd29_5_xsM → unorientedCov Sd29_5_pairsG zs = false := by decide +kernel
theorem Sd29_5_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d29_5 Sd29_5_goalM s Sd29_5_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd29_5_rootChecked s hmin (by omega)
  unfold Sd29_5_RootG at hr
  rw [scr_no Sd29_5_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd29_5_cutHit_sound hcut (Sd29_5_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd29_5_SD_eq (by decide +kernel) Sd29_5_ori_ok Sd29_5_cutHitH_sound Sd29_5_checked s hs _ hf.1 (Run.perm hf.2 (Sd29_5_ori_ok h))
theorem Sd29_5_noCircuit : Lower dom_d29_5 roots_d29_5 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd29_5_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd29_5_proper_failG Sd29_5_noRunFull
theorem low_d29_5 : Lower dom_d29_5 roots_d29_5 goalT 4 := Sd29_5_noCircuit

def dom_d28_4 : Nat := (1030792151280 * 18446744073709551616 + 1030792151280)
set_option maxRecDepth 100000 in
def roots_d28_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d28_4 : Lower dom_d28_4 roots_d28_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((687194767520 * 18446744073709551616 + 687194767520), 70, 71)] (by decide +kernel) (by decide +kernel) low_d29_5

def dom_d15_5 : Nat := (9007336695791648 * 18446744073709551616 + 9007336695791648)
set_option maxRecDepth 100000 in
def roots_d15_5 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_5 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d15_5 : Lower dom_d29_5 roots_d29_5 (applyMoves isoMv_d15_5 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d29_5
theorem low_d15_5 : Lower dom_d15_5 roots_d15_5 goalT 4 :=
  lower_iso isoMv_d15_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_5

def dom_d14_4 : Nat := (13511005043687472 * 18446744073709551616 + 13511005043687472)
set_option maxRecDepth 100000 in
def roots_d14_4 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d14_4 : Lower dom_d14_4 roots_d14_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9007336695791648 * 18446744073709551616 + 9007336695791648), 84, 85)] (by decide +kernel) (by decide +kernel) low_d15_5

def dom_d108_68 : Nat := (15728880 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d108_68 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def isoMv_d108_68 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((2863311530 * 18446744073709551616 + 2863311530), 31), ((187647121205930 * 18446744073709551616 + 187647121205930), 15), (12297829382473034410, 63), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d108_68 : Lower dom_d29_5 roots_d29_5 (applyMoves isoMv_d108_68 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d29_5
theorem low_d108_68 : Lower dom_d108_68 roots_d108_68 goalT 4 :=
  lower_iso isoMv_d108_68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d108_68

def dom_d76_68 : Nat := (67555025218437360 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d76_68 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d76_68 : Lower dom_d76_68 roots_d76_68 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((67555025202708480 * 18446744073709551616 + 0), 68, 100)] (by decide +kernel) (by decide +kernel) low_d108_68

def dom_d44_4 : Nat := (15728880 * 18446744073709551616 + 15728880)
set_option maxRecDepth 100000 in
def roots_d44_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d44_4 : Lower dom_d44_4 roots_d44_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((15728880 * 18446744073709551616 + 0), 7, 71)] (by decide +kernel) (by decide +kernel) low_d108_68

def dom_d12_4 : Nat := (67555025218437360 * 18446744073709551616 + 67555025218437360)
set_option maxRecDepth 100000 in
def roots_d12_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd12_4_pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (7, 71), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (36, 38), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (68, 100), (69, 71), (69, 85), (69, 101), (70, 71), (70, 86), (70, 102), (84, 85), (84, 86), (84, 116)]
set_option maxRecDepth 100000 in
def Sd12_4_r1sG : List Nat := [6, 7, 7, 20, 21, 21, 22, 22, 23, 23, 36, 36, 36, 37, 37, 37, 68, 69, 69, 69, 70, 70, 70, 84, 84, 84]
set_option maxRecDepth 100000 in
def Sd12_4_r2sG : List Nat := [38, 39, 71, 52, 53, 85, 54, 86, 55, 87, 38, 52, 100, 39, 53, 101, 100, 71, 85, 101, 71, 86, 102, 85, 86, 116]
def Sd12_4_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd12_4_pool6G : List Nat := []
def Sd12_4_xsM : List Nat := roots_d12_4.map (· &&& dom_d12_4)
def Sd12_4_goalM : Nat := goalT &&& dom_d12_4
def Sd12_4_NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 6
  | 7 => 1
  | _ => 0
def Sd12_4_dictT : Nat → List Nat
  | 0 => [(45036683478958240 * 18446744073709551616 + 45036683478958240), (54044020174749888 * 18446744073709551616 + 54044020174749888), (67553994426286080 * 18446744073709551616 + 67553994426286080), (67555025202708480 * 18446744073709551616 + 67555025202708480), (67555025218437312 * 18446744073709551616 + 0), (67555025218437312 * 18446744073709551616 + 67555025218437312), (67555025218437360 * 18446744073709551616 + 0), 67555025218437360, (1030792151280 * 18446744073709551616 + 1030792151280), (15728880 * 18446744073709551616 + 15728880), (206158430256 * 18446744073709551616 + 206158430256), (13511005043687472 * 18446744073709551616 + 13511005043687472), (67554819060007104 * 18446744073709551616 + 67554819060007104), (67555025215291584 * 18446744073709551616 + 67555025215291584), (3145776 * 18446744073709551616 + 3145776), (67554819060007104 * 18446744073709551616 + 0), (67555025213194400 * 18446744073709551616 + 67555025213194400)]
  | _ => []
def Sd12_4_wireAt (i : Nat) : Nat := (Sd12_4_dictT (i / 64)).getD (i % 64) 0
def Sd12_4_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd12_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 5, 6], [7, 8, 0, 1, 3], [9, 8, 0, 1, 6], [10, 0, 1, 2, 3, 6], [8, 11, 0, 3, 6], [0, 2, 12, 3, 13, 6], [14, 0, 1, 2, 3, 6], [0, 1, 2, 15, 3, 6]]
  | _ => []
def Sd12_4_stT_L6 : Nat → List (List Nat)
  | 0 => [[8, 0, 1, 3, 6], [1, 2, 3, 16, 6], [9, 0, 1, 2, 6], [0, 1, 2, 12, 3, 6], [7, 0, 1, 2, 3], [0, 1, 2, 3, 13, 6]]
  | _ => []
def Sd12_4_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 6]]
  | _ => []
def Sd12_4_stT : Nat → Nat → List (List Nat)
  | 4 => Sd12_4_stT_L4
  | 5 => Sd12_4_stT_L5
  | 6 => Sd12_4_stT_L6
  | 7 => Sd12_4_stT_L7
  | _ => fun _ => []
def Sd12_4_SS (s j : Nat) : List Nat := ((Sd12_4_stT s (j / 64)).getD (j % 64) []).map Sd12_4_wireAt
def Sd12_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd12_4_SS s j).map (fun w => (w, projBit Sd12_4_r1sG w, projBit Sd12_4_r2sG w))
theorem Sd12_4_SD_eq (s j : Nat) :
    Sd12_4_SD s j = (Sd12_4_SS s j).map (fun w => (w, projBit Sd12_4_r1sG w, projBit Sd12_4_r2sG w)) := rfl
def Sd12_4_htAt (s i : Nat) : Nat := hk 0 (Sd12_4_SS s i)
def Sd12_4_BM : Nat → Nat
  | 4 => 2
  | 5 => 13
  | 6 => 10
  | 7 => 2
  | _ => 1
def Sd12_4_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd12_4_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 3, 3, 4, 4, 4, 5, 5, 5, 7, 8, 8]
  | _ => []
def Sd12_4_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 3, 3, 4, 4, 5, 5]
  | _ => []
def Sd12_4_btT_L7 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd12_4_btT : Nat → Nat → List Nat
  | 4 => Sd12_4_btT_L4
  | 5 => Sd12_4_btT_L5
  | 6 => Sd12_4_btT_L6
  | 7 => Sd12_4_btT_L7
  | _ => fun _ => []
def Sd12_4_btAt (s b : Nat) : Nat := (Sd12_4_btT s (b / 64)).getD (b % 64) 0
def Sd12_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd12_4_htAt s) (Sd12_4_NN s) h1 4 (Sd12_4_btAt s (h1 % Sd12_4_BM s))
def Sd12_4_idx (s : Nat) (zs : List Nat) : Nat := Sd12_4_idxH s (hk 0 zs)
def Sd12_4_hdT : Nat → List (Nat × Nat)
  | 0 => [(4, 0), (2, 0), (0, 0), (5, 0), (1, 0), (57600, 0), (3, 0), (807171, 0), (528641, 0), (528642, 0), (790787, 0), (41216, 0), (24832, 0), (6, 0), (528640, 0), (266496, 0)]
  | _ => []
def Sd12_4_CM : Nat → Nat
  | 4 => 4
  | 5 => 28
  | 6 => 10
  | _ => 1
def Sd12_4_cpT_L4 : Nat → List Nat
  | 0 => [35138605154306, 27704391892993, 31292639281154, 39065379536898, 45259821940740, 11074480373760, 39249043718147]
  | _ => []
def Sd12_4_cpT_L5 : Nat → List Nat
  | 0 => [900233035782, 7118201421824, 8002622062598, 9861421989891, 1953669054473, 5394419220489, 3855258681359, 4745256828929, 9477074649092, 2945393950722, 5417867214858, 3075939500046, 3265296072705, 4994207711244, 7143739621389, 3851970805771, 9604407230464, 5017734348803, 6936002560008, 7350171598863, 7825907187714, 3426350989312, 6792537767940, 42218422277, 2158535114763, 2645441118219, 2670694694914, 1984013271050, 2042213302273, 4100329963520, 9853968187395, 1438080040967, 5580768477186, 6527516213257, 8252859875340, 6913712259087, 372535853057, 6640550543363, 8699169996810, 1761743339528, 5968901439503, 1397286436864, 3022161838093, 3092264517638, 6743708467211, 2298449494028, 451877863429, 6708872413194, 4674505605134, 4790072115213, 7004705193987, 5158133563405, 5665557577731, 6861240401924]
  | _ => []
def Sd12_4_cpT_L6 : Nat → List Nat
  | 0 => [18920650506246, 1900249284610, 13983781617668, 9733002625030, 21598564122626, 24558010433538, 6628582424578, 7885661405186, 10123415453698, 118211608582, 6043898347520, 9667348201473, 14493938352128, 15626151788546, 19418972028930, 33247723521, 5971045580802, 12131209969666, 27643353497604]
  | _ => []
def Sd12_4_cpT : Nat → Nat → List Nat
  | 4 => Sd12_4_cpT_L4
  | 5 => Sd12_4_cpT_L5
  | 6 => Sd12_4_cpT_L6
  | _ => fun _ => []
def Sd12_4_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 7]
  | _ => []
def Sd12_4_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 9, 10, 11, 15, 17, 21, 23, 27, 27, 30, 31, 34, 35, 36, 39, 40, 41, 41, 44, 45, 46, 47, 48, 51, 54]
  | _ => []
def Sd12_4_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 3, 6, 7, 9, 15, 15, 19, 19]
  | _ => []
def Sd12_4_cbT : Nat → Nat → List Nat
  | 4 => Sd12_4_cbT_L4
  | 5 => Sd12_4_cbT_L5
  | 6 => Sd12_4_cbT_L6
  | _ => fun _ => []
def Sd12_4_cbAt (s b : Nat) : Nat := (Sd12_4_cbT s (b / 64)).getD (b % 64) 0
def Sd12_4_cpAt (s i : Nat) : Nat := (Sd12_4_cpT s (i / 64)).getD (i % 64) 0
def Sd12_4_cvAt (k : Nat) : Nat :=
  let e := (Sd12_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd12_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d13_4 roots_d13_4 6 s ws hint
  | 1 => checkCutEntry dom_d28_4 roots_d28_4 5 s ws hint
  | 2 => checkCutEntry dom_d14_4 roots_d14_4 5 s ws hint
  | 3 => checkCutEntry dom_d76_68 roots_d76_68 5 s ws hint
  | 4 => checkCutEntry dom_d44_4 roots_d44_4 5 s ws hint
  | 5 => checkCutEntry dom_d29_5 roots_d29_5 4 s ws hint
  | 6 => checkCutEntry dom_d108_68 roots_d108_68 4 s ws hint
  | _ => false
def Sd12_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd12_4_cpAt s) (fun k => Sd12_4_checkCutByIdx s ws (Sd12_4_cvAt k)) (h1 / Sd12_4_CM s) 12
    (Sd12_4_cbAt s (h1 % Sd12_4_CM s)) (Sd12_4_cbAt s (h1 % Sd12_4_CM s + 1))
def Sd12_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd12_4_cutHitH s (hk 0 ws) ws
theorem Sd12_4_cutHitH_sound {u ys} (h : Sd12_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d12_4 Sd12_4_goalM u ys := by
  unfold Sd12_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd12_4_checkCutByIdx u ys (Sd12_4_cvAt k) = true := hk1
  unfold Sd12_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d28_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d14_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d44_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d29_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d108_68 _ hc
  · contradiction
theorem Sd12_4_cutHit_sound {u ys} (h : Sd12_4_cutHit u ys = true) : ¬ RunD dom_d12_4 Sd12_4_goalM u ys := Sd12_4_cutHitH_sound h
def Sd12_4_symsG : List (List (Nat × Nat)) := []
theorem Sd12_4_symsG_ok : Sd12_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d12_4 == dom_d12_4) && (applyMoves ms Sd12_4_goalM == Sd12_4_goalM)) = true := by decide +kernel
def Sd12_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14)]
set_option maxRecDepth 100000 in
def Sd12_4_xsG : List Nat := [(54044020174749888 * 18446744073709551616 + 54044020174749888), (67553994426286080 * 18446744073709551616 + 67553994426286080)]
def Sd12_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd12_4_symsG cz (hk 0 cz)
def Sd12_4_oriC (zs : List Nat) : List Nat := capply dom_d12_4 Sd12_4_goalM (csel (ckeys Sd12_4_xsG Sd12_4_goalM zs) Sd12_4_netG) zs
def Sd12_4_ori (zs : List Nat) : List Nat := Sd12_4_oriP (Sd12_4_oriC zs)
theorem Sd12_4_ori_ok {u ys} (h : RunD dom_d12_4 Sd12_4_goalM u ys) : RunD dom_d12_4 Sd12_4_goalM u (Sd12_4_ori ys) :=
  pickMin_runD 0 (Sd12_4_oriC ys) (capply_runD (csel (ckeys Sd12_4_xsG Sd12_4_goalM ys) Sd12_4_netG) ys h) Sd12_4_symsG (Sd12_4_oriC ys) (hk 0 (Sd12_4_oriC ys)) Sd12_4_symsG_ok (capply_runD (csel (ckeys Sd12_4_xsG Sd12_4_goalM ys) Sd12_4_netG) ys h)
def Sd12_4_Z (s : Nat) := bar dom_d12_4 Sd12_4_goalM Sd12_4_pairsG Sd12_4_r1sG Sd12_4_r2sG Sd12_4_mpG Sd12_4_SD Sd12_4_SS Sd12_4_NN Sd12_4_htAt Sd12_4_idxH Sd12_4_ori 0 Sd12_4_pool6G Sd12_4_cutHitH s
theorem Sd12_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd12_4_Z 0 i = true := by omega
theorem Sd12_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd12_4_Z 1 i = true := by omega
theorem Sd12_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd12_4_Z 2 i = true := by omega
theorem Sd12_4_z3 : ∀ i, 0 ≤ i → i < 0 → Sd12_4_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_4_z4 : ∀ i, 0 ≤ i → i < 1 → Sd12_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd12_4_Z 4) 1 0 = true)
theorem Sd12_4_z5_0 : span (Sd12_4_Z 5) 4 0 = true := by decide +kernel
theorem Sd12_4_z5_1 : span (Sd12_4_Z 5) 4 4 = true := by decide +kernel
theorem Sd12_4_z5 : ∀ i, 0 ≤ i → i < 8 → Sd12_4_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd12_4_z5_0 i (by omega) (by omega) else span_ok Sd12_4_z5_1 i (by omega) (by omega))
theorem Sd12_4_z6_0 : span (Sd12_4_Z 6) 4 0 = true := by decide +kernel
theorem Sd12_4_z6_1 : span (Sd12_4_Z 6) 2 4 = true := by decide +kernel
theorem Sd12_4_z6 : ∀ i, 0 ≤ i → i < 6 → Sd12_4_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd12_4_z6_0 i (by omega) (by omega) else span_ok Sd12_4_z6_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_4_z7 : ∀ i, 0 ≤ i → i < 1 → Sd12_4_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd12_4_Z 7) 1 0 = true)
theorem Sd12_4_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd12_4_NN s, Sd12_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd12_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_4_z7 i (Nat.zero_le i) hi
def Sd12_4_RootG (s : Nat) : Bool :=
  scr dom_d12_4 Sd12_4_goalM s Sd12_4_pool6G Sd12_4_xsM || Sd12_4_cutHit s (Sd12_4_ori Sd12_4_xsM) || found Sd12_4_SS Sd12_4_NN Sd12_4_idx s (Sd12_4_ori Sd12_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_4_rootChecked : span Sd12_4_RootG 4 4 = true := by decide +kernel
theorem Sd12_4_proper_failG : ∀ zs ∈ Sd12_4_xsM.sublists, zs ≠ Sd12_4_xsM → unorientedCov Sd12_4_pairsG zs = false := by decide +kernel
theorem Sd12_4_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d12_4 Sd12_4_goalM s Sd12_4_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd12_4_rootChecked s hmin (by omega)
  unfold Sd12_4_RootG at hr
  rw [scr_no Sd12_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd12_4_cutHit_sound hcut (Sd12_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd12_4_SD_eq (by decide +kernel) Sd12_4_ori_ok Sd12_4_cutHitH_sound Sd12_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd12_4_ori_ok h))
theorem Sd12_4_noCircuit : Lower dom_d12_4 roots_d12_4 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd12_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd12_4_proper_failG Sd12_4_noRunFull
theorem low_d12_4 : Lower dom_d12_4 roots_d12_4 goalT 8 := Sd12_4_noCircuit

def dom_d23_5 : Nat := (35321811050528 * 18446744073709551616 + 35321811050528)
set_option maxRecDepth 100000 in
def roots_d23_5 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_5 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
theorem lowT_d23_5 : Lower dom_d29_5 roots_d29_5 (applyMoves isoMv_d23_5 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d29_5
theorem low_d23_5 : Lower dom_d23_5 roots_d23_5 goalT 4 :=
  lower_iso isoMv_d23_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_5

def dom_d21_5 : Nat := (176609055252640 * 18446744073709551616 + 176609055252640)
set_option maxRecDepth 100000 in
def roots_d21_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_5 : Lower dom_d21_5 roots_d21_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((141287244202112 * 18446744073709551616 + 141287244202112), 37, 39)] (by decide +kernel) (by decide +kernel) low_d23_5

def dom_d20_4 : Nat := (264913582878960 * 18446744073709551616 + 264913582878960)
set_option maxRecDepth 100000 in
def roots_d20_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd20_4_pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (7, 71), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (36, 38), (36, 44), (36, 100), (37, 39), (37, 45), (37, 101), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (70, 71), (70, 78), (70, 102)]
set_option maxRecDepth 100000 in
def Sd20_4_r1sG : List Nat := [6, 7, 7, 12, 12, 13, 13, 14, 14, 15, 15, 36, 36, 36, 37, 37, 37, 68, 68, 69, 69, 69, 70, 70, 70]
set_option maxRecDepth 100000 in
def Sd20_4_r2sG : List Nat := [38, 39, 71, 44, 76, 45, 77, 46, 78, 47, 79, 38, 44, 100, 39, 45, 101, 76, 100, 71, 77, 101, 71, 78, 102]
def Sd20_4_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd20_4_pool6G : List Nat := []
def Sd20_4_xsM : List Nat := roots_d20_4.map (· &&& dom_d20_4)
def Sd20_4_goalM : Nat := goalT &&& dom_d20_4
def Sd20_4_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd20_4_dictT : Nat → List Nat
  | 0 => [(176609055252640 * 18446744073709551616 + 176609055252640), (211930866303168 * 18446744073709551616 + 211930866303168), (264913582878720 * 18446744073709551616 + 263882790727680), (264913582878960 * 18446744073709551616 + 264913582817280), (263882790727680 * 18446744073709551616 + 263882790727680), (264913582817280 * 18446744073709551616 + 0), (264913582817280 * 18446744073709551616 + 264913582817280), (264913582866624 * 18446744073709551616 + 211930866303168), (264913582878960 * 18446744073709551616 + 0), (61680 * 18446744073709551616 + 61680), 264913582878960]
  | _ => []
def Sd20_4_wireAt (i : Nat) : Nat := (Sd20_4_dictT (i / 64)).getD (i % 64) 0
def Sd20_4_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd20_4_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 5, 3], [0, 4, 6, 7, 8], [0, 1, 6, 2, 8]]
  | _ => []
def Sd20_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 6, 8, 3], [9, 0, 1, 4, 8], [10, 0, 1, 4, 6, 8], [9, 0, 1, 4, 6, 8], [0, 1, 4, 5, 6, 8], [10, 0, 1, 4, 6]]
  | _ => []
def Sd20_4_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 6, 8]]
  | _ => []
def Sd20_4_stT : Nat → Nat → List (List Nat)
  | 3 => Sd20_4_stT_L3
  | 4 => Sd20_4_stT_L4
  | 5 => Sd20_4_stT_L5
  | 6 => Sd20_4_stT_L6
  | _ => fun _ => []
def Sd20_4_SS (s j : Nat) : List Nat := ((Sd20_4_stT s (j / 64)).getD (j % 64) []).map Sd20_4_wireAt
def Sd20_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd20_4_SS s j).map (fun w => (w, projBit Sd20_4_r1sG w, projBit Sd20_4_r2sG w))
theorem Sd20_4_SD_eq (s j : Nat) :
    Sd20_4_SD s j = (Sd20_4_SS s j).map (fun w => (w, projBit Sd20_4_r1sG w, projBit Sd20_4_r2sG w)) := rfl
def Sd20_4_htAt (s i : Nat) : Nat := hk 0 (Sd20_4_SS s i)
def Sd20_4_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd20_4_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd20_4_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2]
  | _ => []
def Sd20_4_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 1, 2, 3, 5, 6]
  | _ => []
def Sd20_4_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd20_4_btT : Nat → Nat → List Nat
  | 3 => Sd20_4_btT_L3
  | 4 => Sd20_4_btT_L4
  | 5 => Sd20_4_btT_L5
  | 6 => Sd20_4_btT_L6
  | _ => fun _ => []
def Sd20_4_btAt (s b : Nat) : Nat := (Sd20_4_btT s (b / 64)).getD (b % 64) 0
def Sd20_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd20_4_htAt s) (Sd20_4_NN s) h1 4 (Sd20_4_btAt s (h1 % Sd20_4_BM s))
def Sd20_4_idx (s : Nat) (zs : List Nat) : Nat := Sd20_4_idxH s (hk 0 zs)
def Sd20_4_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (1, 0), (3, 0), (0, 0)]
  | _ => []
def Sd20_4_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd20_4_cpT_L4 : Nat → List Nat
  | 0 => [12406815588353, 29413063458818, 35723402805251, 33568459456515, 8433819648000, 16679265173505, 63739194114051]
  | _ => []
def Sd20_4_cpT_L5 : Nat → List Nat
  | 0 => [3630555791360, 14608415653890, 1230817787907, 3234369961985, 15161141231618, 3069835870210, 7088140517379, 7807244632066, 16780359761923, 4333938868227, 6228169850880, 8289133985794, 15571019628547, 12639363727360, 14373969985537, 2639106670595, 6438148767744, 12753646714882, 8392114831363, 11121985781763, 16733692297219, 4568851742723, 14231270326272, 7365633441794, 17392747151363, 7683403743235, 16285134684160, 3637207498755, 8276121092096, 14907243823104]
  | _ => []
def Sd20_4_cpT : Nat → Nat → List Nat
  | 4 => Sd20_4_cpT_L4
  | 5 => Sd20_4_cpT_L5
  | _ => fun _ => []
def Sd20_4_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 4, 5, 7]
  | _ => []
def Sd20_4_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 9, 12, 13, 15, 17, 18, 21, 22, 22, 23, 25, 27, 30]
  | _ => []
def Sd20_4_cbT : Nat → Nat → List Nat
  | 4 => Sd20_4_cbT_L4
  | 5 => Sd20_4_cbT_L5
  | _ => fun _ => []
def Sd20_4_cbAt (s b : Nat) : Nat := (Sd20_4_cbT s (b / 64)).getD (b % 64) 0
def Sd20_4_cpAt (s i : Nat) : Nat := (Sd20_4_cpT s (i / 64)).getD (i % 64) 0
def Sd20_4_cvAt (k : Nat) : Nat :=
  let e := (Sd20_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd20_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d21_4 roots_d21_4 5 s ws hint
  | 1 => checkCutEntry dom_d21_5 roots_d21_5 5 s ws hint
  | 2 => checkCutEntry dom_d23_4 roots_d23_4 4 s ws hint
  | 3 => checkCutEntry dom_d28_4 roots_d28_4 5 s ws hint
  | _ => false
def Sd20_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd20_4_cpAt s) (fun k => Sd20_4_checkCutByIdx s ws (Sd20_4_cvAt k)) (h1 / Sd20_4_CM s) 12
    (Sd20_4_cbAt s (h1 % Sd20_4_CM s)) (Sd20_4_cbAt s (h1 % Sd20_4_CM s + 1))
def Sd20_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd20_4_cutHitH s (hk 0 ws) ws
theorem Sd20_4_cutHitH_sound {u ys} (h : Sd20_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d20_4 Sd20_4_goalM u ys := by
  unfold Sd20_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd20_4_checkCutByIdx u ys (Sd20_4_cvAt k) = true := hk1
  unfold Sd20_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d28_4 _ hc
  · contradiction
theorem Sd20_4_cutHit_sound {u ys} (h : Sd20_4_cutHit u ys = true) : ¬ RunD dom_d20_4 Sd20_4_goalM u ys := Sd20_4_cutHitH_sound h
def Sd20_4_symsG : List (List (Nat × Nat)) := []
theorem Sd20_4_symsG_ok : Sd20_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d20_4 == dom_d20_4) && (applyMoves ms Sd20_4_goalM == Sd20_4_goalM)) = true := by decide +kernel
def Sd20_4_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd20_4_xsG : List Nat := []
def Sd20_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd20_4_symsG cz (hk 0 cz)
def Sd20_4_oriC (zs : List Nat) : List Nat := capply dom_d20_4 Sd20_4_goalM (csel (ckeys Sd20_4_xsG Sd20_4_goalM zs) Sd20_4_netG) zs
def Sd20_4_ori (zs : List Nat) : List Nat := Sd20_4_oriP (Sd20_4_oriC zs)
theorem Sd20_4_ori_ok {u ys} (h : RunD dom_d20_4 Sd20_4_goalM u ys) : RunD dom_d20_4 Sd20_4_goalM u (Sd20_4_ori ys) :=
  pickMin_runD 0 (Sd20_4_oriC ys) (capply_runD (csel (ckeys Sd20_4_xsG Sd20_4_goalM ys) Sd20_4_netG) ys h) Sd20_4_symsG (Sd20_4_oriC ys) (hk 0 (Sd20_4_oriC ys)) Sd20_4_symsG_ok (capply_runD (csel (ckeys Sd20_4_xsG Sd20_4_goalM ys) Sd20_4_netG) ys h)
def Sd20_4_Z (s : Nat) := bar dom_d20_4 Sd20_4_goalM Sd20_4_pairsG Sd20_4_r1sG Sd20_4_r2sG Sd20_4_mpG Sd20_4_SD Sd20_4_SS Sd20_4_NN Sd20_4_htAt Sd20_4_idxH Sd20_4_ori 0 Sd20_4_pool6G Sd20_4_cutHitH s
theorem Sd20_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd20_4_Z 0 i = true := by omega
theorem Sd20_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd20_4_Z 1 i = true := by omega
theorem Sd20_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd20_4_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_4_z3 : ∀ i, 0 ≤ i → i < 1 → Sd20_4_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd20_4_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_4_z4 : ∀ i, 0 ≤ i → i < 3 → Sd20_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd20_4_Z 4) 3 0 = true)
theorem Sd20_4_z5_0 : span (Sd20_4_Z 5) 4 0 = true := by decide +kernel
theorem Sd20_4_z5_1 : span (Sd20_4_Z 5) 2 4 = true := by decide +kernel
theorem Sd20_4_z5 : ∀ i, 0 ≤ i → i < 6 → Sd20_4_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd20_4_z5_0 i (by omega) (by omega) else span_ok Sd20_4_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_4_z6 : ∀ i, 0 ≤ i → i < 1 → Sd20_4_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd20_4_Z 6) 1 0 = true)
theorem Sd20_4_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd20_4_NN s, Sd20_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd20_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_4_z6 i (Nat.zero_le i) hi
def Sd20_4_RootG (s : Nat) : Bool :=
  scr dom_d20_4 Sd20_4_goalM s Sd20_4_pool6G Sd20_4_xsM || Sd20_4_cutHit s (Sd20_4_ori Sd20_4_xsM) || found Sd20_4_SS Sd20_4_NN Sd20_4_idx s (Sd20_4_ori Sd20_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_4_rootChecked : span Sd20_4_RootG 3 4 = true := by decide +kernel
theorem Sd20_4_proper_failG : ∀ zs ∈ Sd20_4_xsM.sublists, zs ≠ Sd20_4_xsM → unorientedCov Sd20_4_pairsG zs = false := by decide +kernel
theorem Sd20_4_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d20_4 Sd20_4_goalM s Sd20_4_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd20_4_rootChecked s hmin (by omega)
  unfold Sd20_4_RootG at hr
  rw [scr_no Sd20_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd20_4_cutHit_sound hcut (Sd20_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd20_4_SD_eq (by decide +kernel) Sd20_4_ori_ok Sd20_4_cutHitH_sound Sd20_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd20_4_ori_ok h))
theorem Sd20_4_noCircuit : Lower dom_d20_4 roots_d20_4 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd20_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd20_4_proper_failG Sd20_4_noRunFull
theorem low_d20_4 : Lower dom_d20_4 roots_d20_4 goalT 7 := Sd20_4_noCircuit

def dom_d6_4 : Nat := (3472328296227680304 * 18446744073709551616 + 3472328296227680304)
set_option maxRecDepth 100000 in
def roots_d6_4 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d6_4 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d6_4 : Lower dom_d20_4 roots_d20_4 (applyMoves isoMv_d6_4 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d20_4
theorem low_d6_4 : Lower dom_d6_4 roots_d6_4 goalT 7 :=
  lower_iso isoMv_d6_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d6_4

def dom_d100_68 : Nat := (4042322160 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d100_68 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d100_68 : Lower dom_d100_68 roots_d100_68 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4026593280 * 18446744073709551616 + 0), 68, 76)] (by decide +kernel) (by decide +kernel) low_d108_68

def dom_d4_4 : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
set_option maxRecDepth 100000 in
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd4_4_pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (7, 71), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 38), (36, 44), (36, 52), (36, 100), (37, 39), (37, 45), (37, 53), (37, 101), (68, 76), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (70, 71), (70, 78), (70, 86), (70, 102), (84, 85), (84, 86), (84, 92), (84, 116)]
set_option maxRecDepth 100000 in
def Sd4_4_r1sG : List Nat := [6, 7, 7, 12, 12, 13, 13, 14, 14, 15, 15, 20, 21, 21, 22, 22, 23, 23, 28, 28, 29, 29, 30, 30, 31, 31, 36, 36, 36, 36, 37, 37, 37, 37, 68, 68, 69, 69, 69, 69, 70, 70, 70, 70, 84, 84, 84, 84]
set_option maxRecDepth 100000 in
def Sd4_4_r2sG : List Nat := [38, 39, 71, 44, 76, 45, 77, 46, 78, 47, 79, 52, 53, 85, 54, 86, 55, 87, 60, 92, 61, 93, 62, 94, 63, 95, 38, 44, 52, 100, 39, 45, 53, 101, 76, 100, 71, 77, 85, 101, 71, 78, 86, 102, 85, 86, 92, 116]
def Sd4_4_mpG : Nat := 2 ^ 48 - 1
set_option maxRecDepth 100000 in
def Sd4_4_pool6G : List Nat := []
def Sd4_4_xsM : List Nat := roots_d4_4.map (· &&& dom_d4_4)
def Sd4_4_goalM : Nat := goalT &&& dom_d4_4
def Sd4_4_NN : Nat → Nat
  | 5 => 2
  | 6 => 36
  | 7 => 42
  | 8 => 11
  | 9 => 1
  | _ => 0
def Sd4_4_dictT : Nat → List Nat
  | 0 => [(11574427654092267680 * 18446744073709551616 + 11574427654092267680), (13889313184910721216 * 18446744073709551616 + 13889313184910721216), (17361376567555522560 * 18446744073709551616 + 17361376567555522560), (17361588498421825728 * 18446744073709551616 + 17361588498421825728), (17361641481122672640 * 18446744073709551616 + 17294086455919964160), (17361641481138401520 * 18446744073709551616 + 17361641477096079360), (264913582878960 * 18446744073709551616 + 264913582878960), 17361641481138401520, (11574427654092267680 * 18446744073709551616 + 17361641481138401520), (17294086455919964160 * 18446744073709551616 + 17294086455919964160), (17361641477096079360 * 18446744073709551616 + 17361641477096079360), (17361641481138389184 * 18446744073709551616 + 0), (17361641481138401520 * 18446744073709551616 + 0), (4042322160 * 18446744073709551616 + 4042322160), (3472328296227680304 * 18446744073709551616 + 3472328296227680304), (12336 * 18446744073709551616 + 12336), (17361641479790960800 * 18446744073709551616 + 17361641479790960800), (13889313184910733552 * 18446744073709551616 + 13889313184910733552), (17361641480329937088 * 18446744073709551616 + 13889313184910721216), (3472328296227680304 * 18446744073709551616 + 3472328295419215872), (17361641479790960800 * 18446744073709551616 + 0), (808464432 * 18446744073709551616 + 3472328296227680304), (17361641481138339840 * 18446744073709551616 + 0), (17361588498421825728 * 18446744073709551616 + 17361641481138401520), (17361641481138389184 * 18446744073709551616 + 17361376567555522560), (17361641481138389184 * 18446744073709551616 + 17361588498421825728), (808464432 * 18446744073709551616 + 0), (13889313184910721216 * 18446744073709551616 + 17361641481138401520), (17361641481138380960 * 18446744073709551616 + 17361376567555522560), (17361641477096079360 * 18446744073709551616 + 0), (1347440720 * 18446744073709551616 + 17361641481138401520), (1347440720 * 18446744073709551616 + 1347440720), (808464432 * 18446744073709551616 + 17361641481138401520), (17361641480329937088 * 18446744073709551616 + 17361641480329937088), (17361641481138339840 * 18446744073709551616 + 17361641481138339840), (61680 * 18446744073709551616 + 61680), (17361641481138389184 * 18446744073709551616 + 17361641481138389184), (17361641479790960800 * 18446744073709551616 + 11574427654092267680), (17361641481138401520 * 18446744073709551616 + 17361376567555522560)]
  | _ => []
def Sd4_4_wireAt (i : Nat) : Nat := (Sd4_4_dictT (i / 64)).getD (i % 64) 0
def Sd4_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 0, 1, 4, 5]]
  | _ => []
def Sd4_4_stT_L6 : Nat → List (List Nat)
  | 0 => [[7, 6, 8, 1, 9, 10], [0, 1, 9, 2, 10, 11, 12], [13, 6, 14, 0, 9, 12], [7, 6, 14, 0, 9, 10], [15, 0, 1, 9, 2, 10, 12], [13, 6, 1, 9, 16, 12], [7, 6, 1, 9, 10, 16], [0, 1, 2, 4, 5], [0, 1, 17, 9, 2, 10, 12], [6, 0, 9, 10, 18, 12], [19, 0, 9, 2, 10, 12], [6, 1, 9, 10, 20, 12], [21, 0, 9, 2, 10, 12], [0, 1, 9, 3, 10, 22, 12], [0, 1, 9, 2, 23, 10, 12], [0, 1, 9, 2, 10, 24, 12], [0, 1, 2, 3, 10, 4, 12], [0, 1, 9, 2, 10, 25, 12], [26, 0, 1, 9, 2, 10, 12], [0, 27, 9, 2, 3, 10, 12], [6, 0, 1, 10, 4, 12], [1, 9, 2, 10, 20, 28, 12], [0, 9, 2, 3, 10, 18, 12], [21, 0, 1, 9, 2, 10, 12], [0, 1, 9, 2, 3, 29, 5], [0, 9, 2, 10, 18, 25, 12], [6, 0, 1, 9, 29, 5], [30, 1, 9, 2, 10, 16, 12], [7, 13, 6, 0, 1, 9], [7, 31, 1, 9, 2, 10], [30, 1, 9, 2, 10, 12], [30, 1, 9, 2, 10, 20, 12], [32, 0, 1, 9, 2, 10, 12], [0, 9, 3, 10, 33, 34, 12], [21, 0, 9, 2, 10, 18, 12], [35, 1, 9, 2, 10, 16, 12]]
  | _ => []
def Sd4_4_stT_L7 : Nat → List (List Nat)
  | 0 => [[1, 9, 2, 10, 20, 12], [0, 1, 9, 2, 10, 34, 36, 12], [7, 1, 9, 2, 10, 16], [0, 1, 9, 2, 3, 29, 10, 12], [0, 1, 9, 3, 10, 34, 12], [0, 1, 9, 2, 29, 5], [7, 0, 1, 9, 2, 3, 10], [6, 1, 9, 10, 16, 12], [7, 0, 1, 27, 9, 2, 10], [6, 14, 0, 9, 10, 12], [13, 1, 9, 2, 16, 12], [0, 1, 2, 10, 4, 12], [0, 1, 9, 2, 10, 18, 12], [1, 9, 2, 10, 37, 12], [1, 9, 2, 10, 16, 34, 12], [6, 0, 1, 9, 29, 10, 12], [14, 0, 9, 2, 10, 34, 12], [0, 1, 27, 9, 2, 10, 12], [31, 1, 9, 2, 10, 12], [13, 0, 1, 9, 2, 3, 12], [7, 8, 1, 9, 2, 10], [7, 6, 0, 1, 9, 10], [7, 0, 1, 9, 2, 3, 10, 12], [0, 1, 9, 2, 3, 10, 12, 5], [13, 0, 1, 9, 2, 3, 10, 12], [7, 13, 0, 1, 9, 2], [7, 0, 1, 9, 2, 10, 34], [8, 1, 9, 2, 10, 12], [1, 9, 2, 10, 20, 16, 12], [13, 6, 0, 1, 9, 12], [35, 0, 1, 9, 2, 10, 12], [14, 0, 9, 2, 10, 12, 38], [7, 6, 0, 1, 9, 10, 12], [6, 0, 1, 9, 10, 12, 5], [13, 6, 0, 1, 9, 10, 12], [0, 1, 9, 2, 10, 22, 12], [35, 0, 1, 9, 2, 10, 34, 12], [13, 0, 1, 9, 2, 34, 12], [0, 1, 9, 2, 10, 33, 34, 12], [0, 1, 9, 2, 10, 22, 34, 12], [0, 9, 2, 10, 18, 12], [0, 1, 9, 2, 10, 36, 12]]
  | _ => []
def Sd4_4_stT_L8 : Nat → List (List Nat)
  | 0 => [[1, 9, 2, 10, 16, 12], [0, 1, 9, 2, 10, 12, 5], [0, 1, 9, 2, 29, 10, 12], [7, 0, 1, 9, 2, 10, 12], [0, 1, 9, 2, 10, 12, 38], [0, 1, 9, 2, 3, 10, 12], [6, 0, 1, 9, 10, 12], [13, 0, 1, 9, 2, 10, 12], [13, 0, 1, 9, 2, 12], [0, 1, 9, 2, 10, 34, 12], [7, 0, 1, 9, 2, 10]]
  | _ => []
def Sd4_4_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 1, 9, 2, 10, 12]]
  | _ => []
def Sd4_4_stT : Nat → Nat → List (List Nat)
  | 5 => Sd4_4_stT_L5
  | 6 => Sd4_4_stT_L6
  | 7 => Sd4_4_stT_L7
  | 8 => Sd4_4_stT_L8
  | 9 => Sd4_4_stT_L9
  | _ => fun _ => []
def Sd4_4_SS (s j : Nat) : List Nat := ((Sd4_4_stT s (j / 64)).getD (j % 64) []).map Sd4_4_wireAt
def Sd4_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd4_4_SS s j).map (fun w => (w, projBit Sd4_4_r1sG w, projBit Sd4_4_r2sG w))
theorem Sd4_4_SD_eq (s j : Nat) :
    Sd4_4_SD s j = (Sd4_4_SS s j).map (fun w => (w, projBit Sd4_4_r1sG w, projBit Sd4_4_r2sG w)) := rfl
def Sd4_4_htAt (s i : Nat) : Nat := hk 0 (Sd4_4_SS s i)
def Sd4_4_BM : Nat → Nat
  | 5 => 4
  | 6 => 55
  | 7 => 64
  | 8 => 17
  | 9 => 2
  | _ => 1
def Sd4_4_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2]
  | _ => []
def Sd4_4_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 3, 3, 3, 3, 4, 4, 6, 6, 6, 6, 7, 7, 7, 9, 10, 11, 13, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 19, 19, 19, 21, 21, 22, 22, 23, 24, 25, 25, 25, 25, 25, 25, 27, 28, 28, 29, 31, 32, 33, 34, 34, 35]
  | _ => []
def Sd4_4_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 4, 6, 6, 7, 8, 8, 9, 9, 10, 10, 10, 12, 14, 15, 15, 16, 16, 17, 18, 20, 21, 22, 22, 24, 25, 25, 25, 25, 26, 26, 27, 27, 28, 29, 29, 29, 29, 30, 31, 32, 32, 34, 36, 36, 37, 37, 38, 39]
  | _ => []
def Sd4_4_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 3, 3, 3, 6, 7, 7, 8, 8, 9, 9, 11, 11, 11]
  | _ => []
def Sd4_4_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd4_4_btT : Nat → Nat → List Nat
  | 5 => Sd4_4_btT_L5
  | 6 => Sd4_4_btT_L6
  | 7 => Sd4_4_btT_L7
  | 8 => Sd4_4_btT_L8
  | 9 => Sd4_4_btT_L9
  | _ => fun _ => []
def Sd4_4_btAt (s b : Nat) : Nat := (Sd4_4_btT s (b / 64)).getD (b % 64) 0
def Sd4_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd4_4_htAt s) (Sd4_4_NN s) h1 4 (Sd4_4_btAt s (h1 % Sd4_4_BM s))
def Sd4_4_idx (s : Nat) (zs : List Nat) : Nat := Sd4_4_idxH s (hk 0 zs)
def Sd4_4_hdT : Nat → List (Nat × Nat)
  | 0 => [(1156727227138, 0), (1156710449920, 0), (1347469824, 0), (1129366017, 0), (5, 0), (6, 0), (0, 0), (1381024258, 0), (2, 0), (3, 0), (1129366018, 0), (1156710449923, 0), (1364247042, 0), (4, 0), (1364247040, 0), (1158418946, 0), (1129366016, 0), (1097984, 0), (73986, 0), (1347469826, 0), (1347469825, 0), (8430080, 0), (58794496, 0), (1158418945, 0), (1097985, 0), (73984, 0), (1102080, 0), (809574913, 0), (57600, 0), (1381024256, 0), (88154625, 0), (1158435329, 0), (88154624, 0), (1, 0), (893915648, 0), (93098497, 0), (42017280, 0), (790786, 0), (823555, 0), (41217, 0), (42000896, 0), (1097987, 0), (93065729, 0), (57603, 0), (1347469827, 0), (809542145, 0), (88154626, 0), (790785, 0), (1158451712, 0), (57602, 0), (1364247041, 0), (826823169, 0), (809558529, 0), (73987, 0), (93098496, 0), (1097986, 0), (42017281, 0), (823552, 0), (625025536, 0), (58794497, 0), (1158451713, 0), (41219, 0), (843354625, 0), (807170, 0)]
  | 1 => [(25207297, 0), (88154627, 0), (24834, 0), (41216, 0), (810029568, 0), (42000897, 0), (545025, 0), (1381024257, 0), (93082113, 0), (1364247043, 0), (1129366019, 0), (843092480, 0), (25240065, 0), (625025537, 0), (1381024259, 0), (809525761, 0), (827068929, 0), (25223681, 0), (356590081, 0), (528640, 0), (893932033, 0), (893686273, 0), (843846145, 0), (1085696, 0), (1158418947, 0), (1102082, 0), (1085697, 0), (790787, 0), (73985, 0), (57601, 0), (24833, 0), (807169, 0), (299265, 0), (1085699, 0), (823553, 0), (1102081, 0), (37120, 0), (1102083, 0), (8448, 0), (790784, 0)]
  | _ => []
def Sd4_4_CM : Nat → Nat
  | 4 => 2
  | 5 => 28
  | 6 => 231
  | 7 => 244
  | 8 => 14
  | _ => 1
def Sd4_4_cpT_L4 : Nat → List Nat
  | 0 => [28456567242752, 51728884170753, 119922771886081]
  | _ => []
def Sd4_4_cpT_L5 : Nat → List Nat
  | 0 => [1716190773253, 3990296657921, 4627416678405, 5029376229380, 6807602462728, 3146959159298, 9673610428422, 1402196656132, 1766354780165, 5127845249040, 8718736359429, 3495538786310, 5993703604224, 2601041723399, 5100854444045, 9998837219344, 7266820096008, 2725569822728, 6041628114956, 1044167786500, 4153401999373, 8528530178048, 3476882587649, 7054620033028, 9630393303041, 968919810051, 5887954321409, 3884066406412, 1989078614017, 4676919754760, 5541814009857, 7813921243141, 3465536864266, 9659683373069, 172606554113, 2224659365894, 7986778013696, 8121364905992, 5318880591889, 8816841850883, 4263350042638, 5511206535174, 569000067074, 3856401498113, 4723059785743, 5750685827074, 3620203986955, 3564945735684, 5806768652289, 8867005857795, 3361246609417, 4944073195526, 9134342012942, 2719912689672]
  | _ => []
def Sd4_4_cpT_L6 : Nat → List Nat
  | 0 => [12637634573, 1015613882372, 1080543543300, 109389217820, 514042757175, 625581424644, 1142634905686, 1160956018736, 810082697266, 1016042553349, 72975187970, 523860967480, 703812927552, 1164937986063, 754214043652, 811436277769, 159189368860, 289273282579, 302794539011, 352860307479, 1019555282969, 1028524212254, 4563730445, 529849647121, 551594229810, 825645334532, 201135292457, 119438376964, 377048334397, 476098396163, 868311760909, 1065514696721, 917916090376, 189849993233, 366987640882, 945655447587, 1057392820228, 918111912011, 70235979799, 258181103622, 382685544498, 1170098552836, 795410104327, 1048954142724, 326816890937, 382450139198, 467206078468, 540298772493, 638387486740, 229363023899, 242685509636, 873641345062, 113310826521, 312157077508, 1153819410445, 342068756539, 260294246412, 779522998354, 487618576392, 1076553449512, 206714241047, 369698209806, 810047766532, 318742986810]
  | 1 => [632088756237, 525996130325, 1173982806041, 1206991257613, 121328762910, 454320586777, 697052823556, 741758402564, 549555929108, 1200901718020, 716638847010, 197255299076, 585780559921, 862905172018, 1095251722328, 1195896995844, 285009903668, 194609872912, 716839518212, 787409338371, 856419532808, 878603075634, 885461942285, 993140015127, 1046155100190, 219587018796, 1131858362372, 1215029051396, 1051403485192, 305259020344, 540096987149, 830137499678, 541308616766, 489468133446, 17714577422, 102694387725, 269655670790, 656123297844, 1033292349526, 239707684913, 910535098381, 928022790167, 447875252266, 608179847172, 903531921449, 19169542148, 96935280655, 213697363972, 224263274502, 608805257220, 234116808750, 539902017554, 1018659667983, 52358086676, 131875274756, 768499843097, 1019899674632, 53810495509, 283004174341, 537832194124, 768928514068, 877308018694, 975693217804, 439776968723]
  | 2 => [547816996870, 1052089188360, 1207449092106, 425724346381, 900197384202, 1069365198931, 59064844302, 492440190980, 615476494339, 1036994871303, 399248588802, 728113414207, 549981323266, 113303945246, 478359519238, 295653015606, 414755258418, 541771628622, 1003033919518, 303997911077, 529278894155, 221632397357, 526103937074, 862281596932, 1057811595270, 138411048993, 348884762684, 490340876302, 867246145585, 893965762645, 710734774285, 810278780934, 937571581966, 1017497714718, 854880354354, 90616561689, 540567732274, 922984513564, 143727656994, 779384520707, 129520566304, 389836374075, 994664316974, 1049156452375, 1110789324808, 204637405227, 494985543747, 552572878862, 592745791533, 1162329587716, 112704225288, 140416712729, 145699766307, 173491748884, 339262963716, 506827636808, 705451524165, 333961560102, 783309209604, 286664884228, 314610745367, 545427750925, 820727906317, 850985418806]
  | 3 => [1066599514128, 364283625489, 698896678954, 1190357827590, 50230132749, 276923678725, 334273576973, 300253642756, 761961578551, 78771126296, 927580291149, 969897803780, 67858726934, 309757149197, 407718002754, 439797612612, 453816156185, 604953182255, 414788288528, 293853069365, 807279001624, 910672789554, 677115265037, 809777430565, 835176955907, 574416814110, 1116451045380, 1202893488136, 1100250808326, 1151808634883, 69312184324, 240786341892, 475701575726, 1088919175235, 410953580596, 967308607561, 294901383196, 238220214305, 328374616072, 202705535018, 239347957762, 378832027703, 1109812576331, 212019576854, 1055734824983, 80387244046, 1217277984780, 859607007299, 1141782151178, 180070121492, 326458867768, 376278286340, 495676358727, 1028793303044, 291132669955, 507713159241, 544684376124, 110806171677, 315098595357, 790873964557, 876604620818, 302550745143, 432659890243, 535435149335]
  | 4 => [744471265297, 800079675416, 159576358950, 567007903762, 1117854695426, 156538044453, 573851172878, 758962454532, 901214961728, 357089411116, 605546676237, 1187498557447, 361782509572, 701873979396, 732855992322, 996476059652, 241036361734, 374143844397, 519546077188, 657360158736, 384472580100, 690182029340, 815254405124, 405199061056, 480415973406, 486849577029, 499254165527, 941733380180, 983259217922, 735984222238, 919455137796, 1069030244409, 1044715667469, 259054239794, 690457542673, 772751294478, 1106494357512, 174219395076, 842095853588, 721492574257, 274765512755, 606717018191, 930672869401, 148642070564, 406015311937, 472685674505, 711741997073, 719422750801, 1021173956621, 726525280269, 92148924442, 362994663457, 385683619903, 120949374980, 249595297796, 743928692744, 536343150606, 740635574286, 1147591721001, 498159517709, 868776411149, 1034386472964, 1131195400196, 1130851205122]
  | 5 => [667317305372, 122927775775, 1055355371536, 260670357506, 1217515094020, 138431889423, 814626832412, 838236700702, 1062764544038, 238786379806, 12574261265, 644712759313, 148393885700, 272740777988, 626205261870, 980362788914, 1122775007287, 626804523021, 149275279372, 300565659662, 810565107735, 887379263504, 1143556931588, 62374412305, 754134286338, 988507930628, 634178502693, 764187181065, 267892228100, 865106264148, 1040704536663, 1164280463431, 235801935919, 797444603970, 602883489854, 522538713162, 592451993660, 1153406795796, 171352260647, 1213071032353, 226916565015, 894962827300, 1051779596294, 682572185626, 160211927064, 544229294086, 404158677005, 953034407938, 79535210500, 797654712348, 605802463236, 877538574352, 359920042014, 856630951945, 940384518152, 1180946857990, 238692925488, 474974978052, 923353153551, 473093177348, 751249326147, 103419281435, 291730948130, 422376898564]
  | 6 => [440100126724, 943585099826, 47688450067, 215579557892, 629799518213, 731293417476, 842569482253, 1101496451122, 897887764515, 573930864644, 716626264066, 863324078143, 920918687746, 1026000617475, 565902966816, 898614099971, 1214669586436, 641130430480, 845422854160, 1030816006157, 863543558157, 473763872791, 508049424453, 369869127703, 474532675611, 488965603383, 731755315282, 945489444901, 341127790608, 587238408251, 802540290071, 198427148296, 488227667991, 840482947089, 225902526466, 427214635033, 334191394853, 10252910610, 150406692880, 427159650308, 957778755609, 516187947041, 816605560852, 1011401818116, 480848773122, 868670963716, 593066983454, 629910274128, 1145381978132, 1168791044100, 787272433692, 831069356052, 186071777320, 366498414622, 692523106308, 1109163376729, 194674556931, 116506427398, 539896709197, 903464222733, 1125717049349, 500372275202, 369873059895, 1106526076932]
  | 7 => [1108074823730, 315342258233, 907348607062, 1032578990083, 1177722814547, 358999392269, 883429146637, 488499314708, 553036546052, 741393891353, 750775697491, 867462479876, 330232627240]
  | _ => []
def Sd4_4_cpT_L7 : Nat → List Nat
  | 0 => [107364876292, 1121131692069, 40815755282, 118605283332, 921886523416, 1100275580932, 921433800798, 1085747757084, 18276483115, 449193771041, 657482579972, 818772050010, 551747780665, 88570920968, 103118602333, 827692810266, 878345322500, 913832083481, 1084788899932, 45232226313, 642743140380, 979672236060, 519083589699, 624053125218, 687566553105, 1092677599331, 66477490194, 1125937315844, 40057045083, 103561101316, 440490197020, 847548448858, 1025746927683, 1039297478743, 110808072262, 612900864025, 987670904860, 1101589643290, 179735035908, 939493818393, 1110450634844, 43117772839, 217210552324, 268574523417, 104719581241, 141355122692, 1045073035290, 127579258970, 240538353681, 380489367619, 614102990852, 638562598937, 505523142680, 936640643076, 249532252184, 294236258329, 513774190693, 542491213917, 801912782856, 391151026209, 540642705436, 577278246916, 242357436503, 1058296889348]
  | 1 => [514435186705, 106185359399, 707786637316, 823416258650, 395421089805, 599058808836, 411128496226, 84530102367, 109346488413, 351891685400, 521343139897, 692299956322, 716975243268, 1091016786012, 891107409928, 1080205705257, 84249935921, 427761139740, 809965322248, 1143709761540, 329582641178, 1029671551033, 229604982854, 255845466137, 957266264092, 1113675399176, 1128223080541, 106030497829, 506948419610, 635394523145, 1116678520924, 49345658919, 1148870983763, 674268184609, 999433502758, 367760310339, 519908884488, 749863829508, 1036140412954, 11904352260, 811669520474, 851190743068, 896014155793, 1004674809862, 1008018849796, 1150003642415, 281507201049, 441002819592, 312008704028, 994236629082, 1105548214339, 459959762948, 388182638609, 461220347908, 1076047708253, 579747643481, 588801179652, 701842784339, 466664554504, 500254310457, 757289320481, 169351381058, 966827573318, 904132034652]
  | 2 => [448985956369, 485621497860, 62572527710, 166029295713, 383295619080, 698527842402, 894089297945, 240373661700, 343914119172, 975739617363, 928005619811, 1016942493753, 1016046878759, 299178000410, 470134816867, 727555178521, 1075002146833, 1142273146970, 1146179158071, 15505096712, 95466029064, 929793769564, 26453934088, 892339748892, 1063679819782, 1134450966621, 919751032857, 369575854084, 807506411546, 720424075289, 387924164617, 299279646748, 314424623161, 570594623578, 865609515025, 923393327112, 1036566331416, 2645557295, 609057243223, 473208782861, 746085810201, 736100352093, 927849381916, 1126411206723, 220351954961, 1134675886170, 203732615251, 286431248388, 511643091042, 1107095519265, 564184678492, 755933708313, 59536441350, 872919793734, 1104690020360, 789964455944, 215572807688, 428374360072, 476362702947, 745327624220, 867848552515, 947566215261, 794777354266, 910290387027]
  | 3 => [589846413404, 781595443225, 499560087585, 887618994180, 130909339676, 273967349773, 1112579637273, 152704253958, 254814126088, 327935131705, 711968161885, 520355643475, 735727517704, 1042794217496, 453897617416, 540052488284, 926831476740, 1143386472465, 1138241372185, 70908510275, 569937363042, 763858255900, 207622897681, 570619068506, 651967332391, 118541451270, 761389252616, 13233225798, 450191556612, 565714223196, 40089944156, 171695734882, 173327974483, 344284790854, 363444764729, 694943809540, 52452327517, 567866753037, 99886825562, 278275883012, 349535273059, 289477951587, 681656385619, 1019152826455, 814255046662, 390190727176, 409148653596, 607618859101, 799367888924, 676620009478, 226936356868, 303937617924, 720090693689, 355216457777, 371571621935, 629399420975, 855909466136, 267541479428, 1096054997091, 105769992218, 147563544674, 183300784146, 572124627031, 64532054024]
  | 4 => [837109416026, 1137603903537, 2427846684, 259824943108, 361151856646, 1030825050205, 166296158233, 185439682647, 388610916365, 846021460055, 965688229906, 583486668893, 1039372910600, 208962519058, 1016399659012, 350512676934, 356606017633, 672201506833, 728803246163, 858909376604, 1103116566627, 668927328339, 454593544239, 141279625242, 472778670084, 605267230767, 459146526813, 991349964818, 258206007393, 884571111516, 287230853212, 321710063620, 1009671340125, 944397811720, 399145697319, 497925554202, 515962109976, 682510319629, 707711139857, 1023227789405, 343490625540, 312892588124, 643762552870, 1022702649350, 1078984376419, 280667160604, 539509719138, 851312115804, 74014457943, 791546036228, 573199286280, 963226959911, 163627925574, 226734964785, 1064357068817, 466420432994, 876973850716, 804890542127, 12886540301, 780572229719, 817207771140, 100328865835, 248515526693, 1009122410545]
  | 5 => [248773083223, 491829919768, 1048327880802, 1120872824924, 902343557213, 1133505937508, 1079740661764, 302627422247, 873075638355, 1030902972453, 324179460104, 924124119087, 1022745313284, 1146534559836, 255288737798, 517584650273, 1050895384580, 1142024699997, 230053314564, 330665033821, 1086981144666, 447484592134, 722232672345, 458823172194, 970109026396, 109226688520, 306785943556, 881189847133, 43609817175, 214566633562, 907704729628, 977266540640, 352445595695, 1082023870503, 15429599315, 735789056025, 894746296413, 192489521156, 551938228311, 559928180777, 995770761308, 351034146905, 530982371332, 800501006435, 180511637508, 635942076424, 579196878856, 755156713485, 995976478759, 244255293539, 847703900227, 13389070419, 135078215735, 916526858287, 460676530204, 761450790937, 372075528275, 725661319261, 826162741347, 798189748228, 1125433344043, 288760856601, 483936436323, 917465661495]
  | 6 => [953134350406, 553745645660, 734573363228, 810686808088, 195545792525, 400675700803, 457220685911, 640828047364, 1018767802381, 554370007097, 562657689625, 577620082786, 665660489767, 314422591513, 1099630706791, 951259168772, 220794519642, 579407380572, 236658032739, 674572533827, 239008284696, 539209171031, 691357745160, 867923984392, 146757910571, 1128428208181, 185157091389, 343300112441, 588319424537, 874979000338, 1013543207005, 647914323992, 781670875140, 140256411745, 641915879513, 771224567836, 38346293252, 990277271639, 1012073693197, 1035323768879, 489445195789, 779223236636, 803089547288, 1116152332316, 86757081149, 338898976794, 900640735250, 943391309919, 1049857884217, 503971893, 944236658713, 64008028164, 274644664420, 596382646280, 836625367066, 161256702050, 430114930692, 219850145796, 1056151502915, 144902782982, 834339274790, 85788590084, 170168746041, 670972641373]
  | 7 => [155294302278, 332195037212, 669124132892, 705759674372, 969898393625, 33909768282, 273944215560, 1036754354180, 1077673132134, 486694584412, 597179826269, 196968513544, 589239877731, 225184120840, 355454943331, 497208459289, 533844000772, 245511880708, 944214245404, 606091870236, 735939264550, 118405267552, 799443320836, 72324218884, 618960388143, 845456670724, 609123303491, 919434821689, 60902604833, 161546043401, 212731363377, 512356319324, 1003787780183, 121134972954, 522870194201, 559505735684, 579518201943, 700312715334]
  | _ => []
def Sd4_4_cpT_L8 : Nat → List Nat
  | 0 => [1867315019809, 4772281319430, 16780695175174, 17354364157958, 8673015627782, 4449318797318, 2022639206406, 5040071507974, 11122639372321, 11231182651425, 2049251868705, 11883211128841, 8143106277382, 881952751622, 5391163523078, 11606992617478, 1628662333473, 7185882546209, 13033034285064, 7974048497697, 9046885400584, 15516345368584, 17327698083873, 7053473218593, 9123933782049, 17002544300038]
  | _ => []
def Sd4_4_cpT : Nat → Nat → List Nat
  | 4 => Sd4_4_cpT_L4
  | 5 => Sd4_4_cpT_L5
  | 6 => Sd4_4_cpT_L6
  | 7 => Sd4_4_cpT_L7
  | 8 => Sd4_4_cpT_L8
  | _ => fun _ => []
def Sd4_4_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3]
  | _ => []
def Sd4_4_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 7, 10, 11, 13, 14, 16, 17, 19, 19, 22, 25, 27, 28, 32, 34, 34, 38, 39, 40, 42, 46, 47, 50, 53, 54]
  | _ => []
def Sd4_4_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 3, 7, 8, 10, 14, 16, 16, 16, 22, 23, 26, 27, 31, 32, 33, 33, 33, 35, 37, 38, 42, 44, 49, 52, 55, 56, 58, 58, 60, 62, 63, 63, 65, 66, 68, 68, 72, 74, 75, 75, 76, 76, 80, 81, 84, 89, 92, 93, 95, 96, 97, 98, 99, 103, 103, 106, 109, 114, 117, 121, 122, 124]
  | 1 => [124, 126, 127, 131, 134, 136, 136, 138, 139, 140, 141, 143, 147, 149, 153, 158, 162, 163, 166, 168, 171, 173, 173, 176, 178, 184, 185, 187, 193, 196, 199, 201, 204, 209, 210, 211, 212, 214, 216, 217, 220, 222, 222, 223, 226, 228, 229, 231, 235, 237, 239, 240, 241, 246, 249, 251, 253, 256, 258, 261, 262, 263, 265, 267]
  | 2 => [268, 269, 272, 273, 276, 279, 282, 283, 285, 288, 289, 290, 292, 292, 293, 295, 296, 299, 303, 305, 306, 309, 311, 312, 315, 319, 320, 321, 323, 325, 329, 330, 330, 332, 334, 334, 334, 337, 338, 343, 345, 346, 348, 352, 353, 354, 355, 358, 360, 362, 363, 363, 363, 364, 366, 368, 370, 372, 372, 374, 376, 379, 380, 381]
  | 3 => [386, 392, 393, 398, 401, 403, 403, 404, 405, 407, 412, 413, 415, 418, 420, 421, 425, 428, 429, 430, 434, 436, 437, 440, 440, 441, 445, 445, 446, 449, 451, 453, 453, 455, 455, 455, 456, 460, 461, 461]
  | _ => []
def Sd4_4_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 6, 8, 8, 12, 13, 19, 22, 26, 28, 29, 34, 38, 39, 41, 44, 44, 46, 47, 47, 52, 52, 54, 59, 62, 64, 65, 67, 68, 68, 70, 71, 78, 80, 84, 85, 85, 86, 88, 91, 95, 97, 99, 103, 106, 110, 112, 112, 115, 116, 118, 118, 119, 122, 125, 127, 128, 130, 135, 138, 140, 141, 143]
  | 1 => [147, 150, 154, 155, 157, 157, 158, 159, 161, 165, 165, 165, 166, 167, 169, 169, 172, 172, 174, 178, 180, 180, 180, 183, 184, 189, 190, 192, 194, 196, 199, 200, 202, 203, 203, 206, 206, 210, 211, 214, 214, 216, 217, 219, 221, 222, 228, 230, 233, 234, 234, 236, 237, 241, 242, 242, 245, 245, 245, 249, 249, 251, 252, 255]
  | 2 => [255, 258, 258, 260, 262, 267, 269, 271, 277, 277, 278, 279, 282, 284, 284, 284, 286, 289, 289, 289, 289, 290, 296, 297, 297, 301, 304, 304, 306, 306, 306, 308, 311, 311, 313, 314, 317, 318, 320, 324, 324, 326, 326, 327, 330, 330, 331, 334, 338, 338, 341, 343, 345, 347, 348, 352, 353, 354, 354, 357, 361, 364, 366, 369]
  | 3 => [371, 374, 374, 376, 376, 379, 381, 384, 385, 387, 388, 389, 393, 395, 397, 399, 400, 402, 404, 408, 410, 415, 417, 420, 420, 421, 423, 424, 428, 433, 433, 433, 435, 437, 439, 440, 441, 443, 445, 448, 453, 457, 459, 461, 465, 467, 469, 471, 474, 476, 481, 482, 486]
  | _ => []
def Sd4_4_cbT_L8 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 5, 5, 6, 10, 12, 13, 16, 17, 19, 23, 26]
  | _ => []
def Sd4_4_cbT : Nat → Nat → List Nat
  | 4 => Sd4_4_cbT_L4
  | 5 => Sd4_4_cbT_L5
  | 6 => Sd4_4_cbT_L6
  | 7 => Sd4_4_cbT_L7
  | 8 => Sd4_4_cbT_L8
  | _ => fun _ => []
def Sd4_4_cbAt (s b : Nat) : Nat := (Sd4_4_cbT s (b / 64)).getD (b % 64) 0
def Sd4_4_cpAt (s i : Nat) : Nat := (Sd4_4_cpT s (i / 64)).getD (i % 64) 0
def Sd4_4_cvAt (k : Nat) : Nat :=
  let e := (Sd4_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd4_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_4 roots_d5_4 8 s ws hint
  | 1 => checkCutEntry dom_d12_4 roots_d12_4 8 s ws hint
  | 2 => checkCutEntry dom_d20_4 roots_d20_4 7 s ws hint
  | 3 => checkCutEntry dom_d6_4 roots_d6_4 7 s ws hint
  | 4 => checkCutEntry dom_d23_5 roots_d23_5 4 s ws hint
  | 5 => checkCutEntry dom_d100_68 roots_d100_68 5 s ws hint
  | 6 => checkCutEntry dom_d44_4 roots_d44_4 5 s ws hint
  | _ => false
def Sd4_4_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd4_4_cpAt s) (fun k => Sd4_4_checkCutByIdx s ws (Sd4_4_cvAt k)) (h1 / Sd4_4_CM s) 12
    (Sd4_4_cbAt s (h1 % Sd4_4_CM s)) (Sd4_4_cbAt s (h1 % Sd4_4_CM s + 1))
def Sd4_4_cutHit (s : Nat) (ws : List Nat) : Bool := Sd4_4_cutHitH s (hk 0 ws) ws
theorem Sd4_4_cutHitH_sound {u ys} (h : Sd4_4_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d4_4 Sd4_4_goalM u ys := by
  unfold Sd4_4_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd4_4_checkCutByIdx u ys (Sd4_4_cvAt k) = true := hk1
  unfold Sd4_4_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d20_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d100_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d44_4 _ hc
  · contradiction
theorem Sd4_4_cutHit_sound {u ys} (h : Sd4_4_cutHit u ys = true) : ¬ RunD dom_d4_4 Sd4_4_goalM u ys := Sd4_4_cutHitH_sound h
def Sd4_4_symsG : List (List (Nat × Nat)) := []
theorem Sd4_4_symsG_ok : Sd4_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_4 == dom_d4_4) && (applyMoves ms Sd4_4_goalM == Sd4_4_goalM)) = true := by decide +kernel
def Sd4_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14)]
set_option maxRecDepth 100000 in
def Sd4_4_xsG : List Nat := [(13889313184910721216 * 18446744073709551616 + 13889313184910721216), (17361376567555522560 * 18446744073709551616 + 17361376567555522560)]
def Sd4_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd4_4_symsG cz (hk 0 cz)
def Sd4_4_oriC (zs : List Nat) : List Nat := capply dom_d4_4 Sd4_4_goalM (csel (ckeys Sd4_4_xsG Sd4_4_goalM zs) Sd4_4_netG) zs
def Sd4_4_ori (zs : List Nat) : List Nat := Sd4_4_oriP (Sd4_4_oriC zs)
theorem Sd4_4_ori_ok {u ys} (h : RunD dom_d4_4 Sd4_4_goalM u ys) : RunD dom_d4_4 Sd4_4_goalM u (Sd4_4_ori ys) :=
  pickMin_runD 0 (Sd4_4_oriC ys) (capply_runD (csel (ckeys Sd4_4_xsG Sd4_4_goalM ys) Sd4_4_netG) ys h) Sd4_4_symsG (Sd4_4_oriC ys) (hk 0 (Sd4_4_oriC ys)) Sd4_4_symsG_ok (capply_runD (csel (ckeys Sd4_4_xsG Sd4_4_goalM ys) Sd4_4_netG) ys h)
def Sd4_4_Z (s : Nat) := bar dom_d4_4 Sd4_4_goalM Sd4_4_pairsG Sd4_4_r1sG Sd4_4_r2sG Sd4_4_mpG Sd4_4_SD Sd4_4_SS Sd4_4_NN Sd4_4_htAt Sd4_4_idxH Sd4_4_ori 0 Sd4_4_pool6G Sd4_4_cutHitH s
theorem Sd4_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 0 i = true := by omega
theorem Sd4_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 1 i = true := by omega
theorem Sd4_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 2 i = true := by omega
theorem Sd4_4_z3 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 3 i = true := by omega
theorem Sd4_4_z4 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_z5 : ∀ i, 0 ≤ i → i < 2 → Sd4_4_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd4_4_Z 5) 2 0 = true)
theorem Sd4_4_z6_0 : span (Sd4_4_Z 6) 4 0 = true := by decide +kernel
theorem Sd4_4_z6_1 : span (Sd4_4_Z 6) 4 4 = true := by decide +kernel
theorem Sd4_4_z6_2 : span (Sd4_4_Z 6) 4 8 = true := by decide +kernel
theorem Sd4_4_z6_3 : span (Sd4_4_Z 6) 4 12 = true := by decide +kernel
theorem Sd4_4_z6_4 : span (Sd4_4_Z 6) 4 16 = true := by decide +kernel
theorem Sd4_4_z6_5 : span (Sd4_4_Z 6) 4 20 = true := by decide +kernel
theorem Sd4_4_z6_6 : span (Sd4_4_Z 6) 4 24 = true := by decide +kernel
theorem Sd4_4_z6_7 : span (Sd4_4_Z 6) 4 28 = true := by decide +kernel
theorem Sd4_4_z6_8 : span (Sd4_4_Z 6) 4 32 = true := by decide +kernel
theorem Sd4_4_z6 : ∀ i, 0 ≤ i → i < 36 → Sd4_4_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 16 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok Sd4_4_z6_0 i (by omega) (by omega) else span_ok Sd4_4_z6_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok Sd4_4_z6_2 i (by omega) (by omega) else span_ok Sd4_4_z6_3 i (by omega) (by omega))) else (if h1 : i < 24 then (if h2 : i < 20 then span_ok Sd4_4_z6_4 i (by omega) (by omega) else span_ok Sd4_4_z6_5 i (by omega) (by omega)) else (if h2 : i < 28 then span_ok Sd4_4_z6_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd4_4_z6_7 i (by omega) (by omega) else span_ok Sd4_4_z6_8 i (by omega) (by omega)))))
theorem Sd4_4_z7_0 : span (Sd4_4_Z 7) 4 0 = true := by decide +kernel
theorem Sd4_4_z7_1 : span (Sd4_4_Z 7) 4 4 = true := by decide +kernel
theorem Sd4_4_z7_2 : span (Sd4_4_Z 7) 4 8 = true := by decide +kernel
theorem Sd4_4_z7_3 : span (Sd4_4_Z 7) 4 12 = true := by decide +kernel
theorem Sd4_4_z7_4 : span (Sd4_4_Z 7) 4 16 = true := by decide +kernel
theorem Sd4_4_z7_5 : span (Sd4_4_Z 7) 4 20 = true := by decide +kernel
theorem Sd4_4_z7_6 : span (Sd4_4_Z 7) 4 24 = true := by decide +kernel
theorem Sd4_4_z7_7 : span (Sd4_4_Z 7) 4 28 = true := by decide +kernel
theorem Sd4_4_z7_8 : span (Sd4_4_Z 7) 4 32 = true := by decide +kernel
theorem Sd4_4_z7_9 : span (Sd4_4_Z 7) 4 36 = true := by decide +kernel
theorem Sd4_4_z7_10 : span (Sd4_4_Z 7) 2 40 = true := by decide +kernel
theorem Sd4_4_z7 : ∀ i, 0 ≤ i → i < 42 → Sd4_4_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 20 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok Sd4_4_z7_0 i (by omega) (by omega) else span_ok Sd4_4_z7_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok Sd4_4_z7_2 i (by omega) (by omega) else (if h3 : i < 16 then span_ok Sd4_4_z7_3 i (by omega) (by omega) else span_ok Sd4_4_z7_4 i (by omega) (by omega)))) else (if h1 : i < 32 then (if h2 : i < 24 then span_ok Sd4_4_z7_5 i (by omega) (by omega) else (if h3 : i < 28 then span_ok Sd4_4_z7_6 i (by omega) (by omega) else span_ok Sd4_4_z7_7 i (by omega) (by omega))) else (if h2 : i < 36 then span_ok Sd4_4_z7_8 i (by omega) (by omega) else (if h3 : i < 40 then span_ok Sd4_4_z7_9 i (by omega) (by omega) else span_ok Sd4_4_z7_10 i (by omega) (by omega)))))
theorem Sd4_4_z8_0 : span (Sd4_4_Z 8) 4 0 = true := by decide +kernel
theorem Sd4_4_z8_1 : span (Sd4_4_Z 8) 4 4 = true := by decide +kernel
theorem Sd4_4_z8_2 : span (Sd4_4_Z 8) 3 8 = true := by decide +kernel
theorem Sd4_4_z8 : ∀ i, 0 ≤ i → i < 11 → Sd4_4_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd4_4_z8_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd4_4_z8_1 i (by omega) (by omega) else span_ok Sd4_4_z8_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_z9 : ∀ i, 0 ≤ i → i < 1 → Sd4_4_Z 9 i = true :=
  span_ok (by decide +kernel : span (Sd4_4_Z 9) 1 0 = true)
theorem Sd4_4_checked (s : Nat) (hs : s ≤ 9) : ∀ i < Sd4_4_NN s, Sd4_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd4_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z8 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z9 i (Nat.zero_le i) hi
def Sd4_4_RootG (s : Nat) : Bool :=
  scr dom_d4_4 Sd4_4_goalM s Sd4_4_pool6G Sd4_4_xsM || Sd4_4_cutHit s (Sd4_4_ori Sd4_4_xsM) || found Sd4_4_SS Sd4_4_NN Sd4_4_idx s (Sd4_4_ori Sd4_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_rootChecked : span Sd4_4_RootG 5 5 = true := by decide +kernel
theorem Sd4_4_proper_failG : ∀ zs ∈ Sd4_4_xsM.sublists, zs ≠ Sd4_4_xsM → unorientedCov Sd4_4_pairsG zs = false := by decide +kernel
theorem Sd4_4_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_d4_4 Sd4_4_goalM s Sd4_4_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd4_4_rootChecked s hmin (by omega)
  unfold Sd4_4_RootG at hr
  rw [scr_no Sd4_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd4_4_cutHit_sound hcut (Sd4_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd4_4_SD_eq (by decide +kernel) Sd4_4_ori_ok Sd4_4_cutHitH_sound Sd4_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd4_4_ori_ok h))
theorem Sd4_4_noCircuit : Lower dom_d4_4 roots_d4_4 goalT 10 :=
  noCircuit_gen (cap := 9) (pairs := Sd4_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd4_4_proper_failG Sd4_4_noRunFull
theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 10 := Sd4_4_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((17361641481138401520 * 18446744073709551616 + 17361641481138401520), 34, 38)] (by decide +kernel) (by decide +kernel) low_d4_4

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_113346__k11_aux

theorem PEqualNP.Outside.V_meta_113346__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917909381704644607132827648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917909381704644607132827648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113346__k11_aux.upper, PEqualNP.Outside.V_meta_113346__k11_aux.lower⟩
