import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_114070__k11_aux

def tabT : ℕ := 0xfffffff0fffff8f0 * 2 ^ 64 + 0xffccfc0000000000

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

def dom_d15_9 : Nat := (144117387132666368 * 18446744073709551616 + 144117387132666368)
set_option maxRecDepth 100000 in
def roots_d15_9 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_9_pairsG : List (Nat × Nat) := [(25, 57), (25, 89), (41, 57), (41, 105), (73, 89), (73, 105)]
set_option maxRecDepth 100000 in
def Sd15_9_r1sG : List Nat := [25, 25, 41, 41, 73, 73]
set_option maxRecDepth 100000 in
def Sd15_9_r2sG : List Nat := [57, 89, 57, 105, 89, 105]
def Sd15_9_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_9_pool6G : List Nat := []
def Sd15_9_xsM : List Nat := roots_d15_9.map (· &&& dom_d15_9)
def Sd15_9_goalM : Nat := goalT &&& dom_d15_9
def Sd15_9_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_9_dictT : Nat → List Nat
  | 0 => [(144115188109410304 * 18446744073709551616 + 144115188109410304), (144117387099111424 * 18446744073709551616 + 144117387099111424), (144117387132666368 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_9_wireAt (i : Nat) : Nat := (Sd15_9_dictT (i / 64)).getD (i % 64) 0
def Sd15_9_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_9_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_9_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_9_stT_L2
  | 3 => Sd15_9_stT_L3
  | _ => fun _ => []
def Sd15_9_SS (s j : Nat) : List Nat := ((Sd15_9_stT s (j / 64)).getD (j % 64) []).map Sd15_9_wireAt
def Sd15_9_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_9_SS s j).map (fun w => (w, projBit Sd15_9_r1sG w, projBit Sd15_9_r2sG w))
theorem Sd15_9_SD_eq (s j : Nat) :
    Sd15_9_SD s j = (Sd15_9_SS s j).map (fun w => (w, projBit Sd15_9_r1sG w, projBit Sd15_9_r2sG w)) := rfl
def Sd15_9_htAt (s i : Nat) : Nat := hk 0 (Sd15_9_SS s i)
def Sd15_9_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_9_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_9_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_9_btT : Nat → Nat → List Nat
  | 2 => Sd15_9_btT_L2
  | 3 => Sd15_9_btT_L3
  | _ => fun _ => []
def Sd15_9_btAt (s b : Nat) : Nat := (Sd15_9_btT s (b / 64)).getD (b % 64) 0
def Sd15_9_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_9_htAt s) (Sd15_9_NN s) h1 4 (Sd15_9_btAt s (h1 % Sd15_9_BM s))
def Sd15_9_idx (s : Nat) (zs : List Nat) : Nat := Sd15_9_idxH s (hk 0 zs)
def Sd15_9_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_9_CM : Nat → Nat
  | _ => 1
def Sd15_9_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_9_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_9_cbAt (s b : Nat) : Nat := (Sd15_9_cbT s (b / 64)).getD (b % 64) 0
def Sd15_9_cpAt (s i : Nat) : Nat := (Sd15_9_cpT s (i / 64)).getD (i % 64) 0
def Sd15_9_cvAt (k : Nat) : Nat :=
  let e := (Sd15_9_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_9_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_9_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_9_cpAt s) (fun k => Sd15_9_checkCutByIdx s ws (Sd15_9_cvAt k)) (h1 / Sd15_9_CM s) 12
    (Sd15_9_cbAt s (h1 % Sd15_9_CM s)) (Sd15_9_cbAt s (h1 % Sd15_9_CM s + 1))
def Sd15_9_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_9_cutHitH s (hk 0 ws) ws
theorem Sd15_9_cutHitH_sound {u ys} (h : Sd15_9_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_9 Sd15_9_goalM u ys := by
  unfold Sd15_9_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_9_checkCutByIdx u ys (Sd15_9_cvAt k) = true := hk1
  unfold Sd15_9_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_9_cutHit_sound {u ys} (h : Sd15_9_cutHit u ys = true) : ¬ RunD dom_d15_9 Sd15_9_goalM u ys := Sd15_9_cutHitH_sound h
def Sd15_9_symsG : List (List (Nat × Nat)) := []
theorem Sd15_9_symsG_ok : Sd15_9_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_9 == dom_d15_9) && (applyMoves ms Sd15_9_goalM == Sd15_9_goalM)) = true := by decide +kernel
def Sd15_9_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_9_xsG : List Nat := [(144115188109410304 * 18446744073709551616 + 144115188109410304), (144117387099111424 * 18446744073709551616 + 144117387099111424), (144117387132666368 * 18446744073709551616 + 0)]
def Sd15_9_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_9_symsG cz (hk 0 cz)
def Sd15_9_oriC (zs : List Nat) : List Nat := capply dom_d15_9 Sd15_9_goalM (csel (ckeys Sd15_9_xsG Sd15_9_goalM zs) Sd15_9_netG) zs
def Sd15_9_ori (zs : List Nat) : List Nat := Sd15_9_oriP (Sd15_9_oriC zs)
theorem Sd15_9_ori_ok {u ys} (h : RunD dom_d15_9 Sd15_9_goalM u ys) : RunD dom_d15_9 Sd15_9_goalM u (Sd15_9_ori ys) :=
  pickMin_runD 0 (Sd15_9_oriC ys) (capply_runD (csel (ckeys Sd15_9_xsG Sd15_9_goalM ys) Sd15_9_netG) ys h) Sd15_9_symsG (Sd15_9_oriC ys) (hk 0 (Sd15_9_oriC ys)) Sd15_9_symsG_ok (capply_runD (csel (ckeys Sd15_9_xsG Sd15_9_goalM ys) Sd15_9_netG) ys h)
def Sd15_9_Z (s : Nat) := bar dom_d15_9 Sd15_9_goalM Sd15_9_pairsG Sd15_9_r1sG Sd15_9_r2sG Sd15_9_mpG Sd15_9_SD Sd15_9_SS Sd15_9_NN Sd15_9_htAt Sd15_9_idxH Sd15_9_ori 0 Sd15_9_pool6G Sd15_9_cutHitH s
theorem Sd15_9_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_9_Z 0 i = true := by omega
theorem Sd15_9_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_9_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_9_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_9_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_9_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_9_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_9_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_9_Z 3) 1 0 = true)
theorem Sd15_9_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_9_NN s, Sd15_9_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_9_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_9_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_9_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_9_z3 i (Nat.zero_le i) hi
def Sd15_9_RootG (s : Nat) : Bool :=
  scr dom_d15_9 Sd15_9_goalM s Sd15_9_pool6G Sd15_9_xsM || Sd15_9_cutHit s (Sd15_9_ori Sd15_9_xsM) || found Sd15_9_SS Sd15_9_NN Sd15_9_idx s (Sd15_9_ori Sd15_9_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_9_rootChecked : span Sd15_9_RootG 2 2 = true := by decide +kernel
theorem Sd15_9_proper_failG : ∀ zs ∈ Sd15_9_xsM.sublists, zs ≠ Sd15_9_xsM → unorientedCov Sd15_9_pairsG zs = false := by decide +kernel
theorem Sd15_9_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_9 Sd15_9_goalM s Sd15_9_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_9_rootChecked s hmin (by omega)
  unfold Sd15_9_RootG at hr
  rw [scr_no Sd15_9_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_9_cutHit_sound hcut (Sd15_9_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_9_SD_eq (by decide +kernel) Sd15_9_ori_ok Sd15_9_cutHitH_sound Sd15_9_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_9_ori_ok h))
theorem Sd15_9_noCircuit : Lower dom_d15_9 roots_d15_9 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_9_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_9_proper_failG Sd15_9_noRunFull
theorem low_d15_9 : Lower dom_d15_9 roots_d15_9 goalT 4 := Sd15_9_noCircuit

def dom_d7_1 : Nat := (144680345676153346 * 18446744073709551616 + 144680345676153346)
set_option maxRecDepth 100000 in
def roots_d7_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_1 : Lower dom_d7_1 roots_d7_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((144117387132666368 * 18446744073709551616 + 144117387132666368), 49, 57)] (by decide +kernel) (by decide +kernel) low_d15_9

def dom_d39_33 : Nat := (144680345642467328 * 18446744073709551616 + 144680345642467328)
set_option maxRecDepth 100000 in
def roots_d39_33 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_33 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d39_33 : Lower dom_d15_9 roots_d15_9 (applyMoves isoMv_d39_33 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_9
theorem low_d39_33 : Lower dom_d39_33 roots_d39_33 goalT 4 :=
  lower_iso isoMv_d39_33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_33

def dom_d37_33 : Nat := (723401728212336640 * 18446744073709551616 + 723401728212336640)
set_option maxRecDepth 100000 in
def roots_d37_33 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_33 : Lower dom_d37_33 roots_d37_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578721382569869312 * 18446744073709551616 + 578721382569869312), 41, 43)] (by decide +kernel) (by decide +kernel) low_d39_33

def dom_d29_9 : Nat := (10995116280320 * 18446744073709551616 + 10995116280320)
set_option maxRecDepth 100000 in
def roots_d29_9 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d29_9 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d29_9 : Lower dom_d15_9 roots_d15_9 (applyMoves isoMv_d29_9 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_9
theorem low_d29_9 : Lower dom_d29_9 roots_d29_9 goalT 4 :=
  lower_iso isoMv_d29_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d29_9

def dom_d21_1 : Nat := (11038065953290 * 18446744073709551616 + 11038065953290)
set_option maxRecDepth 100000 in
def roots_d21_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_1 : Lower dom_d21_1 roots_d21_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((10995116280320 * 18446744073709551616 + 10995116280320), 35, 43)] (by decide +kernel) (by decide +kernel) low_d29_9

def dom_d101_33 : Nat := 723401728212336640
set_option maxRecDepth 100000 in
def roots_d101_33 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def isoMv_d101_33 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), (14757395258967641292, 62), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d101_33 : Lower dom_d15_9 roots_d15_9 (applyMoves isoMv_d101_33 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_9
theorem low_d101_33 : Lower dom_d101_33 roots_d101_33 goalT 4 :=
  lower_iso isoMv_d101_33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d101_33

def dom_d69_1 : Nat := 723401728380766730
set_option maxRecDepth 100000 in
def roots_d69_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_1 : Lower dom_d69_1 roots_d69_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(723401728212336640, 11, 43)] (by decide +kernel) (by decide +kernel) low_d101_33

def dom_d13_9 : Nat := (720586935663331840 * 18446744073709551616 + 720586935663331840)
set_option maxRecDepth 100000 in
def roots_d13_9 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_9 : Lower dom_d13_9 roots_d13_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((576469548530665472 * 18446744073709551616 + 576469548530665472), 41, 43)] (by decide +kernel) (by decide +kernel) low_d15_9

def dom_d5_1 : Nat := (723401728380766730 * 18446744073709551616 + 723401728380766730)
set_option maxRecDepth 100000 in
def roots_d5_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_1_pairsG : List (Nat × Nat) := [(11, 43), (11, 75), (17, 81), (19, 51), (19, 83), (25, 57), (25, 89), (27, 59), (27, 91), (35, 43), (35, 51), (41, 43), (41, 57), (41, 105), (49, 51), (49, 57), (49, 113), (65, 81), (67, 75), (67, 83), (73, 75), (73, 89), (73, 105), (97, 105), (97, 113), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd5_1_r1sG : List Nat := [11, 11, 17, 19, 19, 25, 25, 27, 27, 35, 35, 41, 41, 41, 49, 49, 49, 65, 67, 67, 73, 73, 73, 97, 97, 99, 99]
set_option maxRecDepth 100000 in
def Sd5_1_r2sG : List Nat := [43, 75, 81, 51, 83, 57, 89, 59, 91, 43, 51, 43, 57, 105, 51, 57, 113, 81, 75, 83, 75, 89, 105, 105, 113, 107, 115]
def Sd5_1_mpG : Nat := 2 ^ 27 - 1
set_option maxRecDepth 100000 in
def Sd5_1_pool6G : List Nat := []
def Sd5_1_xsM : List Nat := roots_d5_1.map (· &&& dom_d5_1)
def Sd5_1_goalM : Nat := goalT &&& dom_d5_1
def Sd5_1_NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 7
  | 7 => 1
  | _ => 0
def Sd5_1_dictT : Nat → List Nat
  | 0 => [(578721382704613384 * 18446744073709551616 + 578721382704613384), (720586935663331840 * 18446744073709551616 + 720584736640075776), (723390690314813440 * 18446744073709551616 + 723390690314813440), (723401728212336640 * 18446744073709551616 + 723401728212336640), (723401728380766730 * 18446744073709551616 + 0), (720586935663331840 * 18446744073709551616 + 720586935663331840), (723399520767576072 * 18446744073709551616 + 723399520767576072), (723401728380766730 * 18446744073709551616 + 578721382704613384), 723401728380766730, (11038065953290 * 18446744073709551616 + 11038065953290), (2207613190658 * 18446744073709551616 + 2207613190658), (2814792717434890 * 18446744073709551616 + 2814792717434890), (168430090 * 18446744073709551616 + 168430090), (723401728380766730 * 18446744073709551616 + 723399520767576072), (144680345676153346 * 18446744073709551616 + 144680345676153346), 11038065953290, (2814792885209610 * 18446744073709551616 + 2814792885209610), (723401728380766730 * 18446744073709551616 + 723390690314813440), (720586935495557120 * 18446744073709551616 + 720586935495557120)]
  | _ => []
def Sd5_1_wireAt (i : Nat) : Nat := (Sd5_1_dictT (i / 64)).getD (i % 64) 0
def Sd5_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd5_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 2, 6, 3, 4, 7], [8, 9, 0, 5, 3], [10, 0, 5, 2, 3, 4], [8, 11, 0, 2, 3], [12, 11, 0, 2, 4], [0, 5, 2, 3, 4, 13], [8, 14, 5, 2, 3], [15, 0, 5, 2, 3, 4], [16, 0, 5, 2, 3, 4]]
  | _ => []
def Sd5_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[12, 0, 5, 2, 4], [0, 5, 2, 3, 4, 17], [0, 5, 2, 6, 3, 4], [8, 0, 5, 2, 3], [0, 18, 5, 2, 3, 4], [14, 5, 2, 3, 4], [0, 5, 2, 3, 4]]
  | _ => []
def Sd5_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 5, 2, 3, 4]]
  | _ => []
def Sd5_1_stT : Nat → Nat → List (List Nat)
  | 4 => Sd5_1_stT_L4
  | 5 => Sd5_1_stT_L5
  | 6 => Sd5_1_stT_L6
  | 7 => Sd5_1_stT_L7
  | _ => fun _ => []
def Sd5_1_SS (s j : Nat) : List Nat := ((Sd5_1_stT s (j / 64)).getD (j % 64) []).map Sd5_1_wireAt
def Sd5_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd5_1_SS s j).map (fun w => (w, projBit Sd5_1_r1sG w, projBit Sd5_1_r2sG w))
theorem Sd5_1_SD_eq (s j : Nat) :
    Sd5_1_SD s j = (Sd5_1_SS s j).map (fun w => (w, projBit Sd5_1_r1sG w, projBit Sd5_1_r2sG w)) := rfl
def Sd5_1_htAt (s i : Nat) : Nat := hk 0 (Sd5_1_SS s i)
def Sd5_1_BM : Nat → Nat
  | 4 => 2
  | 5 => 14
  | 6 => 11
  | 7 => 2
  | _ => 1
def Sd5_1_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_1_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 3, 3, 5, 6, 7, 8, 8, 8, 8]
  | _ => []
def Sd5_1_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3, 3, 4, 5, 6, 6, 7]
  | _ => []
def Sd5_1_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_1_btT : Nat → Nat → List Nat
  | 4 => Sd5_1_btT_L4
  | 5 => Sd5_1_btT_L5
  | 6 => Sd5_1_btT_L6
  | 7 => Sd5_1_btT_L7
  | _ => fun _ => []
def Sd5_1_btAt (s b : Nat) : Nat := (Sd5_1_btT s (b / 64)).getD (b % 64) 0
def Sd5_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_1_htAt s) (Sd5_1_NN s) h1 4 (Sd5_1_btAt s (h1 % Sd5_1_BM s))
def Sd5_1_idx (s : Nat) (zs : List Nat) : Nat := Sd5_1_idxH s (hk 0 zs)
def Sd5_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (3, 0), (0, 0), (1, 0), (266500, 0), (5, 0), (4, 0), (790785, 0), (6, 0), (803075, 0), (7, 0), (33024, 0)]
  | _ => []
def Sd5_1_CM : Nat → Nat
  | 4 => 2
  | 5 => 24
  | 6 => 7
  | _ => 1
def Sd5_1_cpT_L4 : Nat → List Nat
  | 0 => [24632711512064, 83573507555329, 112466921783298]
  | _ => []
def Sd5_1_cpT_L5 : Nat → List Nat
  | 0 => [32524206082, 1907338117120, 6191246934018, 10442969186307, 305032069123, 2704237461506, 846280720386, 1318264111109, 2284498649091, 2420574846982, 7012468326403, 3145619406854, 3703009247232, 6214224969734, 8991934906371, 1819793883137, 3436858507272, 5129098297349, 9112371068938, 4628920008714, 8496238034945, 9372243460098, 11218185093125, 518072041474, 5509406851074, 871387103236, 3880421752834, 3985320443913, 5009228562433, 9766384893954, 2887390855174, 4051449741312, 6442346020874, 278040215553, 216923570179, 2262104539136, 4764433514498, 777459138561, 7699457703936, 3876788436994, 7810686124043, 2926800011264, 6758578257922, 8325875826691, 3309457047559, 7569602904066]
  | _ => []
def Sd5_1_cpT_L6 : Nat → List Nat
  | 0 => [13291846238211, 28545860173827, 7832566824963, 23172268490754, 111511535618, 6539444944896, 13890684911616, 953280823297, 743738048515, 6239293341702, 29129959014401, 25952924401666]
  | _ => []
def Sd5_1_cpT : Nat → Nat → List Nat
  | 4 => Sd5_1_cpT_L4
  | 5 => Sd5_1_cpT_L5
  | 6 => Sd5_1_cpT_L6
  | _ => fun _ => []
def Sd5_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3]
  | _ => []
def Sd5_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 4, 6, 8, 11, 13, 15, 19, 23, 25, 30, 33, 34, 34, 35, 37, 39, 41, 41, 41, 44, 45, 46]
  | _ => []
def Sd5_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 7, 8, 11, 12]
  | _ => []
def Sd5_1_cbT : Nat → Nat → List Nat
  | 4 => Sd5_1_cbT_L4
  | 5 => Sd5_1_cbT_L5
  | 6 => Sd5_1_cbT_L6
  | _ => fun _ => []
def Sd5_1_cbAt (s b : Nat) : Nat := (Sd5_1_cbT s (b / 64)).getD (b % 64) 0
def Sd5_1_cpAt (s i : Nat) : Nat := (Sd5_1_cpT s (i / 64)).getD (i % 64) 0
def Sd5_1_cvAt (k : Nat) : Nat :=
  let e := (Sd5_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd5_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_1 roots_d7_1 5 s ws hint
  | 1 => checkCutEntry dom_d37_33 roots_d37_33 5 s ws hint
  | 2 => checkCutEntry dom_d21_1 roots_d21_1 5 s ws hint
  | 3 => checkCutEntry dom_d69_1 roots_d69_1 5 s ws hint
  | 4 => checkCutEntry dom_d13_9 roots_d13_9 5 s ws hint
  | 5 => checkCutEntry dom_d39_33 roots_d39_33 4 s ws hint
  | 6 => checkCutEntry dom_d15_9 roots_d15_9 4 s ws hint
  | 7 => checkCutEntry dom_d101_33 roots_d101_33 4 s ws hint
  | _ => false
def Sd5_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd5_1_cpAt s) (fun k => Sd5_1_checkCutByIdx s ws (Sd5_1_cvAt k)) (h1 / Sd5_1_CM s) 12
    (Sd5_1_cbAt s (h1 % Sd5_1_CM s)) (Sd5_1_cbAt s (h1 % Sd5_1_CM s + 1))
def Sd5_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd5_1_cutHitH s (hk 0 ws) ws
theorem Sd5_1_cutHitH_sound {u ys} (h : Sd5_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d5_1 Sd5_1_goalM u ys := by
  unfold Sd5_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd5_1_checkCutByIdx u ys (Sd5_1_cvAt k) = true := hk1
  unfold Sd5_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d101_33 _ hc
  · contradiction
theorem Sd5_1_cutHit_sound {u ys} (h : Sd5_1_cutHit u ys = true) : ¬ RunD dom_d5_1 Sd5_1_goalM u ys := Sd5_1_cutHitH_sound h
def Sd5_1_symsG : List (List (Nat × Nat)) := [[((4278255360 * 18446744073709551616 + 4278255360), 24), (18446462603027742720, 48)]]
theorem Sd5_1_symsG_ok : Sd5_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_1 == dom_d5_1) && (applyMoves ms Sd5_1_goalM == Sd5_1_goalM)) = true := by decide +kernel
def Sd5_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd5_1_xsG : List Nat := []
def Sd5_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_1_symsG cz (hk 0 cz)
def Sd5_1_oriC (zs : List Nat) : List Nat := capply dom_d5_1 Sd5_1_goalM (csel (ckeys Sd5_1_xsG Sd5_1_goalM zs) Sd5_1_netG) zs
def Sd5_1_ori (zs : List Nat) : List Nat := Sd5_1_oriP (Sd5_1_oriC zs)
theorem Sd5_1_ori_ok {u ys} (h : RunD dom_d5_1 Sd5_1_goalM u ys) : RunD dom_d5_1 Sd5_1_goalM u (Sd5_1_ori ys) :=
  pickMin_runD 0 (Sd5_1_oriC ys) (capply_runD (csel (ckeys Sd5_1_xsG Sd5_1_goalM ys) Sd5_1_netG) ys h) Sd5_1_symsG (Sd5_1_oriC ys) (hk 0 (Sd5_1_oriC ys)) Sd5_1_symsG_ok (capply_runD (csel (ckeys Sd5_1_xsG Sd5_1_goalM ys) Sd5_1_netG) ys h)
def Sd5_1_Z (s : Nat) := bar dom_d5_1 Sd5_1_goalM Sd5_1_pairsG Sd5_1_r1sG Sd5_1_r2sG Sd5_1_mpG Sd5_1_SD Sd5_1_SS Sd5_1_NN Sd5_1_htAt Sd5_1_idxH Sd5_1_ori 0 Sd5_1_pool6G Sd5_1_cutHitH s
theorem Sd5_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 0 i = true := by omega
theorem Sd5_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 1 i = true := by omega
theorem Sd5_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 2 i = true := by omega
theorem Sd5_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_1_z4 : ∀ i, 0 ≤ i → i < 1 → Sd5_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd5_1_Z 4) 1 0 = true)
theorem Sd5_1_z5_0 : span (Sd5_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_1_z5_1 : span (Sd5_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd5_1_z5_2 : span (Sd5_1_Z 5) 1 8 = true := by decide +kernel
theorem Sd5_1_z5 : ∀ i, 0 ≤ i → i < 9 → Sd5_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_1_z5_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd5_1_z5_1 i (by omega) (by omega) else span_ok Sd5_1_z5_2 i (by omega) (by omega)))
theorem Sd5_1_z6_0 : span (Sd5_1_Z 6) 4 0 = true := by decide +kernel
theorem Sd5_1_z6_1 : span (Sd5_1_Z 6) 3 4 = true := by decide +kernel
theorem Sd5_1_z6 : ∀ i, 0 ≤ i → i < 7 → Sd5_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_1_z6_0 i (by omega) (by omega) else span_ok Sd5_1_z6_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_1_z7 : ∀ i, 0 ≤ i → i < 1 → Sd5_1_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd5_1_Z 7) 1 0 = true)
theorem Sd5_1_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd5_1_NN s, Sd5_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd5_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z7 i (Nat.zero_le i) hi
def Sd5_1_RootG (s : Nat) : Bool :=
  scr dom_d5_1 Sd5_1_goalM s Sd5_1_pool6G Sd5_1_xsM || Sd5_1_cutHit s (Sd5_1_ori Sd5_1_xsM) || found Sd5_1_SS Sd5_1_NN Sd5_1_idx s (Sd5_1_ori Sd5_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_1_rootChecked : span Sd5_1_RootG 4 4 = true := by decide +kernel
theorem Sd5_1_proper_failG : ∀ zs ∈ Sd5_1_xsM.sublists, zs ≠ Sd5_1_xsM → unorientedCov Sd5_1_pairsG zs = false := by decide +kernel
theorem Sd5_1_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d5_1 Sd5_1_goalM s Sd5_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd5_1_rootChecked s hmin (by omega)
  unfold Sd5_1_RootG at hr
  rw [scr_no Sd5_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd5_1_cutHit_sound hcut (Sd5_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd5_1_SD_eq (by decide +kernel) Sd5_1_ori_ok Sd5_1_cutHitH_sound Sd5_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd5_1_ori_ok h))
theorem Sd5_1_noCircuit : Lower dom_d5_1 roots_d5_1 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd5_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd5_1_proper_failG Sd5_1_noRunFull
theorem low_d5_1 : Lower dom_d5_1 roots_d5_1 goalT 8 := Sd5_1_noCircuit

def dom_d27_9 : Nat := (37383395353088 * 18446744073709551616 + 37383395353088)
set_option maxRecDepth 100000 in
def roots_d27_9 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d27_9 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d27_9 : Lower dom_d15_9 roots_d15_9 (applyMoves isoMv_d27_9 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_9
theorem low_d27_9 : Lower dom_d27_9 roots_d27_9 goalT 4 :=
  lower_iso isoMv_d27_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d27_9

def dom_d19_1 : Nat := (37529424241186 * 18446744073709551616 + 37529424241186)
set_option maxRecDepth 100000 in
def roots_d19_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_1 : Lower dom_d19_1 roots_d19_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((37383395353088 * 18446744073709551616 + 37383395353088), 37, 45)] (by decide +kernel) (by decide +kernel) low_d27_9

def dom_d25_9 : Nat := (186916976765440 * 18446744073709551616 + 186916976765440)
set_option maxRecDepth 100000 in
def roots_d25_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_9 : Lower dom_d25_9 roots_d25_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((149533581412352 * 18446744073709551616 + 149533581412352), 41, 43)] (by decide +kernel) (by decide +kernel) low_d27_9

def dom_d51_33 : Nat := (37529424232448 * 18446744073709551616 + 37529424232448)
set_option maxRecDepth 100000 in
def roots_d51_33 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_33 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d51_33 : Lower dom_d15_9 roots_d15_9 (applyMoves isoMv_d51_33 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_9
theorem low_d51_33 : Lower dom_d51_33 roots_d51_33 goalT 4 :=
  lower_iso isoMv_d51_33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_33

def dom_d49_33 : Nat := (187647121162240 * 18446744073709551616 + 187647121162240)
set_option maxRecDepth 100000 in
def roots_d49_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_33 : Lower dom_d49_33 roots_d49_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((150117696929792 * 18446744073709551616 + 150117696929792), 41, 43)] (by decide +kernel) (by decide +kernel) low_d51_33

def dom_d17_1 : Nat := (187647121205930 * 18446744073709551616 + 187647121205930)
set_option maxRecDepth 100000 in
def roots_d17_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_1_pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (11, 43), (11, 75), (13, 45), (13, 77), (15, 47), (15, 79), (35, 43), (37, 45), (37, 101), (39, 47), (39, 103), (41, 43), (41, 45), (41, 105), (65, 69), (67, 71), (67, 75), (73, 75), (73, 77), (73, 105), (97, 101), (97, 105), (99, 103), (99, 107)]
set_option maxRecDepth 100000 in
def Sd17_1_r1sG : List Nat := [5, 7, 11, 11, 13, 13, 15, 15, 35, 37, 37, 39, 39, 41, 41, 41, 65, 67, 67, 73, 73, 73, 97, 97, 99, 99]
set_option maxRecDepth 100000 in
def Sd17_1_r2sG : List Nat := [69, 71, 43, 75, 45, 77, 47, 79, 43, 45, 101, 47, 103, 43, 45, 105, 69, 71, 75, 75, 77, 105, 101, 105, 103, 107]
def Sd17_1_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd17_1_pool6G : List Nat := []
def Sd17_1_xsM : List Nat := roots_d17_1.map (· &&& dom_d17_1)
def Sd17_1_goalM : Nat := goalT &&& dom_d17_1
def Sd17_1_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd17_1_dictT : Nat → List Nat
  | 0 => [187647121205930, (150117696964744 * 18446744073709551616 + 150117696964744), (176609055252640 * 18446744073709551616 + 176609055252640), (186916976765440 * 18446744073709551616 + 186916976765440), (187647121162240 * 18446744073709551616 + 187647121162240), (187647121205930 * 18446744073709551616 + 0)]
  | _ => []
def Sd17_1_wireAt (i : Nat) : Nat := (Sd17_1_dictT (i / 64)).getD (i % 64) 0
def Sd17_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd17_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd17_1_stT : Nat → Nat → List (List Nat)
  | 5 => Sd17_1_stT_L5
  | 6 => Sd17_1_stT_L6
  | _ => fun _ => []
def Sd17_1_SS (s j : Nat) : List Nat := ((Sd17_1_stT s (j / 64)).getD (j % 64) []).map Sd17_1_wireAt
def Sd17_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_1_SS s j).map (fun w => (w, projBit Sd17_1_r1sG w, projBit Sd17_1_r2sG w))
theorem Sd17_1_SD_eq (s j : Nat) :
    Sd17_1_SD s j = (Sd17_1_SS s j).map (fun w => (w, projBit Sd17_1_r1sG w, projBit Sd17_1_r2sG w)) := rfl
def Sd17_1_htAt (s i : Nat) : Nat := hk 0 (Sd17_1_SS s i)
def Sd17_1_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd17_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 2]
  | _ => []
def Sd17_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_1_btT : Nat → Nat → List Nat
  | 5 => Sd17_1_btT_L5
  | 6 => Sd17_1_btT_L6
  | _ => fun _ => []
def Sd17_1_btAt (s b : Nat) : Nat := (Sd17_1_btT s (b / 64)).getD (b % 64) 0
def Sd17_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_1_htAt s) (Sd17_1_NN s) h1 4 (Sd17_1_btAt s (h1 % Sd17_1_BM s))
def Sd17_1_idx (s : Nat) (zs : List Nat) : Nat := Sd17_1_idxH s (hk 0 zs)
def Sd17_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | _ => []
def Sd17_1_CM : Nat → Nat
  | 4 => 1
  | 5 => 17
  | _ => 1
def Sd17_1_cpT_L4 : Nat → List Nat
  | 0 => [57963447386112]
  | _ => []
def Sd17_1_cpT_L5 : Nat → List Nat
  | 0 => [3209399697409, 5527522902018, 13139197100035, 15670650732545, 15963548811264, 5403821604864, 2668068536321, 10775117627395, 3409614536704, 3749737070594, 1673554362368, 2424613961728, 4391998849026, 15625943646210, 15488911409155, 9769831497730, 15491759210496, 15579425275905, 10166230777857, 13711125577731, 16126757896194, 7342608744448, 16147506331649, 11652809752577, 11851074174976, 12403869351936, 3153491918848, 10424675467265, 10518732603394, 16368600809473, 1878681583616, 2629741182976]
  | _ => []
def Sd17_1_cpT : Nat → Nat → List Nat
  | 4 => Sd17_1_cpT_L4
  | 5 => Sd17_1_cpT_L5
  | _ => fun _ => []
def Sd17_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 5, 5, 6, 8, 10, 14, 15, 16, 16, 18, 21, 23, 26, 26, 26, 30, 32]
  | _ => []
def Sd17_1_cbT : Nat → Nat → List Nat
  | 4 => Sd17_1_cbT_L4
  | 5 => Sd17_1_cbT_L5
  | _ => fun _ => []
def Sd17_1_cbAt (s b : Nat) : Nat := (Sd17_1_cbT s (b / 64)).getD (b % 64) 0
def Sd17_1_cpAt (s i : Nat) : Nat := (Sd17_1_cpT s (i / 64)).getD (i % 64) 0
def Sd17_1_cvAt (k : Nat) : Nat :=
  let e := (Sd17_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_1 roots_d19_1 5 s ws hint
  | 1 => checkCutEntry dom_d21_1 roots_d21_1 5 s ws hint
  | 2 => checkCutEntry dom_d25_9 roots_d25_9 5 s ws hint
  | 3 => checkCutEntry dom_d49_33 roots_d49_33 5 s ws hint
  | _ => false
def Sd17_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd17_1_cpAt s) (fun k => Sd17_1_checkCutByIdx s ws (Sd17_1_cvAt k)) (h1 / Sd17_1_CM s) 12
    (Sd17_1_cbAt s (h1 % Sd17_1_CM s)) (Sd17_1_cbAt s (h1 % Sd17_1_CM s + 1))
def Sd17_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd17_1_cutHitH s (hk 0 ws) ws
theorem Sd17_1_cutHitH_sound {u ys} (h : Sd17_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d17_1 Sd17_1_goalM u ys := by
  unfold Sd17_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd17_1_checkCutByIdx u ys (Sd17_1_cvAt k) = true := hk1
  unfold Sd17_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_33 _ hc
  · contradiction
theorem Sd17_1_cutHit_sound {u ys} (h : Sd17_1_cutHit u ys = true) : ¬ RunD dom_d17_1 Sd17_1_goalM u ys := Sd17_1_cutHitH_sound h
def Sd17_1_symsG : List (List (Nat × Nat)) := []
theorem Sd17_1_symsG_ok : Sd17_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_1 == dom_d17_1) && (applyMoves ms Sd17_1_goalM == Sd17_1_goalM)) = true := by decide +kernel
def Sd17_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd17_1_xsG : List Nat := []
def Sd17_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_1_symsG cz (hk 0 cz)
def Sd17_1_oriC (zs : List Nat) : List Nat := capply dom_d17_1 Sd17_1_goalM (csel (ckeys Sd17_1_xsG Sd17_1_goalM zs) Sd17_1_netG) zs
def Sd17_1_ori (zs : List Nat) : List Nat := Sd17_1_oriP (Sd17_1_oriC zs)
theorem Sd17_1_ori_ok {u ys} (h : RunD dom_d17_1 Sd17_1_goalM u ys) : RunD dom_d17_1 Sd17_1_goalM u (Sd17_1_ori ys) :=
  pickMin_runD 0 (Sd17_1_oriC ys) (capply_runD (csel (ckeys Sd17_1_xsG Sd17_1_goalM ys) Sd17_1_netG) ys h) Sd17_1_symsG (Sd17_1_oriC ys) (hk 0 (Sd17_1_oriC ys)) Sd17_1_symsG_ok (capply_runD (csel (ckeys Sd17_1_xsG Sd17_1_goalM ys) Sd17_1_netG) ys h)
def Sd17_1_Z (s : Nat) := bar dom_d17_1 Sd17_1_goalM Sd17_1_pairsG Sd17_1_r1sG Sd17_1_r2sG Sd17_1_mpG Sd17_1_SD Sd17_1_SS Sd17_1_NN Sd17_1_htAt Sd17_1_idxH Sd17_1_ori 0 Sd17_1_pool6G Sd17_1_cutHitH s
theorem Sd17_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 0 i = true := by omega
theorem Sd17_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 1 i = true := by omega
theorem Sd17_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 2 i = true := by omega
theorem Sd17_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 3 i = true := by omega
theorem Sd17_1_z4 : ∀ i, 0 ≤ i → i < 0 → Sd17_1_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_1_z5 : ∀ i, 0 ≤ i → i < 2 → Sd17_1_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd17_1_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_1_z6 : ∀ i, 0 ≤ i → i < 1 → Sd17_1_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd17_1_Z 6) 1 0 = true)
theorem Sd17_1_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd17_1_NN s, Sd17_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_1_z6 i (Nat.zero_le i) hi
def Sd17_1_RootG (s : Nat) : Bool :=
  scr dom_d17_1 Sd17_1_goalM s Sd17_1_pool6G Sd17_1_xsM || Sd17_1_cutHit s (Sd17_1_ori Sd17_1_xsM) || found Sd17_1_SS Sd17_1_NN Sd17_1_idx s (Sd17_1_ori Sd17_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_1_rootChecked : span Sd17_1_RootG 3 4 = true := by decide +kernel
theorem Sd17_1_proper_failG : ∀ zs ∈ Sd17_1_xsM.sublists, zs ≠ Sd17_1_xsM → unorientedCov Sd17_1_pairsG zs = false := by decide +kernel
theorem Sd17_1_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d17_1 Sd17_1_goalM s Sd17_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_1_rootChecked s hmin (by omega)
  unfold Sd17_1_RootG at hr
  rw [scr_no Sd17_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_1_cutHit_sound hcut (Sd17_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_1_SD_eq (by decide +kernel) Sd17_1_ori_ok Sd17_1_cutHitH_sound Sd17_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_1_ori_ok h))
theorem Sd17_1_noCircuit : Lower dom_d17_1 roots_d17_1 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd17_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd17_1_proper_failG Sd17_1_noRunFull
theorem low_d17_1 : Lower dom_d17_1 roots_d17_1 goalT 7 := Sd17_1_noCircuit

def dom_d35_33 : Nat := (2459565875921944576 * 18446744073709551616 + 2459565875921944576)
set_option maxRecDepth 100000 in
def roots_d35_33 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_33 : Lower dom_d35_33 roots_d35_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530279477248 * 18446744073709551616 + 2314885530279477248), 41, 45)] (by decide +kernel) (by decide +kernel) low_d39_33

def dom_d97_33 : Nat := 12297829379609722880
set_option maxRecDepth 100000 in
def roots_d97_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d97_33 : Lower dom_d97_33 roots_d97_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(11574427651397386240, 41, 45)] (by decide +kernel) (by decide +kernel) low_d101_33

def dom_d41_33 : Nat := (47851476185251840 * 18446744073709551616 + 47851476185251840)
set_option maxRecDepth 100000 in
def roots_d41_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd41_33_pairsG : List (Nat × Nat) := [(35, 51), (37, 101), (39, 55), (39, 103), (49, 51), (49, 113), (53, 55), (53, 117), (97, 101), (97, 113), (99, 103), (99, 115)]
set_option maxRecDepth 100000 in
def Sd41_33_r1sG : List Nat := [35, 37, 39, 39, 49, 49, 53, 53, 97, 97, 99, 99]
set_option maxRecDepth 100000 in
def Sd41_33_r2sG : List Nat := [51, 101, 55, 103, 51, 113, 55, 117, 101, 113, 103, 115]
def Sd41_33_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd41_33_pool6G : List Nat := []
def Sd41_33_xsM : List Nat := roots_d41_33.map (· &&& dom_d41_33)
def Sd41_33_goalM : Nat := goalT &&& dom_d41_33
def Sd41_33_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd41_33_dictT : Nat → List Nat
  | 0 => [(38281180948201472 * 18446744073709551616 + 38281180948201472), (45036683468472320 * 18446744073709551616 + 45036683468472320), (47850746040811520 * 18446744073709551616 + 47850746040811520), (47851476185251840 * 18446744073709551616 + 0)]
  | _ => []
def Sd41_33_wireAt (i : Nat) : Nat := (Sd41_33_dictT (i / 64)).getD (i % 64) 0
def Sd41_33_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd41_33_stT : Nat → Nat → List (List Nat)
  | 3 => Sd41_33_stT_L3
  | _ => fun _ => []
def Sd41_33_SS (s j : Nat) : List Nat := ((Sd41_33_stT s (j / 64)).getD (j % 64) []).map Sd41_33_wireAt
def Sd41_33_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd41_33_SS s j).map (fun w => (w, projBit Sd41_33_r1sG w, projBit Sd41_33_r2sG w))
theorem Sd41_33_SD_eq (s j : Nat) :
    Sd41_33_SD s j = (Sd41_33_SS s j).map (fun w => (w, projBit Sd41_33_r1sG w, projBit Sd41_33_r2sG w)) := rfl
def Sd41_33_htAt (s i : Nat) : Nat := hk 0 (Sd41_33_SS s i)
def Sd41_33_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd41_33_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd41_33_btT : Nat → Nat → List Nat
  | 3 => Sd41_33_btT_L3
  | _ => fun _ => []
def Sd41_33_btAt (s b : Nat) : Nat := (Sd41_33_btT s (b / 64)).getD (b % 64) 0
def Sd41_33_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd41_33_htAt s) (Sd41_33_NN s) h1 4 (Sd41_33_btAt s (h1 % Sd41_33_BM s))
def Sd41_33_idx (s : Nat) (zs : List Nat) : Nat := Sd41_33_idxH s (hk 0 zs)
def Sd41_33_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd41_33_CM : Nat → Nat
  | _ => 1
def Sd41_33_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd41_33_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd41_33_cbAt (s b : Nat) : Nat := (Sd41_33_cbT s (b / 64)).getD (b % 64) 0
def Sd41_33_cpAt (s i : Nat) : Nat := (Sd41_33_cpT s (i / 64)).getD (i % 64) 0
def Sd41_33_cvAt (k : Nat) : Nat :=
  let e := (Sd41_33_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd41_33_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd41_33_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd41_33_cpAt s) (fun k => Sd41_33_checkCutByIdx s ws (Sd41_33_cvAt k)) (h1 / Sd41_33_CM s) 12
    (Sd41_33_cbAt s (h1 % Sd41_33_CM s)) (Sd41_33_cbAt s (h1 % Sd41_33_CM s + 1))
def Sd41_33_cutHit (s : Nat) (ws : List Nat) : Bool := Sd41_33_cutHitH s (hk 0 ws) ws
theorem Sd41_33_cutHitH_sound {u ys} (h : Sd41_33_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d41_33 Sd41_33_goalM u ys := by
  unfold Sd41_33_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd41_33_checkCutByIdx u ys (Sd41_33_cvAt k) = true := hk1
  unfold Sd41_33_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd41_33_cutHit_sound {u ys} (h : Sd41_33_cutHit u ys = true) : ¬ RunD dom_d41_33 Sd41_33_goalM u ys := Sd41_33_cutHitH_sound h
def Sd41_33_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (18446462603027742720, 48)]]
theorem Sd41_33_symsG_ok : Sd41_33_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d41_33 == dom_d41_33) && (applyMoves ms Sd41_33_goalM == Sd41_33_goalM)) = true := by decide +kernel
def Sd41_33_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd41_33_xsG : List Nat := []
def Sd41_33_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd41_33_symsG cz (hk 0 cz)
def Sd41_33_oriC (zs : List Nat) : List Nat := capply dom_d41_33 Sd41_33_goalM (csel (ckeys Sd41_33_xsG Sd41_33_goalM zs) Sd41_33_netG) zs
def Sd41_33_ori (zs : List Nat) : List Nat := Sd41_33_oriP (Sd41_33_oriC zs)
theorem Sd41_33_ori_ok {u ys} (h : RunD dom_d41_33 Sd41_33_goalM u ys) : RunD dom_d41_33 Sd41_33_goalM u (Sd41_33_ori ys) :=
  pickMin_runD 0 (Sd41_33_oriC ys) (capply_runD (csel (ckeys Sd41_33_xsG Sd41_33_goalM ys) Sd41_33_netG) ys h) Sd41_33_symsG (Sd41_33_oriC ys) (hk 0 (Sd41_33_oriC ys)) Sd41_33_symsG_ok (capply_runD (csel (ckeys Sd41_33_xsG Sd41_33_goalM ys) Sd41_33_netG) ys h)
def Sd41_33_Z (s : Nat) := bar dom_d41_33 Sd41_33_goalM Sd41_33_pairsG Sd41_33_r1sG Sd41_33_r2sG Sd41_33_mpG Sd41_33_SD Sd41_33_SS Sd41_33_NN Sd41_33_htAt Sd41_33_idxH Sd41_33_ori 0 Sd41_33_pool6G Sd41_33_cutHitH s
theorem Sd41_33_z0 : ∀ i, 0 ≤ i → i < 0 → Sd41_33_Z 0 i = true := by omega
theorem Sd41_33_z1 : ∀ i, 0 ≤ i → i < 0 → Sd41_33_Z 1 i = true := by omega
theorem Sd41_33_z2 : ∀ i, 0 ≤ i → i < 0 → Sd41_33_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd41_33_z3 : ∀ i, 0 ≤ i → i < 1 → Sd41_33_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd41_33_Z 3) 1 0 = true)
theorem Sd41_33_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd41_33_NN s, Sd41_33_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd41_33_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd41_33_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd41_33_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd41_33_z3 i (Nat.zero_le i) hi
def Sd41_33_RootG (s : Nat) : Bool :=
  scr dom_d41_33 Sd41_33_goalM s Sd41_33_pool6G Sd41_33_xsM || Sd41_33_cutHit s (Sd41_33_ori Sd41_33_xsM) || found Sd41_33_SS Sd41_33_NN Sd41_33_idx s (Sd41_33_ori Sd41_33_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd41_33_rootChecked : span Sd41_33_RootG 1 3 = true := by decide +kernel
theorem Sd41_33_proper_failG : ∀ zs ∈ Sd41_33_xsM.sublists, zs ≠ Sd41_33_xsM → unorientedCov Sd41_33_pairsG zs = false := by decide +kernel
theorem Sd41_33_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d41_33 Sd41_33_goalM s Sd41_33_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd41_33_rootChecked s hmin (by omega)
  unfold Sd41_33_RootG at hr
  rw [scr_no Sd41_33_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd41_33_cutHit_sound hcut (Sd41_33_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd41_33_SD_eq (by decide +kernel) Sd41_33_ori_ok Sd41_33_cutHitH_sound Sd41_33_checked s hs _ hf.1 (Run.perm hf.2 (Sd41_33_ori_ok h))
theorem Sd41_33_noCircuit : Lower dom_d41_33 roots_d41_33 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd41_33_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd41_33_proper_failG Sd41_33_noRunFull
theorem low_d41_33 : Lower dom_d41_33 roots_d41_33 goalT 4 := Sd41_33_noCircuit

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd33_33_pairsG : List (Nat × Nat) := [(35, 43), (35, 51), (37, 45), (37, 101), (39, 47), (39, 55), (39, 103), (41, 43), (41, 45), (41, 57), (41, 105), (49, 51), (49, 57), (49, 113), (53, 55), (53, 61), (53, 117), (97, 101), (97, 105), (97, 113), (99, 103), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd33_33_r1sG : List Nat := [35, 35, 37, 37, 39, 39, 39, 41, 41, 41, 41, 49, 49, 49, 53, 53, 53, 97, 97, 97, 99, 99, 99]
set_option maxRecDepth 100000 in
def Sd33_33_r2sG : List Nat := [43, 51, 45, 101, 47, 55, 103, 43, 45, 57, 105, 51, 57, 113, 55, 61, 117, 101, 105, 113, 103, 107, 115]
def Sd33_33_mpG : Nat := 2 ^ 23 - 1
set_option maxRecDepth 100000 in
def Sd33_33_pool6G : List Nat := []
def Sd33_33_xsM : List Nat := roots_d33_33.map (· &&& dom_d33_33)
def Sd33_33_goalM : Nat := goalT &&& dom_d33_33
def Sd33_33_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def Sd33_33_dictT : Nat → List Nat
  | 0 => [(47851476185251840 * 18446744073709551616 + 47851476185251840), (9838263503687778304 * 18446744073709551616 + 9838263503687778304), (11574427651397386240 * 18446744073709551616 + 11574427651397386240), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (12297829379609722880 * 18446744073709551616 + 0), (12249977903424471040 * 18446744073709551616 + 12249977903424471040)]
  | _ => []
def Sd33_33_wireAt (i : Nat) : Nat := (Sd33_33_dictT (i / 64)).getD (i % 64) 0
def Sd33_33_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd33_33_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 5, 3, 4]]
  | _ => []
def Sd33_33_stT : Nat → Nat → List (List Nat)
  | 5 => Sd33_33_stT_L5
  | 6 => Sd33_33_stT_L6
  | _ => fun _ => []
def Sd33_33_SS (s j : Nat) : List Nat := ((Sd33_33_stT s (j / 64)).getD (j % 64) []).map Sd33_33_wireAt
def Sd33_33_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd33_33_SS s j).map (fun w => (w, projBit Sd33_33_r1sG w, projBit Sd33_33_r2sG w))
theorem Sd33_33_SD_eq (s j : Nat) :
    Sd33_33_SD s j = (Sd33_33_SS s j).map (fun w => (w, projBit Sd33_33_r1sG w, projBit Sd33_33_r2sG w)) := rfl
def Sd33_33_htAt (s i : Nat) : Nat := hk 0 (Sd33_33_SS s i)
def Sd33_33_BM : Nat → Nat
  | 5 => 2
  | 6 => 2
  | _ => 1
def Sd33_33_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd33_33_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd33_33_btT : Nat → Nat → List Nat
  | 5 => Sd33_33_btT_L5
  | 6 => Sd33_33_btT_L6
  | _ => fun _ => []
def Sd33_33_btAt (s b : Nat) : Nat := (Sd33_33_btT s (b / 64)).getD (b % 64) 0
def Sd33_33_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd33_33_htAt s) (Sd33_33_NN s) h1 4 (Sd33_33_btAt s (h1 % Sd33_33_BM s))
def Sd33_33_idx (s : Nat) (zs : List Nat) : Nat := Sd33_33_idxH s (hk 0 zs)
def Sd33_33_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (4, 0), (1, 0), (3, 0)]
  | _ => []
def Sd33_33_CM : Nat → Nat
  | 4 => 1
  | 5 => 10
  | _ => 1
def Sd33_33_cpT_L4 : Nat → List Nat
  | 0 => [75274727063552]
  | _ => []
def Sd33_33_cpT_L5 : Nat → List Nat
  | 0 => [549772722177, 4475277082624, 6253582745601, 16471762862084, 1380256120832, 7527472693248, 18258540691459, 24591855190017, 10201619496960, 14444332777473, 4448944259075, 4517863817217, 8299946639363, 17113557893120, 2314880679938, 14125974552576, 27899933032449, 8051528630272, 18870675963907]
  | _ => []
def Sd33_33_cpT : Nat → Nat → List Nat
  | 4 => Sd33_33_cpT_L4
  | 5 => Sd33_33_cpT_L5
  | _ => fun _ => []
def Sd33_33_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd33_33_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 4, 7, 8, 10, 12, 14, 14, 17, 19]
  | _ => []
def Sd33_33_cbT : Nat → Nat → List Nat
  | 4 => Sd33_33_cbT_L4
  | 5 => Sd33_33_cbT_L5
  | _ => fun _ => []
def Sd33_33_cbAt (s b : Nat) : Nat := (Sd33_33_cbT s (b / 64)).getD (b % 64) 0
def Sd33_33_cpAt (s i : Nat) : Nat := (Sd33_33_cpT s (i / 64)).getD (i % 64) 0
def Sd33_33_cvAt (k : Nat) : Nat :=
  let e := (Sd33_33_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd33_33_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d35_33 roots_d35_33 5 s ws hint
  | 1 => checkCutEntry dom_d37_33 roots_d37_33 5 s ws hint
  | 2 => checkCutEntry dom_d97_33 roots_d97_33 5 s ws hint
  | 3 => checkCutEntry dom_d41_33 roots_d41_33 4 s ws hint
  | 4 => checkCutEntry dom_d49_33 roots_d49_33 5 s ws hint
  | _ => false
def Sd33_33_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd33_33_cpAt s) (fun k => Sd33_33_checkCutByIdx s ws (Sd33_33_cvAt k)) (h1 / Sd33_33_CM s) 12
    (Sd33_33_cbAt s (h1 % Sd33_33_CM s)) (Sd33_33_cbAt s (h1 % Sd33_33_CM s + 1))
def Sd33_33_cutHit (s : Nat) (ws : List Nat) : Bool := Sd33_33_cutHitH s (hk 0 ws) ws
theorem Sd33_33_cutHitH_sound {u ys} (h : Sd33_33_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d33_33 Sd33_33_goalM u ys := by
  unfold Sd33_33_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd33_33_checkCutByIdx u ys (Sd33_33_cvAt k) = true := hk1
  unfold Sd33_33_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_33 _ hc
  · contradiction
theorem Sd33_33_cutHit_sound {u ys} (h : Sd33_33_cutHit u ys = true) : ¬ RunD dom_d33_33 Sd33_33_goalM u ys := Sd33_33_cutHitH_sound h
def Sd33_33_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (18446462603027742720, 48)]]
theorem Sd33_33_symsG_ok : Sd33_33_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d33_33 == dom_d33_33) && (applyMoves ms Sd33_33_goalM == Sd33_33_goalM)) = true := by decide +kernel
def Sd33_33_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd33_33_xsG : List Nat := []
def Sd33_33_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd33_33_symsG cz (hk 0 cz)
def Sd33_33_oriC (zs : List Nat) : List Nat := capply dom_d33_33 Sd33_33_goalM (csel (ckeys Sd33_33_xsG Sd33_33_goalM zs) Sd33_33_netG) zs
def Sd33_33_ori (zs : List Nat) : List Nat := Sd33_33_oriP (Sd33_33_oriC zs)
theorem Sd33_33_ori_ok {u ys} (h : RunD dom_d33_33 Sd33_33_goalM u ys) : RunD dom_d33_33 Sd33_33_goalM u (Sd33_33_ori ys) :=
  pickMin_runD 0 (Sd33_33_oriC ys) (capply_runD (csel (ckeys Sd33_33_xsG Sd33_33_goalM ys) Sd33_33_netG) ys h) Sd33_33_symsG (Sd33_33_oriC ys) (hk 0 (Sd33_33_oriC ys)) Sd33_33_symsG_ok (capply_runD (csel (ckeys Sd33_33_xsG Sd33_33_goalM ys) Sd33_33_netG) ys h)
def Sd33_33_Z (s : Nat) := bar dom_d33_33 Sd33_33_goalM Sd33_33_pairsG Sd33_33_r1sG Sd33_33_r2sG Sd33_33_mpG Sd33_33_SD Sd33_33_SS Sd33_33_NN Sd33_33_htAt Sd33_33_idxH Sd33_33_ori 0 Sd33_33_pool6G Sd33_33_cutHitH s
theorem Sd33_33_z0 : ∀ i, 0 ≤ i → i < 0 → Sd33_33_Z 0 i = true := by omega
theorem Sd33_33_z1 : ∀ i, 0 ≤ i → i < 0 → Sd33_33_Z 1 i = true := by omega
theorem Sd33_33_z2 : ∀ i, 0 ≤ i → i < 0 → Sd33_33_Z 2 i = true := by omega
theorem Sd33_33_z3 : ∀ i, 0 ≤ i → i < 0 → Sd33_33_Z 3 i = true := by omega
theorem Sd33_33_z4 : ∀ i, 0 ≤ i → i < 0 → Sd33_33_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_z5 : ∀ i, 0 ≤ i → i < 1 → Sd33_33_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd33_33_Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_z6 : ∀ i, 0 ≤ i → i < 1 → Sd33_33_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd33_33_Z 6) 1 0 = true)
theorem Sd33_33_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd33_33_NN s, Sd33_33_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd33_33_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z6 i (Nat.zero_le i) hi
def Sd33_33_RootG (s : Nat) : Bool :=
  scr dom_d33_33 Sd33_33_goalM s Sd33_33_pool6G Sd33_33_xsM || Sd33_33_cutHit s (Sd33_33_ori Sd33_33_xsM) || found Sd33_33_SS Sd33_33_NN Sd33_33_idx s (Sd33_33_ori Sd33_33_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_rootChecked : span Sd33_33_RootG 3 4 = true := by decide +kernel
theorem Sd33_33_proper_failG : ∀ zs ∈ Sd33_33_xsM.sublists, zs ≠ Sd33_33_xsM → unorientedCov Sd33_33_pairsG zs = false := by decide +kernel
theorem Sd33_33_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d33_33 Sd33_33_goalM s Sd33_33_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd33_33_rootChecked s hmin (by omega)
  unfold Sd33_33_RootG at hr
  rw [scr_no Sd33_33_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd33_33_cutHit_sound hcut (Sd33_33_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd33_33_SD_eq (by decide +kernel) Sd33_33_ori_ok Sd33_33_cutHitH_sound Sd33_33_checked s hs _ hf.1 (Run.perm hf.2 (Sd33_33_ori_ok h))
theorem Sd33_33_noCircuit : Lower dom_d33_33 roots_d33_33 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd33_33_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd33_33_proper_failG Sd33_33_noRunFull
theorem low_d33_33 : Lower dom_d33_33 roots_d33_33 goalT 7 := Sd33_33_noCircuit

def dom_d11_9 : Nat := (2449995581255328256 * 18446744073709551616 + 2449995581255328256)
set_option maxRecDepth 100000 in
def roots_d11_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_9 : Lower dom_d11_9 roots_d11_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2305878194122661888 * 18446744073709551616 + 2305878194122661888), 41, 45)] (by decide +kernel) (by decide +kernel) low_d15_9

def dom_d65_1 : Nat := 12297829382473034410
set_option maxRecDepth 100000 in
def roots_d65_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_1 : Lower dom_d65_1 roots_d65_1 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(11574427654092267680, 41, 45)] (by decide +kernel) (by decide +kernel) low_d69_1

def dom_d11_3 : Nat := (38281180957114504 * 18446744073709551616 + 38281180957114504)
set_option maxRecDepth 100000 in
def roots_d11_3 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d11_3 : List (Nat × Nat) := [((3435973836 * 18446744073709551616 + 3435973836), 30), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (18446462603027742720, 48)]
theorem lowT_d11_3 : Lower dom_d41_33 roots_d41_33 (applyMoves isoMv_d11_3 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d41_33
theorem low_d11_3 : Lower dom_d11_3 roots_d11_3 goalT 4 :=
  lower_iso isoMv_d11_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d11_3

def dom_d19_3 : Nat := (150117696964744 * 18446744073709551616 + 150117696964744)
set_option maxRecDepth 100000 in
def roots_d19_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d19_3 : List (Nat × Nat) := [((3435973836 * 18446744073709551616 + 3435973836), 30), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (18374966859414961920, 56), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d19_3 : Lower dom_d41_33 roots_d41_33 (applyMoves isoMv_d19_3 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d41_33
theorem low_d19_3 : Lower dom_d19_3 roots_d19_3 goalT 4 :=
  lower_iso isoMv_d19_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d19_3

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (11, 43), (11, 75), (13, 45), (13, 77), (15, 47), (15, 79), (17, 81), (19, 51), (19, 83), (21, 85), (23, 55), (23, 87), (25, 57), (25, 89), (27, 59), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (35, 43), (35, 51), (37, 45), (37, 101), (39, 47), (39, 55), (39, 103), (41, 43), (41, 45), (41, 57), (41, 105), (49, 51), (49, 57), (49, 113), (53, 55), (53, 61), (53, 117), (65, 69), (65, 81), (67, 71), (67, 75), (67, 83), (73, 75), (73, 77), (73, 89), (73, 105), (97, 101), (97, 105), (97, 113), (99, 103), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [5, 7, 11, 11, 13, 13, 15, 15, 17, 19, 19, 21, 23, 23, 25, 25, 27, 27, 29, 29, 31, 31, 35, 35, 37, 37, 39, 39, 39, 41, 41, 41, 41, 49, 49, 49, 53, 53, 53, 65, 65, 67, 67, 67, 73, 73, 73, 73, 97, 97, 97, 99, 99, 99]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [69, 71, 43, 75, 45, 77, 47, 79, 81, 51, 83, 85, 55, 87, 57, 89, 59, 91, 61, 93, 63, 95, 43, 51, 45, 101, 47, 55, 103, 43, 45, 57, 105, 51, 57, 113, 55, 61, 117, 69, 81, 71, 75, 83, 75, 77, 89, 105, 101, 105, 113, 103, 107, 115]
def Sd1_1_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 3 => 3
  | 4 => 16
  | 5 => 41
  | 6 => 104
  | 7 => 114
  | 8 => 21
  | 9 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12288259084372672512 * 18446744073709551616 + 0), (12297791268933240832 * 18446744073709551616 + 12297791268933240832), (12297829382473034410 * 18446744073709551616 + 12288259084372672512), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12297818344407081120 * 18446744073709551616 + 12297818344407081120), (12297829235871484040 * 18446744073709551616 + 9838263505978427528), (12297829382473034410 * 18446744073709551616 + 12297828649465282560), (12297829381900372104 * 18446744073709551616 + 9838263505978427528), (12297828651755931648 * 18446744073709551616 + 9838262921862875136), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 0), (9570298100361898 * 18446744073709551616 + 9570298100361898), (9838263505978427528 * 18446744073709551616 + 9838263505978427528), (12297829379609722880 * 18446744073709551616 + 0), (12297828649465282560 * 18446744073709551616 + 12297828649465282560), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (12297829379609722880 * 18446744073709551616 + 12297641732488560640), (12297829382473034410 * 18446744073709551616 + 12249977903424471040), (12288259084372672512 * 18446744073709551616 + 12288259084372672512), (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (12297828649465282560 * 18446744073709551616 + 0), 12297829382473034410, (12297829339523358880 * 18446744073709551616 + 12297818344407081120), (12297829382472990720 * 18446744073709551616 + 12297641735351828480), (12297828652328550400 * 18446744073709551616 + 12297828652328550400), (11574427654092267680 * 18446744073709551616 + 11577242446977477290), (12288259087233755784 * 18446744073709551616 + 12288259087233755784), (12297641735351828480 * 18446744073709551616 + 12297828652328593920), (12297829339354931360 * 18446744073709551616 + 11574427654092267680), (733007751850 * 18446744073709551616 + 733007751850), 12297828652328593920, (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12297828652328593920 * 18446744073709551616 + 12297828652328593920), (12297829382473034410 * 18446744073709551616 + 12297641735351828480), (12297828652328550400 * 18446744073709551616 + 12297641735351828480), (9838262921862875136 * 18446744073709551616 + 9838262921862875136), (12297829382473034410 * 18446744073709551616 + 12297828652328550400), 12249977906276641280, (9838263505978427528 * 18446744073709551616 + 2459565876494606882), (12150897202622933152 * 18446744073709551616 + 12150897202622933152), (12297827174859843752 * 18446744073709551616 + 12297827174859843752), (47851476196393130 * 18446744073709551616 + 47851476196393130), (2459565876494606882 * 18446744073709551616 + 2459565876494606882), 2459565878785256106, (572662306 * 18446744073709551616 + 2459565876494606882), (11038065953290 * 18446744073709551616 + 11038065953290), (12297829382473034410 * 18446744073709551616 + 12297791853048793224), 187647121205930, (2863311530 * 18446744073709551616 + 2863311530), (187647121205930 * 18446744073709551616 + 187647121205930), (11574427654092267680 * 18446744073709551616 + 12153149036796881064), (730144440490 * 18446744073709551616 + 187647121205930), 47851479048563370, 2459565876494606882, (9838263505978427528 * 18446744073709551616 + 0), 11038065953290, 12288259087233755784, (12249977906276641280 * 18446744073709551616 + 12249790989299875840), (47851479048563370 * 18446744073709551616 + 47851479048563370), (12297829382473034410 * 18446744073709551616 + 9838263505978427528), 2497847057451721386, (12297828652328593920 * 18446744073709551616 + 12297641735351828480), 187647121162240]
  | 1 => [(12297829379609722880 * 18446744073709551616 + 12297818341543772160), (12297829382473031840 * 18446744073709551616 + 12297818344407081120), (2863311530 * 18446744073709551616 + 187649984473770), (2863311530 * 18446744073709551616 + 47851479048563370), (2863311530 * 18446744073709551616 + 2459565878785256106), (43690 * 18446744073709551616 + 187647121205930), (730144484010 * 18446744073709551616 + 730144484010), (12297829379609722880 * 18446744073709551616 + 9838263503687778304), (9838263503687778304 * 18446744073709551616 + 9838263503687778304), (12297829382473034410 * 18446744073709551616 + 47851476196393130), (12297791853048793224 * 18446744073709551616 + 12297791853048793224), (12297829382473034410 * 18446744073709551616 + 9799982325021313024), 9838263505978427528, (12297829382473034410 * 18446744073709551616 + 9838263503687778304), (12297829382473034410 * 18446744073709551616 + 12297818344407081120), (12249977906276641280 * 18446744073709551616 + 0), (12288259086663321736 * 18446744073709551616 + 12288259086663321736), (12297829382473034410 * 18446744073709551616 + 12249977906276641280), (12288259087233755784 * 18446744073709551616 + 9838263505978427528), (12249977906276641280 * 18446744073709551616 + 9799982325021313024), (12297829379609722880 * 18446744073709551616 + 12249977903424471040), (2459565876494606882 * 18446744073709551616 + 0)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [4, 5, 6, 7], [4, 5, 8, 7]]
  | _ => []
def Sd1_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[4, 5, 9, 10, 11], [12, 0, 2, 11], [13, 4, 5, 14, 7], [4, 5, 15, 8, 11], [0, 4, 16, 8, 7], [13, 4, 5, 17, 18], [0, 1, 19, 2, 11], [20, 0, 1, 16, 3], [13, 4, 5, 21, 7], [12, 0, 19, 2, 11], [22, 0, 19, 2, 11], [13, 4, 15, 23, 11], [4, 5, 15, 6, 11], [0, 4, 16, 6, 7], [0, 19, 2, 11, 3], [22, 0, 19, 2]]
  | _ => []
def Sd1_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[13, 0, 4, 15, 24, 11], [13, 4, 5, 10, 11, 7], [13, 0, 4, 25, 17, 11], [13, 4, 5, 21, 15, 11], [0, 4, 16, 15, 6, 11], [20, 0, 19, 16, 11, 3], [13, 26, 4, 16, 10, 11], [22, 0, 27, 2, 10], [0, 4, 16, 15, 8, 11], [13, 4, 5, 15, 14, 11], [13, 4, 28, 5, 10, 11], [13, 4, 16, 15, 29, 11], [22, 13, 4, 5, 15, 11], [13, 0, 4, 16, 17, 18], [30, 13, 4, 5, 11], [13, 0, 4, 16, 21, 7], [31, 13, 4, 5, 10, 11], [30, 13, 4, 5, 15, 11], [13, 32, 4, 5, 17, 11], [13, 0, 4, 16, 14, 7], [22, 0, 27, 2, 10, 11], [13, 5, 33, 10, 11, 18], [13, 4, 5, 10, 18, 34], [0, 19, 2, 11], [13, 0, 4, 15, 35, 11], [22, 20, 0, 19, 16], [20, 0, 1, 19, 16, 11], [22, 36, 4, 5, 10], [13, 4, 5, 10, 11, 37], [13, 0, 4, 1, 16, 3], [4, 5, 33, 10, 8, 11], [38, 13, 5, 33, 10, 11], [0, 4, 16, 9, 10, 11], [12, 20, 0, 16, 11], [22, 13, 4, 5, 15], [22, 20, 0, 19, 16, 11], [39, 0, 4, 16, 10], [13, 0, 4, 16, 14, 3], [22, 36, 4, 5, 10, 11], [13, 4, 5, 15, 11, 7], [12, 20, 0, 19, 16, 11]]
  | _ => []
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[13, 0, 4, 25, 10, 11, 34], [22, 13, 0, 4, 2, 10, 11], [13, 4, 5, 17, 10, 11, 34], [22, 13, 40, 4, 16, 10], [13, 4, 16, 5, 10, 11, 18], [13, 4, 5, 41, 10, 11, 34], [13, 0, 4, 16, 15, 14, 11], [22, 42, 43, 0, 16, 10], [44, 13, 0, 4, 16, 10, 11], [45, 0, 4, 16, 10, 11], [46, 13, 4, 10, 11, 34], [13, 4, 5, 10, 11, 34, 47], [48, 13, 4, 5, 10, 11, 34], [22, 13, 0, 4, 16, 15], [13, 4, 5, 15, 10, 11], [13, 0, 4, 19, 16, 14, 11], [22, 36, 0, 4, 16, 10, 11], [13, 0, 4, 16, 15, 11, 7], [13, 32, 5, 33, 10, 11], [13, 0, 4, 16, 10, 11, 7], [4, 16, 5, 10, 8, 11], [49, 42, 13, 16, 5, 11], [22, 13, 0, 4, 19, 16], [22, 49, 13, 4, 16, 5], [13, 0, 4, 16, 10, 11, 37], [13, 0, 4, 1, 19, 16, 11], [22, 13, 0, 4, 2, 10], [42, 0, 16, 10, 8, 11], [49, 50, 42, 13, 0, 11], [22, 49, 42, 13, 0, 16], [49, 13, 4, 5, 33, 11], [22, 13, 51, 4, 16, 10], [49, 42, 43, 0, 16, 11], [22, 49, 43, 0, 4, 16], [22, 13, 40, 4, 16, 10, 11], [22, 43, 4, 16, 5, 10], [30, 13, 0, 4, 16, 15, 11], [12, 13, 0, 4, 16, 10, 11], [22, 20, 0, 27, 16, 10, 11], [13, 0, 4, 33, 10, 24, 11], [30, 13, 0, 4, 16, 10, 11], [13, 4, 5, 15, 11], [0, 4, 16, 33, 10, 8, 11], [52, 13, 0, 4, 16, 10, 11], [22, 50, 42, 13, 0, 10], [22, 36, 0, 4, 16, 10], [49, 46, 13, 4, 16, 11], [42, 13, 5, 10, 11, 34], [22, 13, 4, 5, 33, 10], [53, 13, 0, 4, 16, 10, 11], [22, 50, 43, 0, 4, 10], [54, 55, 0, 4, 16, 10], [56, 13, 4, 16, 5, 10, 11], [13, 0, 4, 16, 28, 10, 11], [38, 13, 0, 16, 33, 10, 11], [13, 4, 5, 17, 10, 11], [22, 46, 13, 4, 16, 10], [13, 4, 5, 10, 24, 11], [57, 13, 0, 4, 16, 10, 11], [46, 43, 4, 16, 10, 11], [48, 13, 4, 5, 10, 11], [12, 13, 0, 4, 16, 11], [38, 13, 4, 16, 5, 10, 11], [22, 20, 0, 27, 16, 10]]
  | 1 => [[30, 13, 0, 4, 16, 11], [13, 0, 4, 16, 21, 15, 11], [50, 0, 4, 10, 8, 11], [13, 58, 4, 5, 10, 11, 34], [59, 13, 4, 16, 5, 10, 11], [40, 4, 16, 10, 11, 60], [20, 0, 19, 16, 11], [22, 49, 50, 13, 0, 4], [36, 4, 5, 10, 11], [49, 13, 4, 5, 11, 34], [0, 27, 2, 10, 11], [13, 0, 4, 16, 10, 11, 3], [61, 13, 0, 4, 16, 10, 11], [31, 13, 0, 4, 16, 10, 11], [22, 13, 4, 5, 33, 10, 11], [13, 4, 5, 62, 10, 11], [63, 13, 0, 4, 16, 10, 11], [13, 4, 5, 25, 10, 11], [13, 0, 4, 19, 16, 11, 3], [13, 32, 4, 5, 25, 10, 11], [13, 4, 16, 5, 64, 10, 11], [22, 13, 0, 4, 16, 15, 11], [12, 13, 0, 4, 19, 16, 11], [13, 4, 16, 5, 10, 65, 11], [13, 4, 5, 10, 11, 60, 34], [22, 13, 4, 5, 10, 34], [66, 13, 0, 4, 16, 10, 11], [43, 4, 5, 10, 11, 34], [13, 0, 16, 33, 10, 11, 18], [67, 13, 0, 4, 16, 10, 11], [22, 42, 13, 16, 5, 10], [13, 32, 4, 5, 10, 11, 34], [22, 13, 0, 4, 19, 16, 11], [13, 0, 4, 16, 10, 18, 34], [0, 4, 2, 10, 11, 60], [68, 13, 0, 4, 16, 10, 11], [69, 13, 0, 4, 16, 10, 11], [70, 13, 0, 4, 16, 10, 11], [13, 4, 5, 33, 14, 10, 11], [13, 0, 32, 4, 16, 17, 11]]
  | _ => []
def Sd1_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[22, 42, 13, 0, 4, 16, 10], [13, 0, 58, 4, 16, 10, 11], [13, 0, 4, 2, 10, 11], [13, 0, 4, 16, 71, 10, 11], [13, 0, 4, 19, 16, 11], [22, 72, 13, 0, 4, 16, 10], [13, 0, 4, 16, 62, 10, 11], [13, 32, 4, 16, 5, 10, 11], [13, 4, 16, 5, 41, 10, 11], [22, 13, 4, 16, 5, 10, 11], [46, 13, 4, 16, 10, 11], [22, 13, 0, 32, 4, 16, 10], [22, 20, 13, 0, 4, 16, 10, 11], [13, 0, 4, 16, 10, 11, 73], [13, 4, 16, 5, 10, 11, 60], [22, 13, 0, 4, 16, 74, 10, 11], [13, 0, 4, 16, 10, 11, 75], [13, 0, 4, 16, 10, 24, 11], [22, 13, 0, 4, 16, 10, 60], [49, 13, 0, 4, 16, 11, 60], [13, 0, 32, 4, 16, 25, 10, 11], [13, 0, 4, 16, 17, 10, 11, 34], [49, 13, 4, 16, 5, 11], [36, 0, 4, 16, 10, 11], [13, 40, 4, 16, 10, 11], [22, 49, 13, 0, 4, 16], [20, 0, 4, 16, 10, 11, 60], [54, 13, 0, 4, 16, 10, 11], [50, 43, 0, 4, 10, 11], [13, 4, 16, 5, 14, 10, 11], [0, 4, 16, 74, 10, 11, 60], [13, 0, 58, 4, 16, 10, 11, 34], [76, 22, 13, 0, 4, 16, 10], [13, 0, 32, 4, 16, 10, 11, 18], [13, 0, 4, 16, 10, 11, 47], [13, 0, 4, 16, 10, 11, 77], [13, 4, 16, 5, 10, 11, 78], [22, 13, 4, 16, 5, 10], [22, 20, 13, 0, 4, 16, 10], [50, 13, 0, 79, 4, 10, 11], [13, 0, 4, 80, 16, 10, 11], [22, 13, 0, 4, 16, 74, 10], [43, 0, 4, 16, 10, 11, 34], [13, 0, 32, 16, 33, 10, 11], [13, 4, 5, 33, 10, 11], [43, 0, 79, 4, 16, 10, 11], [42, 43, 0, 16, 10, 11], [22, 13, 0, 4, 27, 16, 10, 11], [13, 0, 4, 16, 15, 11], [22, 13, 0, 4, 16, 33, 10, 11], [48, 13, 0, 4, 16, 10, 11], [50, 42, 13, 0, 10, 11], [42, 13, 0, 16, 10, 11, 34], [59, 13, 0, 4, 16, 10, 11], [42, 13, 0, 79, 16, 10, 11], [38, 22, 13, 0, 4, 16, 10], [42, 13, 0, 16, 10, 11, 73], [13, 0, 4, 16, 33, 14, 10, 11], [49, 13, 0, 4, 27, 16, 11], [22, 13, 0, 4, 16, 33, 10], [49, 13, 0, 4, 16, 33, 11], [13, 0, 4, 19, 16, 10, 11], [13, 0, 79, 16, 10, 81], [13, 0, 4, 82, 16, 10, 11]]
  | 1 => [[13, 0, 4, 27, 16, 14, 10, 11], [13, 0, 4, 16, 71, 10, 11, 60], [13, 0, 4, 16, 10, 11, 34, 47], [22, 13, 0, 4, 27, 16, 10], [0, 4, 16, 10, 8, 11], [43, 0, 32, 4, 16, 10, 11], [20, 0, 27, 16, 10, 11], [22, 43, 0, 4, 16, 10, 11], [13, 0, 4, 16, 10, 8, 11], [13, 4, 5, 10, 11, 34], [13, 0, 83, 4, 16, 10, 11], [13, 0, 4, 16, 25, 10, 11], [55, 0, 4, 16, 10, 60], [50, 13, 0, 32, 4, 10, 11], [22, 43, 13, 0, 4, 16, 10, 11], [43, 0, 4, 16, 10, 11, 60], [22, 50, 13, 0, 4, 10, 11], [38, 13, 0, 4, 16, 10, 11], [22, 13, 0, 4, 16, 10, 81], [49, 13, 0, 4, 16, 11, 81], [50, 13, 0, 4, 10, 11, 60], [49, 43, 0, 4, 16, 11], [13, 0, 4, 16, 10, 11, 18], [22, 42, 13, 0, 4, 16, 10, 11], [22, 43, 13, 0, 4, 16, 10], [13, 0, 32, 4, 16, 10, 11, 34], [22, 50, 13, 0, 4, 10], [49, 50, 13, 0, 4, 11], [43, 0, 4, 16, 14, 10, 11], [42, 13, 0, 32, 16, 10, 11], [43, 4, 16, 5, 10, 11], [22, 42, 13, 0, 16, 10, 11], [49, 42, 13, 0, 16, 11], [22, 43, 0, 4, 16, 10], [13, 0, 4, 16, 10, 11, 60, 34], [48, 13, 0, 4, 16, 10, 11, 34], [50, 13, 0, 4, 14, 10, 11], [13, 0, 4, 16, 84, 10, 11], [49, 42, 13, 0, 4, 16, 11], [42, 13, 0, 16, 10, 11, 60], [13, 0, 4, 16, 15, 10, 11], [42, 13, 0, 16, 14, 10, 11], [13, 79, 4, 16, 5, 10, 11], [42, 13, 16, 5, 10, 11], [22, 13, 0, 4, 16, 10, 34], [49, 13, 0, 4, 16, 11, 34], [13, 0, 4, 16, 17, 10, 11], [22, 42, 13, 0, 16, 10], [42, 13, 0, 4, 16, 14, 10, 11], [85, 43, 0, 4, 16, 10, 11]]
  | _ => []
def Sd1_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[72, 13, 0, 4, 16, 10, 11], [13, 0, 4, 16, 14, 10, 11], [13, 0, 32, 4, 16, 10, 11], [43, 0, 4, 16, 10, 11], [49, 13, 0, 4, 16, 11], [42, 13, 0, 4, 16, 10, 11], [42, 13, 0, 16, 10, 11], [13, 0, 4, 27, 16, 10, 11], [50, 13, 0, 4, 10, 11], [13, 0, 79, 4, 16, 10, 11], [55, 13, 0, 4, 16, 10, 11], [13, 0, 4, 16, 33, 10, 11], [13, 0, 4, 16, 10, 11, 34], [13, 0, 4, 16, 10, 11, 60], [22, 13, 0, 4, 16, 10], [13, 0, 4, 16, 74, 10, 11], [13, 4, 16, 5, 10, 11], [20, 13, 0, 4, 16, 10, 11], [13, 0, 4, 16, 10, 11, 81], [22, 13, 0, 4, 16, 10, 11], [43, 13, 0, 4, 16, 10, 11]]
  | _ => []
def Sd1_1_stT_L9 : Nat → List (List Nat)
  | 0 => [[13, 0, 4, 16, 10, 11]]
  | _ => []
def Sd1_1_stT : Nat → Nat → List (List Nat)
  | 3 => Sd1_1_stT_L3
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
  | 3 => 5
  | 4 => 25
  | 5 => 62
  | 6 => 157
  | 7 => 172
  | 8 => 32
  | 9 => 2
  | _ => 1
def Sd1_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1]
  | _ => []
def Sd1_1_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 3, 3, 5, 6, 6, 6, 6, 7, 9, 9, 10, 10, 10, 11, 11, 11, 12, 14, 14, 15, 16]
  | _ => []
def Sd1_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 3, 3, 3, 4, 4, 6, 6, 6, 8, 9, 10, 11, 12, 12, 13, 13, 13, 14, 14, 15, 16, 16, 17, 17, 17, 18, 19, 20, 23, 23, 24, 24, 24, 26, 27, 27, 28, 28, 28, 29, 29, 30, 31, 31, 31, 31, 31, 31, 32, 32, 33, 34, 35, 36, 37, 37, 39, 41]
  | _ => []
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3, 5, 5, 5, 5, 6, 8, 8, 10, 10, 11, 12, 13, 13, 14, 14, 14, 14, 15, 16, 16, 17, 18, 18, 19, 19, 21, 23, 23, 24, 24, 24, 24, 25, 25, 25, 25, 25, 26, 26, 26, 27, 29, 29, 29, 31, 32, 32, 32, 33, 33, 34, 35, 35, 36, 37, 38, 38, 40, 41]
  | 1 => [43, 43, 44, 46, 46, 48, 50, 50, 50, 51, 51, 51, 52, 52, 52, 52, 53, 54, 54, 54, 54, 55, 55, 56, 56, 56, 57, 57, 58, 58, 60, 60, 60, 60, 60, 61, 61, 61, 62, 63, 64, 65, 65, 65, 66, 67, 71, 71, 72, 73, 74, 74, 76, 77, 77, 78, 78, 80, 80, 81, 82, 83, 83, 84]
  | 2 => [84, 84, 85, 85, 85, 87, 89, 90, 90, 91, 91, 92, 92, 92, 92, 92, 93, 96, 98, 98, 98, 98, 99, 101, 102, 102, 102, 103, 103]
  | _ => []
def Sd1_1_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 12, 13, 13, 13, 14, 15, 15, 17, 17, 18, 20, 20, 22, 22, 23, 23, 23, 25, 25, 28, 28, 28, 29, 29, 30, 31, 35]
  | 1 => [36, 36, 36, 38, 38, 38, 38, 38, 39, 41, 41, 41, 41, 41, 43, 45, 46, 47, 48, 48, 49, 49, 49, 50, 50, 51, 52, 52, 52, 53, 54, 56, 56, 57, 57, 58, 59, 59, 59, 59, 59, 61, 62, 63, 64, 64, 65, 65, 65, 65, 65, 65, 68, 69, 69, 71, 71, 72, 72, 72, 73, 75, 75, 77]
  | 2 => [79, 79, 81, 81, 81, 81, 81, 81, 81, 82, 84, 86, 86, 87, 88, 88, 88, 88, 89, 90, 92, 93, 95, 95, 96, 96, 97, 98, 98, 98, 101, 102, 103, 104, 105, 105, 107, 108, 108, 110, 111, 111, 113, 113]
  | _ => []
def Sd1_1_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 2, 3, 3, 3, 4, 6, 6, 7, 7, 9, 11, 11, 11, 11, 12, 12, 14, 15, 15, 16, 17, 18, 18, 18, 18, 18, 18]
  | _ => []
def Sd1_1_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_1_btT : Nat → Nat → List Nat
  | 3 => Sd1_1_btT_L3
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
  | 0 => [(540934, 0), (690769069609984, 0), (889737728, 0), (819457, 0), (266499, 0), (12, 0), (540940, 0), (3, 0), (1342722560, 0), (657398698752, 0), (927985828608, 0), (0, 0), (843862530, 0), (928254526209, 0), (524545, 0), (1085696, 0), (9, 0), (17, 0), (4, 0), (807173, 0), (528644, 0), (528642, 0), (932545303298, 0), (807170, 0), (6, 0), (1, 0), (11, 0), (847451558658, 0), (1129075202, 0), (7, 0), (5, 0), (807178, 0), (15, 0), (357040641, 0), (889459200, 0), (528640, 0), (1347469824, 0), (1078985216, 0), (889721345, 0), (262412, 0), (625213952, 0), (2, 0), (1078743554, 0), (1347469825, 0), (83960320, 0), (272892416, 0), (1081605, 0), (1097985, 0), (262400, 0), (545024, 0), (823554, 0), (1052930, 0), (57601, 0), (1112572417, 0), (1081601, 0), (357040642, 0), (1085698, 0), (1095778816, 0), (541590017, 0), (10, 0), (1393578496, 0), (1393594880, 0), (41217, 0), (1052929, 0)]
  | 1 => [(1078985218, 0), (24833, 0), (73984, 0), (625754624, 0), (8448, 0), (8, 0), (57600, 0), (73985, 0), (1162084864, 0), (266503, 0), (626016768, 0), (24832, 0), (8430080, 0), (8450, 0), (14, 0), (16, 0), (1069313, 0), (893911554, 0), (558645760, 0), (1393562112, 0), (1162609152, 0), (1393594881, 0), (8449, 0), (41218, 0), (541590018, 0), (42017280, 0), (1381024256, 0), (13, 0), (1097984, 0), (1078985217, 0), (8446464, 0), (1065216, 0), (1360040448, 0), (1112572418, 0), (8413696, 0), (1343001090, 0), (57602, 0), (1102082, 0), (590085, 0), (894468610, 0), (266496, 0), (266497, 0), (41216, 0), (352395776, 0), (1162625536, 0), (1078198784, 0), (1347174912, 0), (1078465024, 0), (42000896, 0), (25207296, 0), (8462848, 0), (1162351104, 0), (1161847296, 0), (25223680, 0), (1360007680, 0), (1157636608, 0), (93078016, 0), (1347453442, 0), (1347437056, 0), (93327872, 0), (1052928, 0), (73986, 0), (1162347010, 0), (58794496, 0)]
  | 2 => [(803072, 0), (25240064, 0), (93360640, 0), (528641, 0), (1048834, 0), (1048832, 0), (786688, 0), (1085697, 0), (1081602, 0), (1069312, 0), (790786, 0), (524546, 0), (1048833, 0), (786689, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 3 => 2
  | 4 => 18
  | 5 => 123
  | 6 => 527
  | 7 => 463
  | 8 => 12
  | _ => 1
def Sd1_1_cpT_L3 : Nat → List Nat
  | 0 => [8121780273152, 102870775627777, 130941892362241]
  | _ => []
def Sd1_1_cpT_L4 : Nat → List Nat
  | 0 => [10403984179207, 1822066868225, 3693617676288, 4302771781637, 6824457863169, 10796570509320, 4285851697156, 5481340731396, 5545568370689, 11180389892097, 5677395017728, 11730602557450, 14849615527946, 7426930442245, 13262768439297, 3637646524420, 7273260974084, 8371191545857, 1495775379458, 3146995269632, 6778725269510, 12518218989579, 14935980441613, 10087537311748, 11204223827977, 11443330285568, 14050964537345, 12998019579904, 13818695254028, 14887402668032, 5381205196805, 1960504918019, 5217791639556, 8354766651392, 8655468101633]
  | _ => []
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [2109371908100, 553662283803, 1371399323666, 2039459348493, 2100216725514, 28495314958, 191221989382, 207615623175, 1116281176075, 427482873880, 747150180377, 789737963527, 927751012356, 1747417366533, 2184737325088, 1159428440089, 508874326028, 1476582047748, 1503098699785, 1597246406700, 1642707353604, 2148400365599, 654536081414, 1357306724392, 2048138608668, 736951992332, 433194991620, 1021421879298, 1944523833356, 376532107268, 666775846919, 1480984756236, 482420326413, 1603101589513, 1661151739908, 1855073484803, 335404728320, 1282636513319, 1843802931218, 2176685703192, 49362567185, 746259218436, 778493558793, 969272918023, 1523635322907, 1768440987652, 920983765024, 978211307545, 528666722312, 680789016605, 2129545265159, 43808980996, 1552313942055, 710780977159, 2209958985734, 1233600839689, 1680812736530, 172891570195, 507476377624, 1261890633762, 1662646288393, 1081685966874, 1481924608024, 1673581690884]
  | 1 => [1869966278683, 430786543619, 1964213469191, 22304784396, 391509573654, 883352010755, 149482897412, 579417276444, 937319661579, 1848306237472, 44468011024, 1303249551366, 1970050826287, 702493294622, 988629434375, 1689914114061, 1455989194754, 1737624059908, 228488577043, 2237880860672, 319558713351, 1042679136266, 1431217307655, 1257845555231, 1124728766464, 1280775618569, 1643350458375, 1130992697372, 1642690445336, 2195744555012, 294720700435, 2135622680580, 1743701213188, 1994458202137, 32540459012, 211977437198, 731879309316, 855524573194, 1438304567296, 233590882313, 744292483076, 2103775658005, 762321829921, 1776527343620, 31651856388, 873570172954, 1683620495405, 538033258522, 707639246879, 1191999373321, 1779204685865, 320389382165, 1310631854090, 1546170728490, 1757843750930, 1776899325965, 1583291891734, 1688538906636, 671018254348, 225284718596, 805449695266, 1139299909636, 1231505129479, 728647139332]
  | 2 => [125720526852, 1394594086938, 1869096157208, 2238885199915, 480878723083, 983251419161, 714164011012, 1725384163333, 2185357033482, 1070023114788, 1572395810859, 1929622847510, 1104199090201, 1746844319753, 2111278809093, 35384262671, 1402135248906, 1034980950051, 1274529382438, 2041249071152, 386019426306, 624528654355, 761536774151, 778351214596, 949958410265, 1736437989383, 393878241303, 1179806662686, 1831200161835, 2106912079883, 2248517091335, 239824732170, 1392743809028, 310621896714, 507011399684, 1009339793411, 1107019104260, 2016419512326, 2114733342720, 510411866116, 773537988619, 2207007571999, 1269030387722, 780586385420, 837756518411, 1166024704037, 1586376671236, 1738136682500, 912160522245, 1311742689300, 454028623875, 2145591230488, 464837345284, 1453349666844, 695098671108, 869872369671, 665248202756, 2176106037255, 2011975778323, 720530243603, 213783085076, 1210449657860, 1659180023826, 2138147389458]
  | 3 => [498071175171, 304687022087, 454442352665, 1488917233668, 2232631427075, 218893910019, 1610295935000, 740748230688, 1767855882286, 2284232835113, 766262444056, 1014415228935, 1485234569257, 1747111378952, 1543444955140, 386798387207, 747274895367, 1622421143556, 1189595709464, 2187221205041, 1003501060103, 930704719879, 1141105557510, 1884588081170, 2194991087620, 683201921050, 2137772130307, 2189373538354, 1182049370116, 1956733124615, 794323255303, 1081255854087, 1668070703136, 2141678338075, 534877306905, 1726632099850, 739328065561, 726140387342, 1621156102164, 1625396084756, 1710351187995, 1907839860745, 1623998529547, 178678661124, 1205905195012, 2242110554134, 162543304716, 827467300871, 54707945490, 533675311122, 581508530201, 699463958535]
  | _ => []
def Sd1_1_cpT_L6_g0 : Nat → List Nat
  | 0 => [277506883618, 294737936391, 414710825011, 31967608839, 223078187032, 330344235026, 236587712563, 373612413025, 296898527239, 27103657991, 362792353799, 379095089200, 423537934343, 174507098115, 256028508194, 405216297066, 75678679120, 185993265257, 467892043800, 109319290937, 206458454046, 34999697452, 393929687074, 15388377137, 527356657666, 334151221264, 459800772642, 461199704127, 471175921671, 494206844932, 78217019399, 320266764359, 296722825241, 172733169694, 304446373911, 132790550531, 171921833991, 291121922139, 510986485819, 208485220366, 400761487383, 496015114309, 213180874759, 32764067847, 66275704866, 121083068470, 524651724841, 529435000834, 295867449369, 129854275616, 206991327340, 315497840691, 119916789767, 176946806787, 181489958919, 236880134199, 423214514178, 447650463770, 514599288856, 168229404771, 246354214915, 343384588325, 371296698484, 315934703641]
  | 1 => [351594610748, 119203168292, 270300282883, 530186960903, 285599924231, 460631703640, 173794525238, 340318945299, 405998338091, 20945764412, 45657227278, 363445682254, 460379324442, 28510453771, 83491291218, 191506546714, 157132062768, 449489666077, 88481333262, 165326749726, 239474835486, 320460685319, 329271738392, 505183272981, 25125257219, 196646928419, 237837746183, 386705719354, 76297863197, 333683163139, 146740936760, 387040411652, 533132148777, 26974683143, 35228876866, 106644045829, 150761766931, 184769380382, 197054955522, 480506871860, 76061016087, 410094141448, 326688636935, 493327286315, 510307532823, 44062277644, 434026840102, 103420985433, 297381003271, 319539118125, 411567849554, 500675641358, 488548204551, 194178252891, 207889629200, 296992374813, 388557832207, 188222799874, 430559461396, 334648574057, 507616624656, 370304155689, 68349263879, 268494045209]
  | 2 => [299500568623, 303425126407, 219943665671, 347866923044, 126617583635, 387709075486, 484891623481, 127905497092, 184675729415, 195310780423, 489314123783, 483884925025, 151575593029, 248606556189, 383543541767, 300345458713, 314892812295, 90095616003, 222022008872, 20006436923, 47265087503, 10351738887, 249739739187, 355822993433, 375894966293, 414569594888, 115801522216, 255669633045, 42256367641, 79602188296, 73895313415, 100853481496, 303638708305, 518287589387, 70217695250, 197266178067, 289417986051, 46123253801, 152414257188, 181743648806, 289438957625, 433105731634, 451516301345, 461562839077, 191989219398, 524059803659, 373190230137, 401202216967, 115271270407, 187572551705, 486332956729, 515806986251, 90489094151, 495522283645, 175299100679, 103149862923, 193056407582, 319520833538, 432790372360, 250906607627, 95884804126, 185391972423, 295384580126, 486045843459]
  | 3 => [437772025860, 247610802187, 306805669895, 239646736388, 128134676546, 196637032473, 86634856533, 112235446283, 378213367909, 512594214919, 517035065445, 10199302195, 170025615367, 379916714090, 3697016836, 399713894429, 71156957221, 392111915015, 504473649181, 169149202439, 51339657267, 398320271405, 75938988060, 218697891846, 240388145263, 98716680196, 213519433818, 444681682951, 258994143296, 360222228504, 526878244866, 45797998646, 57499713560, 288472891437, 473810862105, 163963666530, 424535523349, 343887642631, 438953312272, 455903215646, 188350070817, 78826831919, 92419915778, 119699341326, 354707046448, 504031412229, 16294871077, 80559407108, 286056316936, 13174046724, 77335756805, 252064038948, 389088739385, 183001415683, 281956319319, 429614759943, 341660663819, 342761209880, 416003588187, 434680561671, 171641733152, 382672830551, 508185673834, 198728810500]
  | 4 => [397102350355, 479670239261, 154772242485, 384663289906, 289526251536, 359923449867, 406008103019, 404233650201, 54748971019, 468705017863, 107813601334, 335776645124, 414917918760, 484142809200, 161270595672, 402560253970, 439915577381, 365888143411, 428404768861, 304915218439, 341472772214, 471225401372, 9992863799, 532902903859, 17201823751, 440489410586, 59157643271, 316842246148, 156862709790, 206441218155, 423413678203, 464559341586, 200671035451, 397975683161, 413813506066, 224629686279, 292166762503, 345162776594, 1800011781, 18614779951, 52306051123, 224781402119, 382099849240, 132616421427, 362591944734, 466959138823, 409934168071, 339928154116, 193358200866, 207175811102, 262398541849, 284198043651, 444528066567, 84848214023, 188528328716, 515733717085, 205141245963, 412360966151, 451754590215, 469648736280, 83510820898, 40154365978, 139534467079, 95097585735]
  | 5 => [137268690951, 179451461734, 208832430117, 415543001095, 12808421433, 37843042363, 219465252904, 409501564943, 308262207528, 333293944910, 52547026968, 115116146690, 147908722695, 237444202517, 530023055364, 122867875866, 180361363503, 297129279499, 272800940036, 292425957459, 312989843486, 468630175749, 496235446313, 288240566298, 266279714870, 274760269860, 340518961182, 395398610985, 427946344474, 437748695044, 234898784323, 411784970297, 47588376592, 19358416903, 327055048752, 499412238398, 531326697479, 338502680627, 133988286488, 156884598813, 386612264964, 475450245219, 144287531015, 159715426307, 225114521604, 515577937954, 135405174791, 379488763911, 158134894599, 77250297937, 112436117528, 436887289860, 466788286468, 45050757139, 226794995781, 296036073474, 302976335973, 486404325424, 317779017754, 470174990369, 147291111449, 195243343897, 254161715256, 401524260878]
  | 6 => [30681202722, 219132526663, 455680196644, 520684896330, 54845571141, 80983687175, 403702611975, 415260278825, 344918261819, 474471923723, 503554441237, 56637194261, 200719401014, 445980409863, 465274142728, 498809634863, 177764565021, 40742289415, 80750641159, 148032913439, 484408295431, 345623822399, 10659823672, 150736273424, 163845046297, 303960293380, 128026214436, 176158146567, 185785843774, 203014668354, 379137949708, 401339318298, 176357638169, 502340386861, 145071800345, 447523979283, 123533131830, 244589396080, 374304997402, 485167005747, 212884979783, 223028248583, 312999870468, 229788811364, 239096496175, 129893597253, 298901569577, 201753100299, 224943931448, 309192949805, 49231364103, 87563370503, 347238694977, 393358213131, 79482585120, 170805559320, 210129321998, 48259792941, 217673957423, 32605732928, 180274724968, 261829689368, 401374380073, 420027433001]
  | 7 => [438196633699, 334980513833, 371804864536, 13549895687, 46489993223, 57607323695, 101641289816, 419173433370, 490416635925, 525906608214, 283936817182, 284102885447, 314614743072, 17867538451, 210470240365, 384882638872, 324754341942, 31997427775, 330350002205, 357592334455, 526023917619, 144935550999, 223913705479, 321521319943, 336133226499, 405895643155, 531610337320, 515567648775, 517081726983, 151854252057, 187132674099, 201740713987, 324157374523, 390884491267, 502490202114, 318058725383, 260143448090, 319747653695, 381853302843, 495777349675, 487653380, 35759783943, 70166642765, 208485089316, 347662712883, 5943459847, 51818463304, 180968751123, 230380929031, 274470469669, 469625405469, 524607225863, 526757265415, 86241902616, 27446542379, 33612300353, 228310974533, 358260539396, 33876803608, 209846140949, 252532031519, 371566706734, 44212355122, 365051969560]
  | _ => []
def Sd1_1_cpT_L6_g1 : Nat → List Nat
  | 0 => [55717789714, 267103109136, 289069662211, 206244610074, 361082388525, 181642264623, 326800048132, 264153989207, 9407823926, 281669140487, 337668866074, 476146171911, 157762584647, 201250439176, 457858678853, 492728811650, 459854708787, 274720555015, 341811265576, 157776019506, 293696831492, 513212743687, 191622873093, 353177763911, 444562014215, 77258096643, 43023597621, 49628381254, 120766070875, 317420142643, 466560876649, 309060829260, 413138812936, 50483626055, 271916204036, 393528082434, 70980796452, 166855704627, 57038274576, 83850035203, 101325996119, 303291432968, 335837003805, 521914286110, 411014660124, 298182508589, 243250626590, 140701401093, 238731526151, 384830013447, 411285127172, 17377656839, 243494158379, 45753106501, 380518858805, 133758451753, 432257761305, 511528665114, 522731192360, 147599917058, 191962021933, 275328073769, 279361159175, 7196049432]
  | 1 => [15101722682, 483459334148, 177021779986, 460852494359, 503048175729, 3345416199, 314046480391, 358287540332, 434877431832, 439209951255, 442287718411, 325784043524, 348629106739, 379799208024, 74639999055, 86397288478, 400272588830, 533734359044, 364946915358, 497625006087, 195077210152, 432718872583, 512801046597, 71615053849, 364068143111, 367373123640, 297166700581, 179915849769, 253970087943, 268069503000, 292641898567, 293463719997, 509255745570, 485329010709, 298024501271, 409216942158, 244739866679, 486029525010, 176089137166, 417378795538, 334443708531, 440568512528, 80045211655, 196391469081, 70326353998, 123766046758, 450216460311, 56295427, 377405833250, 415667912706, 109379387482, 147497943047, 269890879495, 201240150023, 345068535863, 404769407045, 407408803847, 513027932171, 325020155911, 459863949381, 145978294298, 342742859802, 407216717946, 424050360345]
  | 2 => [369697423480, 450120712210, 499672481824, 3847094275, 39517487172, 91142094855, 234672160775, 127882493993, 172252200983, 167822098483, 196356407303, 504506220569, 278930456583, 102313623606, 4376297524, 79358787614, 422152175641, 254183669778, 138619977821, 238568800286, 44126699589, 93220438050, 473526501503, 328868495367, 505093750800, 150432645157, 457404710993, 45812154375, 14323941387, 458725916797, 143389425735, 287292719111, 511981518852, 80709484551, 223499583493, 418879438867, 504154423307, 323960111133, 507573436434, 3169583122, 327980875800, 85366145107, 137331277850, 487019118610, 148057292829, 418368389138, 174240497765, 174837137429, 211751338008, 383269142535, 69507416140, 363166761026, 471832133758, 240003448856, 415627018247, 67541073945, 194273148935, 502829744158, 126887788551, 497337892876, 43220336676, 185253691399, 297612935252, 272400646151]
  | 3 => [117545828403, 353917272115, 441534906392, 466107301959, 95464587266, 286531911710, 397771145245, 490941972487, 25986924547, 111432957963, 324191125511, 434631278599, 255540396039, 317428006953, 1884618803, 384471138385, 255108710436, 263494762609, 383635685383, 392133410873, 38839844871, 93303996442, 146944688135, 209539104786, 219858927623, 254793351192, 266569121844, 145261330468, 326623494163, 436938080261, 233862987801, 282286030905, 375080484871, 528943546393, 9750118405, 139550588931, 305367744519, 150179872864, 427349508174, 109164822554, 149075394567, 61627432979, 108740149255, 314023149575, 421646172244, 521108062242, 344247762982, 39549927447, 244072775687, 307587776515, 307162841114, 367845572632, 424566653016, 46393917447, 132089643049, 152480907335, 394310844441, 132423286852, 417684324354, 441089589253, 4135976967, 86332538964, 216412979241, 1678180382]
  | 4 => [149027618911, 232975630359, 296282554431, 7193493523, 88976261176, 532164771896, 22205825085, 63078334472, 123018805277, 380670771271, 63398412295, 431576711206, 149717843973, 488350089220, 18059034675, 259348693028, 155083735137, 211008553010, 270140375087, 355238084665, 363464097817, 519725318146, 223032442990, 30838751239, 28557770766, 244987002884, 395508514841, 179922927719, 386514681863, 43210047514, 2851012659, 118387703859, 245436186666, 102855344191, 106554851392, 255412404321, 209780473926, 265900589149, 390740705287, 194586411015, 286116347938, 502913171481, 195619848242, 198682673258, 263326269478, 380902703145, 397511229458, 29241049114, 52249624627, 512339542057, 163897409554, 49831280669, 155591966750, 243733299207, 448605913096, 68533747787, 335419080759, 118892724227, 529214603292, 409356140551, 107478908940, 107092508698, 187989164039, 254360223751]
  | 5 => [333691551854, 408487592044, 412197388321, 152617943089, 343546658830, 141721862151, 121844400220, 392523022339, 197900304413, 302777237528, 395275534381, 440943902727, 26723876871, 149410086919, 1069416455, 232456388611, 489907814426, 484135534656, 379573436423, 451444539416, 465360060435, 8467120135, 34553790471, 301802520587, 310922706952, 90663682082, 107429560349, 405348024327, 417674035207, 485857034264, 503369760809, 492851691570, 71137230871, 212780253242, 110271332392, 179868991545, 186243284999, 233852305455, 408654512196, 201653485593, 330967875588, 432936190003, 505768640538, 420968267783, 353582907399, 426713612295, 156015067183, 313001050120, 518159990791, 97510293555, 322159706152, 509300572178, 389188354111, 360968093750, 31528648711, 98570993697, 206780563464, 29920264206, 459467718725, 472966299667, 212312326184, 227284484148, 393765650501, 407007723578]
  | 6 => [398477623303, 511211274281, 276320747583, 463268479031, 517237702681, 46332772356, 82425282579, 352254492691, 394617749603, 79101689863, 16543318023, 298444521586, 54267543559, 337452138612, 270949482508, 414662852633, 64783581229, 486069502049, 489035530274, 75525521419, 185899941921, 117249212430, 212721795079, 483646505029, 343431249946, 460691668999, 23281664062, 439813865547, 64715161673, 199660666891, 364441042962, 514991521833, 65626767397, 191201411076, 243188039687, 273089036295, 155254587395, 205689913351, 336892854279, 471974281219, 492431868033, 42072932409, 87499866119, 190313463842, 456193277976, 460427690055, 513223295039, 448853442684, 417971765293, 326399688722, 277515141157, 66912125002, 204167053371, 280894963741, 328778973191, 167667761189, 309613101081, 110261043207, 169697738852, 513939341368, 99784982599, 139355619356, 152285675523, 185438699601]
  | 7 => [422408749063, 363402428502, 478653382764, 482556837909, 91487141974, 386553085993, 119300620295, 118412148762, 207249080324, 411450146840, 36948410435, 342799417358, 485028528256, 95112134663, 281982926874, 402808766471, 416985448459, 116593459226, 247226302497, 439448109067, 25872433155, 248920866863, 379387052072, 265111470106, 279512219650, 387654942768, 449077051417, 104880734266, 228444471303, 362844586003, 285474488382, 417612890116, 515772055674, 177394417667, 185516556331, 227732946948, 311884382227, 322541256757, 439156342820, 494114111616, 73878863879, 220670984199, 260964089860, 528235626514, 72737030173, 253398155269, 327389282322, 42264756231, 40465465408, 44421087236, 223456657449, 295787364356, 27803058179, 107634360324, 274582929411, 236365873159, 267965104179, 389305008208, 499619594345, 145058234462, 255997181959, 430357938205, 65616478215, 140112691207]
  | _ => []
def Sd1_1_cpT_L6_g2 : Nat → List Nat
  | 0 => [48441589819, 130257649741, 249465012235, 338262622232, 400753885191, 269611892750, 370344394776, 105149366313, 345010339902, 32885178414, 99081060378, 154970947620, 213009694754, 265115598897, 356681056288, 466995642372, 164561289223, 262625689607, 302826192924, 532719665227, 131686072383, 226754560093, 48750460964, 445733535755, 76943523890, 185775161401, 339045580917, 8914862133, 494409285637]
  | _ => []
def Sd1_1_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L6_g0 (c % 8)
  | 1 => Sd1_1_cpT_L6_g1 (c % 8)
  | 2 => Sd1_1_cpT_L6_g2 (c % 8)
  | _ => []
def Sd1_1_cpT_L7_g0 : Nat → List Nat
  | 0 => [298312400920, 473972342825, 452180901895, 495928016947, 6276055070, 161520615431, 67425730601, 170077257856, 178852265991, 355265544254, 400119365756, 310039412747, 456699740167, 69931171847, 423877214336, 506720092235, 542486888455, 35769417753, 91865481353, 417850982468, 453370445831, 576833650756, 19492044807, 41584623630, 162518728758, 461927088262, 230925729799, 26588545031, 135961968647, 227957080151, 567024156747, 132093313155, 353901281287, 488695791623, 155042971735, 373094285404, 468343128071, 514674130993, 115960709155, 468197507097, 513543635068, 111388065806, 232132575235, 253343236144, 305009197063, 352075644952, 519192969353, 472716345373, 238294990889, 534901227579, 537460932741, 350410244137, 439893819498, 573227728903, 457172713547, 39359348760, 218527694871, 510726832152, 587346673671, 275831718012, 344535400455, 40098529346, 149878079513, 181691220027]
  | 1 => [185506594841, 258697920644, 856752135, 76242419737, 127079022667, 583720370183, 143491792944, 271188361223, 603948187714, 51091144772, 411355775001, 86857940999, 388201578503, 401360224281, 450172420173, 252388442119, 577729396761, 449707835399, 97325416552, 343067983897, 345114476555, 354363768900, 390386483249, 131578003503, 301002391570, 536435818583, 208835248139, 4498063493, 48606412807, 166074843195, 394905321609, 149019820039, 389448532055, 478491312133, 157819863173, 222754898059, 274806669446, 379143651354, 389083955301, 602917699602, 131242786845, 410864386078, 104908914723, 358054297662, 427508301886, 446885986358, 318709629052, 467788038212, 542287003666, 606670946352, 140728926215, 188678799494, 32413515880, 237188350018, 386309161014, 35101605895, 189698342987, 212344504444, 272955146270, 507248050223, 44373377038, 141940555904, 404109525033, 143749152793]
  | 2 => [257646264454, 270762836045, 230076121156, 23626645553, 55917215762, 59393441799, 288205897743, 559114682506, 583033487390, 55684104203, 246663413896, 301273513991, 112448503834, 500608925771, 296271740935, 388263051278, 28145483913, 152568070160, 458249142412, 547445014569, 63912280071, 120640766058, 594685788167, 86273622120, 31089754207, 270490599453, 381969891358, 451636363392, 82968576049, 548793155679, 74320576650, 392740405323, 437099167806, 233472065577, 44953436167, 365154664462, 196585062407, 156760539143, 539377139836, 583703592985, 415945261103, 458236624931, 162549334141, 332363989058, 63037112407, 375383982205, 240460824617, 123771224071, 426657775645, 540479389717, 563461619812, 242014421022, 496310812697, 565060632704, 588635176985, 142113767454, 200426717191, 280295309319, 46689615897, 77595082838, 467652968554, 592837148683, 261932974087, 419547447362]
  | 3 => [255865192510, 423481245829, 44979978308, 153464209415, 255416860743, 40527790121, 384327155730, 422238814295, 603174797319, 215722688553, 327348715648, 55685283861, 169929998398, 548943298571, 32971554846, 149028956, 108557893771, 274505924674, 289493876743, 369220911145, 371032653854, 449674739766, 80652730443, 157976559687, 457398616094, 439601332328, 596688502791, 517852430428, 579507978365, 216720343065, 290895888454, 281318785119, 381688610891, 553867280399, 112278110278, 206549090328, 109857800296, 200670838924, 343365320810, 82987974733, 344431198233, 481553809429, 493621542980, 26739998750, 111173042206, 271837167691, 113498652701, 147474612231, 334293499945, 597115535401, 365911408775, 582156313, 574935203911, 412429451397, 539562082311, 578053210119, 32989642823, 85852815367, 123208663106, 575710298119, 448266372, 198085050499, 118523101191, 252438708358]
  | 4 => [293606654027, 591325167668, 160789495838, 288205504519, 49379606580, 141059555335, 580229136391, 331056873497, 418734014511, 262029377543, 547406610507, 223318966296, 449299349643, 154657554568, 351100272727, 555711332486, 302578008197, 347710160903, 250378059868, 266548215815, 58848903263, 233725689904, 328046411817, 443698642974, 204112986199, 320930840583, 347485634614, 43972952071, 542815485967, 460088606738, 475098710057, 498779422745, 130834301029, 513859256456, 172718751806, 331896324162, 540167307330, 100235804702, 302628667416, 501087600665, 238852964359, 380265431117, 381841113220, 577748140062, 590894137472, 4362797131, 122424262663, 230908493831, 314175520905, 456394801201, 556557271110, 93349019655, 172273172575, 173103251463, 432964042767, 101719015431, 439191011369, 416371638279, 574084677662, 112156868674, 570891042841, 254890934279, 257264779305, 312750964777]
  | 5 => [108413779975, 113595056153, 203459592332, 204324077705, 261209325593, 300865028234, 431313190919, 517009178748, 605094281223, 446924914780, 552775974942, 123716829225, 493500039230, 85155053575, 106486235211, 118113894407, 76083626009, 547206135849, 27908178012, 35103637637, 85291368483, 279387373636, 282959347807, 317356900423, 606910742634, 2305425474, 238246166579, 512227147877, 251763621950, 319398543384, 482452308099, 520148025351, 405904818202, 480109395993, 572335390750, 602994769955, 163735207977, 316544909359, 333746864180, 357447827482, 11249516551, 566362636413, 173226918029, 482918531113, 483954720816, 424125989002, 342420488216, 385227096159, 408249106571, 529115512898, 132579655736, 333845626905, 117134327933, 320233078813, 352800931890, 524240879756, 94959763463, 141332447324, 282229735445, 446395514951, 81568530557, 545505476678, 406701342761, 486841647129]
  | 6 => [70529646654, 137368109180, 165489672207, 179482984455, 357319770168, 99478601735, 100528554014, 97135689735, 66656075880, 198991609863, 211987529758, 236903268439, 417839251463, 41990356999, 419264069698, 530335531015, 579816652886, 465484578882, 37871091798, 234880303153, 584359477352, 435987677276, 521835249694, 118096003, 26158694425, 93920690300, 112779591750, 380081995882, 68832002185, 435654033478, 498650382343, 490841440263, 138459021446, 382716215319, 471253581892, 503876354073, 251922874417, 575165759563, 576774668347, 280170790937, 300630212615, 357293490315, 101270487180, 235195465733, 256441712777, 335520399395, 192490569805, 261484838960, 267644108932, 448580091911, 479265357831, 498527174781, 215008215064, 275819986951, 578939584541, 52586217502, 172376391704, 354286370908, 437797388351, 85452128286, 550121570318, 274747490311, 282659520648, 510067474500]
  | 7 => [38828441701, 545048756292, 587745656900, 223968297031, 198106677343, 320145653831, 50557288517, 485241061507, 513552416775, 560891363335, 360727511132, 374909108272, 390374752263, 231656521753, 552352153625, 577644724311, 91612512324, 336535617588, 358914654271, 407021944862, 450878111819, 10406592537, 108271108171, 151789699138, 484451614727, 306560827399, 332373164050, 398030143513, 578966126616, 316885106792, 394893590535, 342407118855, 556870992007, 362071064651, 14925430919, 168179662918, 241081385055, 488926740487, 137197191216, 349503619079, 127407227014, 208859168906, 56444059663, 403029491836, 481946501127, 568526176384, 356254089246, 604292972603, 113050517539, 160397066265, 322238349398, 66573893657, 334792491015, 421115592711, 522874978370, 16764502023, 259179937844, 289763164201, 401687248921, 31921995783, 139011948677, 17555783814, 425634430983, 568060870681]
  | _ => []
def Sd1_1_cpT_L7_g1 : Nat → List Nat
  | 0 => [230064390151, 392811905157, 18055888903, 342560669703, 392041791574, 517584257073, 579306389511, 158676418619, 167165952092, 304084484237, 533996961860, 581612994601, 587863031856, 1275396224, 84118274123, 289431814151, 323771826183, 530611109913, 122015776845, 226474786851, 522103095433, 584542781546, 25128468605, 29160505368, 76044632067, 175066382377, 349790273547, 303066578951, 47748874247, 190223876117, 180219084863, 91583283224, 258986737714, 497757519958, 551501627417, 94415224936, 188885106816, 305779769444, 405404450841, 456772419591, 47938600989, 96818888745, 245977645063, 252435234823, 424145518660, 478011588632, 217956548679, 269397983247, 508335554631, 260805230599, 383051956355, 460690227241, 556020465693, 606977589272, 384330170493, 523197939727, 549425578005, 573352247337, 480734937222, 133810487320, 391977697404, 585006317575, 294773850137, 581656117266]
  | 1 => [39837630471, 322292613188, 357273894980, 482973057054, 42744086594, 159546540057, 226146385925, 399970795588, 207839494248, 240781557801, 299292688519, 524824281113, 308112982141, 374182117451, 307256688774, 481055670279, 503408623693, 542498553951, 59134050374, 204901711978, 282126254204, 439428710435, 92539322434, 327336984583, 506532462641, 594087444617, 27106017287, 118785966110, 489314385923, 94551277618, 423246888990, 479683739788, 154632257560, 542070538335, 588342296583, 511051301001, 99070115896, 325027102806, 400742613040, 583159709737, 329577267225, 566371024903, 239218655373, 396681019441, 420744593433, 134463488086, 147754254377, 268602966046, 139068309515, 156671148100, 485638864983, 1443364889, 361389359155, 187662860312, 401199857801, 4906483774, 358077825031, 389830213707, 255698010178, 315212431488, 343353589789, 82277564431, 561221992472, 420793417832]
  | 2 => [542320492574, 175738716255, 509497966658, 272087973958, 276430782494, 329962946585, 346222100548, 454546489472, 183007838271, 511557828700, 475944124466, 525887930438, 89411944455, 346160627761, 46774550569, 516379705476, 568783142935, 310941974557, 511124308039, 14651883644, 322417197107, 387710517273, 480462962744, 503254483019, 375671357568, 183699177497, 420571054213, 236370657348, 374094430232, 163557867527, 252308291619, 342768353346, 497539481607, 297562603545, 322521006087, 30009917517, 83989037079, 265542565963, 542586699783, 438832463996, 470563094634, 196000022558, 302081441927, 457412837387, 20317339683, 129206648881, 324489969671, 295198195742, 389191434281, 503789125695, 231736082435, 369042063401, 164704878724, 222837997654, 533995323525, 133725487241, 315633762381, 537323569159, 91475542027, 144797991004, 389211619405, 180564787230, 550957088783, 504480464921]
  | 3 => [21538603015, 523585912973, 68577591362, 78243168291, 296283406469, 233672999016, 443494695040, 452246437963, 47625535556, 31513509929, 137252241494, 383461687311, 216107122813, 500192575499, 542656561159, 80818733119, 136093368327, 96526925878, 120298471490, 323363340329, 62747246651, 173614497843, 174086684741, 324252270599, 333643251840, 606356963357, 247192354867, 428128337927, 536612569095, 547175399431, 560617226255, 2545418290, 140612206599, 226388803609, 408935202887, 606008311833, 474763886651, 85095612440, 107789680774, 427305009159, 575308824701, 426669441039, 459511300202, 7064256568, 398684389406, 47530115172, 491153850409, 225782857769, 195373498393, 462152794119, 255266652167, 458033528918, 233722740802, 361747120153, 470971187207, 542683103239, 515397648391, 199892336775, 412906356777, 260579459140, 349659857002, 366265958456, 547201941511, 10250616857]
  | 4 => [378374651952, 413292560471, 514379415620, 537257115714, 20161036337, 155451392007, 188846571595, 414141448199, 486666076175, 61759029343, 188518105118, 357430853639, 147303366663, 174322745379, 596700168227, 553647079494, 24679874697, 99611639947, 150728015896, 234524835843, 529087987787, 65586200623, 59909603343, 331129552937, 400663838727, 66168881280, 95676399646, 428922962020, 587933810739, 35063136342, 223498534919, 459581620254, 118560194684, 154504200197, 526374666381, 159431524393, 201436758093, 378692567047, 405182676999, 423924596747, 312414502987, 372360151164, 59221737513, 229036392459, 446676664386, 168919826536, 353532444713, 358018711686, 119251533839, 412969467970, 559828828293, 494763966488, 510756061209, 578064875624, 555306123267, 233114959921, 444469543045, 240132358277, 429359431750, 229940330531, 312694865927, 519737442311, 82185486442, 108357681159]
  | 5 => [144627400729, 265707126853, 532175061003, 383200722962, 486914916401, 568513855558, 30818304092, 237633798281, 252259467275, 73459040324, 50707234911, 73055600681, 374677831705, 491433754761, 571385905159, 123263516697, 5167841287, 310533488663, 496773365808, 70898221118, 64735674398, 127782354973, 541676077063, 219963457562, 433316954136, 137185460231, 471626678297, 299162861582, 132335730691, 231357481001, 354908241927, 46209630274, 542178213965, 81976426526, 160364691481, 177961959454, 60905029639, 72804597828, 211305037928, 298709352489, 479645335559, 504913002632, 135548829830, 247071834119, 89072205848, 359427080199, 127749586955, 56853594119, 98366390331, 326604554308, 424185561229, 481607221255, 291418996743, 514577662056, 249247760414, 259556245570, 516981325865, 590559182889, 48422912041, 124240593002, 234766401552, 20118896776, 167926300679, 62577967172]
  | 6 => [241862901778, 578075885643, 266910892107, 418807545897, 19766509660, 45994541105, 562142838813, 44189745200, 57461899294, 248973099142, 542138564676, 404034945119, 495661940760, 337626071066, 560123805726, 50513379465, 264394965040, 14389149802, 580760698981, 288703643696, 11261182086, 513544814617, 600252547079, 141385269314, 150728540185, 419890790411, 51035701278, 167024721927, 501988917323]
  | _ => []
def Sd1_1_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L7_g0 (c % 8)
  | 1 => Sd1_1_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_1_cpT_L8 : Nat → List Nat
  | 0 => [15734159900697, 5031083048971, 7901306028073, 15626560208921, 2108541435929, 4929007255563, 5164796084235, 11791363801113, 23040003735563, 767080202251, 4351413649449, 6027826102283, 13973226323979, 18210612707369, 17865437937705, 13247555371019, 19558478577675, 340665303051, 4654723235865, 9238425960459, 19315612975115, 22616713461801, 654796521483]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 3 => Sd1_1_cpT_L3
  | 4 => Sd1_1_cpT_L4
  | 5 => Sd1_1_cpT_L5
  | 6 => Sd1_1_cpT_L6
  | 7 => Sd1_1_cpT_L7
  | 8 => Sd1_1_cpT_L8
  | _ => fun _ => []
def Sd1_1_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 3]
  | _ => []
def Sd1_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 6, 6, 10, 13, 15, 15, 17, 18, 21, 23, 27, 27, 30, 30, 31, 34, 35]
  | _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 5, 9, 15, 15, 16, 16, 18, 20, 22, 25, 26, 29, 32, 33, 36, 39, 40, 40, 40, 42, 44, 46, 47, 48, 48, 51, 53, 55, 57, 58, 61, 65, 67, 70, 74, 77, 80, 82, 82, 83, 84, 87, 88, 91, 94, 94, 96, 98, 100, 103, 103, 104, 106, 108, 111, 114, 115, 120, 122, 123, 127]
  | 1 => [128, 128, 132, 134, 137, 137, 139, 140, 140, 143, 145, 148, 148, 151, 151, 154, 156, 159, 161, 166, 167, 170, 170, 171, 176, 178, 180, 182, 184, 186, 187, 188, 189, 192, 193, 197, 199, 202, 206, 207, 210, 211, 212, 213, 217, 219, 219, 220, 222, 226, 228, 228, 229, 231, 234, 235, 238, 238, 240, 244]
  | _ => []
def Sd1_1_cbT_L6_g0 : Nat → List Nat
  | 0 => [0, 3, 6, 7, 8, 9, 13, 16, 19, 21, 23, 25, 28, 30, 32, 33, 35, 39, 40, 42, 43, 48, 49, 50, 51, 52, 53, 59, 61, 63, 65, 68, 70, 73, 75, 77, 80, 82, 83, 85, 85, 88, 90, 92, 94, 97, 101, 104, 106, 109, 109, 110, 110, 111, 114, 116, 117, 121, 121, 123, 125, 126, 127, 130]
  | 1 => [132, 135, 135, 135, 135, 139, 140, 141, 143, 145, 147, 147, 148, 149, 149, 154, 156, 157, 157, 158, 158, 158, 161, 161, 162, 165, 167, 172, 174, 174, 174, 176, 180, 182, 183, 187, 188, 192, 193, 195, 196, 198, 198, 198, 198, 202, 203, 206, 206, 208, 211, 212, 214, 217, 217, 220, 223, 227, 228, 229, 232, 233, 236, 236]
  | 2 => [238, 241, 242, 244, 245, 248, 252, 254, 255, 255, 256, 258, 259, 260, 260, 263, 264, 265, 266, 269, 270, 273, 275, 278, 280, 282, 283, 284, 288, 291, 294, 299, 302, 302, 303, 304, 309, 311, 312, 312, 316, 317, 318, 319, 324, 328, 328, 329, 330, 335, 338, 338, 343, 344, 350, 352, 352, 353, 357, 358, 362, 363, 366, 367]
  | 3 => [368, 369, 370, 373, 377, 378, 380, 384, 385, 388, 389, 392, 392, 395, 398, 400, 401, 405, 406, 410, 415, 416, 418, 420, 423, 424, 426, 427, 429, 431, 434, 434, 438, 441, 441, 443, 449, 451, 453, 454, 458, 461, 464, 465, 467, 468, 469, 475, 477, 479, 483, 484, 488, 490, 492, 493, 501, 502, 505, 506, 507, 509, 510, 512]
  | 4 => [513, 513, 515, 517, 519, 520, 524, 528, 529, 531, 534, 537, 538, 538, 538, 543, 545, 547, 547, 548, 550, 556, 557, 558, 559, 563, 565, 567, 571, 575, 578, 581, 586, 587, 589, 590, 591, 594, 596, 597, 599, 601, 602, 603, 603, 609, 610, 612, 614, 616, 618, 620, 623, 623, 626, 627, 629, 634, 636, 640, 643, 647, 649, 652]
  | 5 => [653, 654, 655, 657, 658, 660, 661, 663, 665, 667, 668, 670, 673, 677, 679, 681, 684, 686, 687, 690, 693, 694, 694, 695, 698, 700, 702, 703, 704, 708, 712, 712, 716, 718, 720, 723, 724, 726, 728, 731, 734, 737, 738, 741, 742, 743, 745, 745, 750, 751, 754, 754, 757, 757, 757, 761, 764, 764, 765, 767, 771, 772, 774, 777]
  | 6 => [778, 780, 782, 782, 784, 788, 790, 791, 792, 793, 795, 797, 798, 801, 804, 807, 810, 810, 815, 815, 818, 818, 819, 820, 821, 823, 825, 827, 828, 828, 829, 835, 837, 838, 840, 844, 846, 846, 849, 850, 853, 857, 863, 864, 866, 869, 871, 875, 876, 877, 878, 881, 882, 882, 884, 885, 886, 889, 892, 896, 896, 898, 901, 905]
  | 7 => [906, 906, 906, 908, 910, 912, 913, 914, 915, 917, 920, 921, 922, 924, 928, 932, 933, 934, 937, 942, 943, 944, 945, 946, 947, 948, 950, 951, 951, 952, 953, 956, 961, 963, 964, 965, 966, 966, 966, 967, 968, 969, 970, 973, 977, 980, 983, 983, 987, 990, 993, 995, 998, 1000, 1004, 1007, 1008, 1012, 1014, 1015, 1015, 1019, 1021, 1022]
  | _ => []
def Sd1_1_cbT_L6_g1 : Nat → List Nat
  | 0 => [1022, 1024, 1029, 1030, 1031, 1033, 1040, 1043, 1044, 1044, 1045, 1046, 1048, 1051, 1053, 1053]
  | _ => []
def Sd1_1_cbT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cbT_L6_g0 (c % 8)
  | 1 => Sd1_1_cbT_L6_g1 (c % 8)
  | _ => []
def Sd1_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 6, 10, 11, 13, 14, 16, 17, 22, 24, 26, 27, 28, 30, 31, 34, 38, 40, 41, 42, 43, 47, 48, 51, 54, 55, 59, 61, 64, 65, 66, 70, 73, 73, 75, 77, 79, 81, 82, 84, 87, 90, 90, 91, 92, 95, 96, 98, 100, 104, 106, 107, 107, 108, 110, 114, 116, 117, 119, 124, 126]
  | 1 => [127, 128, 130, 131, 131, 133, 137, 140, 142, 144, 148, 151, 152, 155, 156, 156, 158, 161, 162, 164, 164, 165, 166, 168, 170, 172, 174, 175, 179, 183, 186, 187, 190, 192, 194, 194, 197, 201, 203, 205, 205, 206, 207, 207, 214, 217, 219, 221, 221, 223, 224, 225, 225, 226, 228, 228, 231, 231, 232, 233, 235, 237, 238, 242]
  | 2 => [242, 243, 244, 245, 248, 252, 253, 254, 258, 260, 263, 265, 267, 269, 272, 273, 274, 276, 277, 280, 281, 282, 283, 285, 288, 290, 291, 293, 295, 296, 297, 301, 307, 309, 311, 311, 313, 313, 315, 317, 319, 320, 322, 329, 331, 332, 333, 336, 338, 345, 348, 352, 356, 358, 360, 362, 365, 366, 367, 367, 368, 370, 372, 376]
  | 3 => [378, 380, 382, 384, 389, 391, 392, 397, 401, 402, 405, 407, 412, 414, 415, 416, 420, 423, 423, 423, 426, 427, 430, 431, 436, 437, 439, 443, 445, 447, 447, 448, 450, 451, 452, 453, 454, 455, 458, 461, 464, 469, 473, 477, 479, 481, 482, 486, 488, 488, 490, 494, 496, 496, 499, 500, 503, 505, 507, 509, 509, 512, 512, 514]
  | 4 => [519, 520, 525, 530, 531, 534, 539, 540, 542, 543, 543, 547, 552, 558, 561, 561, 566, 567, 568, 570, 571, 574, 576, 578, 580, 584, 584, 588, 590, 594, 596, 596, 598, 598, 602, 605, 608, 609, 611, 612, 612, 615, 616, 618, 618, 621, 624, 627, 629, 630, 631, 634, 637, 639, 641, 642, 643, 645, 647, 648, 650, 652, 652, 654]
  | 5 => [657, 659, 664, 665, 667, 669, 670, 672, 673, 674, 675, 679, 680, 681, 684, 687, 690, 692, 693, 695, 696, 698, 701, 703, 704, 706, 706, 708, 709, 712, 713, 714, 714, 715, 716, 717, 718, 719, 721, 724, 730, 733, 735, 740, 741, 743, 745, 747, 749, 751, 752, 754, 754, 756, 760, 761, 763, 764, 765, 767, 768, 772, 777, 778]
  | 6 => [780, 783, 784, 785, 789, 789, 790, 790, 790, 793, 797, 800, 803, 804, 808, 809, 810, 813, 816, 816, 817, 819, 820, 822, 823, 825, 827, 830, 835, 838, 840, 841, 842, 845, 846, 847, 848, 850, 850, 851, 852, 855, 856, 857, 859, 860, 863, 865, 868, 874, 876, 878, 879, 882, 884, 886, 889, 890, 891, 893, 894, 895, 898, 900]
  | 7 => [903, 906, 907, 909, 911, 913, 914, 915, 915, 916, 919, 922, 922, 922, 922, 925]
  | _ => []
def Sd1_1_cbT_L8 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 7, 8, 9, 9, 14, 15, 17, 22, 23]
  | _ => []
def Sd1_1_cbT : Nat → Nat → List Nat
  | 3 => Sd1_1_cbT_L3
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
  | 0 => checkCutEntry dom_d5_1 roots_d5_1 8 s ws hint
  | 1 => checkCutEntry dom_d17_1 roots_d17_1 7 s ws hint
  | 2 => checkCutEntry dom_d33_33 roots_d33_33 7 s ws hint
  | 3 => checkCutEntry dom_d11_9 roots_d11_9 5 s ws hint
  | 4 => checkCutEntry dom_d35_33 roots_d35_33 5 s ws hint
  | 5 => checkCutEntry dom_d65_1 roots_d65_1 6 s ws hint
  | 6 => checkCutEntry dom_d19_1 roots_d19_1 5 s ws hint
  | 7 => checkCutEntry dom_d25_9 roots_d25_9 5 s ws hint
  | 8 => checkCutEntry dom_d27_9 roots_d27_9 4 s ws hint
  | 9 => checkCutEntry dom_d51_33 roots_d51_33 4 s ws hint
  | 10 => checkCutEntry dom_d97_33 roots_d97_33 5 s ws hint
  | 11 => checkCutEntry dom_d11_3 roots_d11_3 4 s ws hint
  | 12 => checkCutEntry dom_d21_1 roots_d21_1 5 s ws hint
  | 13 => checkCutEntry dom_d7_1 roots_d7_1 5 s ws hint
  | 14 => checkCutEntry dom_d19_3 roots_d19_3 4 s ws hint
  | 15 => checkCutEntry dom_d29_9 roots_d29_9 4 s ws hint
  | 16 => checkCutEntry dom_d41_33 roots_d41_33 4 s ws hint
  | 17 => checkCutEntry dom_d69_1 roots_d69_1 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d27_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d51_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d29_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_1 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z3 : ∀ i, 0 ≤ i → i < 3 → Sd1_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 3) 3 0 = true)
theorem Sd1_1_z4_0 : span (Sd1_1_Z 4) 4 0 = true := by decide +kernel
theorem Sd1_1_z4_1 : span (Sd1_1_Z 4) 4 4 = true := by decide +kernel
theorem Sd1_1_z4_2 : span (Sd1_1_Z 4) 4 8 = true := by decide +kernel
theorem Sd1_1_z4_3 : span (Sd1_1_Z 4) 4 12 = true := by decide +kernel
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 16 → Sd1_1_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_1_z4_0 i (by omega) (by omega) else span_ok Sd1_1_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_1_z4_2 i (by omega) (by omega) else span_ok Sd1_1_z4_3 i (by omega) (by omega)))
theorem Sd1_1_z5_0 : span (Sd1_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_1_z5_1 : span (Sd1_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_1_z5_2 : span (Sd1_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_1_z5_3 : span (Sd1_1_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_1_z5_4 : span (Sd1_1_Z 5) 4 16 = true := by decide +kernel
theorem Sd1_1_z5_5 : span (Sd1_1_Z 5) 4 20 = true := by decide +kernel
theorem Sd1_1_z5_6 : span (Sd1_1_Z 5) 4 24 = true := by decide +kernel
theorem Sd1_1_z5_7 : span (Sd1_1_Z 5) 4 28 = true := by decide +kernel
theorem Sd1_1_z5_8 : span (Sd1_1_Z 5) 4 32 = true := by decide +kernel
theorem Sd1_1_z5_9 : span (Sd1_1_Z 5) 4 36 = true := by decide +kernel
theorem Sd1_1_z5_10 : span (Sd1_1_Z 5) 1 40 = true := by decide +kernel
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 41 → Sd1_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 20 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok Sd1_1_z5_0 i (by omega) (by omega) else span_ok Sd1_1_z5_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok Sd1_1_z5_2 i (by omega) (by omega) else (if h3 : i < 16 then span_ok Sd1_1_z5_3 i (by omega) (by omega) else span_ok Sd1_1_z5_4 i (by omega) (by omega)))) else (if h1 : i < 32 then (if h2 : i < 24 then span_ok Sd1_1_z5_5 i (by omega) (by omega) else (if h3 : i < 28 then span_ok Sd1_1_z5_6 i (by omega) (by omega) else span_ok Sd1_1_z5_7 i (by omega) (by omega))) else (if h2 : i < 36 then span_ok Sd1_1_z5_8 i (by omega) (by omega) else (if h3 : i < 40 then span_ok Sd1_1_z5_9 i (by omega) (by omega) else span_ok Sd1_1_z5_10 i (by omega) (by omega)))))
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
theorem Sd1_1_z6_19 : span (Sd1_1_Z 6) 4 76 = true := by decide +kernel
theorem Sd1_1_z6_20 : span (Sd1_1_Z 6) 4 80 = true := by decide +kernel
theorem Sd1_1_z6_21 : span (Sd1_1_Z 6) 4 84 = true := by decide +kernel
theorem Sd1_1_z6_22 : span (Sd1_1_Z 6) 4 88 = true := by decide +kernel
theorem Sd1_1_z6_23 : span (Sd1_1_Z 6) 4 92 = true := by decide +kernel
theorem Sd1_1_z6_24 : span (Sd1_1_Z 6) 4 96 = true := by decide +kernel
theorem Sd1_1_z6_25 : span (Sd1_1_Z 6) 4 100 = true := by decide +kernel
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 104 → Sd1_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 52 then (if h1 : i < 24 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok Sd1_1_z6_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok Sd1_1_z6_1 i (by omega) (by omega) else span_ok Sd1_1_z6_2 i (by omega) (by omega))) else (if h3 : i < 16 then span_ok Sd1_1_z6_3 i (by omega) (by omega) else (if h4 : i < 20 then span_ok Sd1_1_z6_4 i (by omega) (by omega) else span_ok Sd1_1_z6_5 i (by omega) (by omega)))) else (if h2 : i < 36 then (if h3 : i < 28 then span_ok Sd1_1_z6_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok Sd1_1_z6_7 i (by omega) (by omega) else span_ok Sd1_1_z6_8 i (by omega) (by omega))) else (if h3 : i < 44 then (if h4 : i < 40 then span_ok Sd1_1_z6_9 i (by omega) (by omega) else span_ok Sd1_1_z6_10 i (by omega) (by omega)) else (if h4 : i < 48 then span_ok Sd1_1_z6_11 i (by omega) (by omega) else span_ok Sd1_1_z6_12 i (by omega) (by omega))))) else (if h1 : i < 76 then (if h2 : i < 64 then (if h3 : i < 56 then span_ok Sd1_1_z6_13 i (by omega) (by omega) else (if h4 : i < 60 then span_ok Sd1_1_z6_14 i (by omega) (by omega) else span_ok Sd1_1_z6_15 i (by omega) (by omega))) else (if h3 : i < 68 then span_ok Sd1_1_z6_16 i (by omega) (by omega) else (if h4 : i < 72 then span_ok Sd1_1_z6_17 i (by omega) (by omega) else span_ok Sd1_1_z6_18 i (by omega) (by omega)))) else (if h2 : i < 88 then (if h3 : i < 80 then span_ok Sd1_1_z6_19 i (by omega) (by omega) else (if h4 : i < 84 then span_ok Sd1_1_z6_20 i (by omega) (by omega) else span_ok Sd1_1_z6_21 i (by omega) (by omega))) else (if h3 : i < 96 then (if h4 : i < 92 then span_ok Sd1_1_z6_22 i (by omega) (by omega) else span_ok Sd1_1_z6_23 i (by omega) (by omega)) else (if h4 : i < 100 then span_ok Sd1_1_z6_24 i (by omega) (by omega) else span_ok Sd1_1_z6_25 i (by omega) (by omega))))))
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
theorem Sd1_1_z7_26 : span (Sd1_1_Z 7) 4 104 = true := by decide +kernel
theorem Sd1_1_z7_27 : span (Sd1_1_Z 7) 4 108 = true := by decide +kernel
theorem Sd1_1_z7_28 : span (Sd1_1_Z 7) 2 112 = true := by decide +kernel
theorem Sd1_1_z7 : ∀ i, 0 ≤ i → i < 114 → Sd1_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 56 then (if h1 : i < 28 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok Sd1_1_z7_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok Sd1_1_z7_1 i (by omega) (by omega) else span_ok Sd1_1_z7_2 i (by omega) (by omega))) else (if h3 : i < 20 then (if h4 : i < 16 then span_ok Sd1_1_z7_3 i (by omega) (by omega) else span_ok Sd1_1_z7_4 i (by omega) (by omega)) else (if h4 : i < 24 then span_ok Sd1_1_z7_5 i (by omega) (by omega) else span_ok Sd1_1_z7_6 i (by omega) (by omega)))) else (if h2 : i < 40 then (if h3 : i < 32 then span_ok Sd1_1_z7_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_1_z7_8 i (by omega) (by omega) else span_ok Sd1_1_z7_9 i (by omega) (by omega))) else (if h3 : i < 48 then (if h4 : i < 44 then span_ok Sd1_1_z7_10 i (by omega) (by omega) else span_ok Sd1_1_z7_11 i (by omega) (by omega)) else (if h4 : i < 52 then span_ok Sd1_1_z7_12 i (by omega) (by omega) else span_ok Sd1_1_z7_13 i (by omega) (by omega))))) else (if h1 : i < 84 then (if h2 : i < 68 then (if h3 : i < 60 then span_ok Sd1_1_z7_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok Sd1_1_z7_15 i (by omega) (by omega) else span_ok Sd1_1_z7_16 i (by omega) (by omega))) else (if h3 : i < 76 then (if h4 : i < 72 then span_ok Sd1_1_z7_17 i (by omega) (by omega) else span_ok Sd1_1_z7_18 i (by omega) (by omega)) else (if h4 : i < 80 then span_ok Sd1_1_z7_19 i (by omega) (by omega) else span_ok Sd1_1_z7_20 i (by omega) (by omega)))) else (if h2 : i < 100 then (if h3 : i < 92 then (if h4 : i < 88 then span_ok Sd1_1_z7_21 i (by omega) (by omega) else span_ok Sd1_1_z7_22 i (by omega) (by omega)) else (if h4 : i < 96 then span_ok Sd1_1_z7_23 i (by omega) (by omega) else span_ok Sd1_1_z7_24 i (by omega) (by omega))) else (if h3 : i < 108 then (if h4 : i < 104 then span_ok Sd1_1_z7_25 i (by omega) (by omega) else span_ok Sd1_1_z7_26 i (by omega) (by omega)) else (if h4 : i < 112 then span_ok Sd1_1_z7_27 i (by omega) (by omega) else span_ok Sd1_1_z7_28 i (by omega) (by omega))))))
theorem Sd1_1_z8_0 : span (Sd1_1_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_1_z8_1 : span (Sd1_1_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_1_z8_2 : span (Sd1_1_Z 8) 4 8 = true := by decide +kernel
theorem Sd1_1_z8_3 : span (Sd1_1_Z 8) 4 12 = true := by decide +kernel
theorem Sd1_1_z8_4 : span (Sd1_1_Z 8) 4 16 = true := by decide +kernel
theorem Sd1_1_z8_5 : span (Sd1_1_Z 8) 1 20 = true := by decide +kernel
theorem Sd1_1_z8 : ∀ i, 0 ≤ i → i < 21 → Sd1_1_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_1_z8_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_1_z8_1 i (by omega) (by omega) else span_ok Sd1_1_z8_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok Sd1_1_z8_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok Sd1_1_z8_4 i (by omega) (by omega) else span_ok Sd1_1_z8_5 i (by omega) (by omega))))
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
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 74, 75)] (by decide +kernel) (by decide +kernel) low_d1_1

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 14]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_114070__k11_aux

theorem PEqualNP.Outside.V_meta_114070__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515992416128642713590431744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515992416128642713590431744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_114070__k11_aux.upper, PEqualNP.Outside.V_meta_114070__k11_aux.lower⟩
