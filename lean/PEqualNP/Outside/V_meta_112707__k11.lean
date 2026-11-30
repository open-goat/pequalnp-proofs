import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112707__k11_aux

def tabT : ℕ := 0xfffffccceaeac0c0 * 2 ^ 64 + 0xff00f000a0000000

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

def dom_d27_10 : Nat := (74766790706176 * 18446744073709551616 + 74766790706176)
set_option maxRecDepth 100000 in
def roots_d27_10 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd27_10_pairsG : List (Nat × Nat) := [(14, 46), (14, 78), (42, 46), (42, 106), (74, 78), (74, 106)]
set_option maxRecDepth 100000 in
def Sd27_10_r1sG : List Nat := [14, 14, 42, 42, 74, 74]
set_option maxRecDepth 100000 in
def Sd27_10_r2sG : List Nat := [46, 78, 46, 106, 78, 106]
def Sd27_10_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd27_10_pool6G : List Nat := []
def Sd27_10_xsM : List Nat := roots_d27_10.map (· &&& dom_d27_10)
def Sd27_10_goalM : Nat := goalT &&& dom_d27_10
def Sd27_10_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd27_10_dictT : Nat → List Nat
  | 0 => [(70368744194048 * 18446744073709551616 + 70368744194048), (74766790688768 * 18446744073709551616 + 74766790688768), (74766790706176 * 18446744073709551616 + 0)]
  | _ => []
def Sd27_10_wireAt (i : Nat) : Nat := (Sd27_10_dictT (i / 64)).getD (i % 64) 0
def Sd27_10_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd27_10_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd27_10_stT : Nat → Nat → List (List Nat)
  | 2 => Sd27_10_stT_L2
  | 3 => Sd27_10_stT_L3
  | _ => fun _ => []
def Sd27_10_SS (s j : Nat) : List Nat := ((Sd27_10_stT s (j / 64)).getD (j % 64) []).map Sd27_10_wireAt
def Sd27_10_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd27_10_SS s j).map (fun w => (w, projBit Sd27_10_r1sG w, projBit Sd27_10_r2sG w))
theorem Sd27_10_SD_eq (s j : Nat) :
    Sd27_10_SD s j = (Sd27_10_SS s j).map (fun w => (w, projBit Sd27_10_r1sG w, projBit Sd27_10_r2sG w)) := rfl
def Sd27_10_htAt (s i : Nat) : Nat := hk 0 (Sd27_10_SS s i)
def Sd27_10_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd27_10_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd27_10_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd27_10_btT : Nat → Nat → List Nat
  | 2 => Sd27_10_btT_L2
  | 3 => Sd27_10_btT_L3
  | _ => fun _ => []
def Sd27_10_btAt (s b : Nat) : Nat := (Sd27_10_btT s (b / 64)).getD (b % 64) 0
def Sd27_10_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd27_10_htAt s) (Sd27_10_NN s) h1 4 (Sd27_10_btAt s (h1 % Sd27_10_BM s))
def Sd27_10_idx (s : Nat) (zs : List Nat) : Nat := Sd27_10_idxH s (hk 0 zs)
def Sd27_10_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd27_10_CM : Nat → Nat
  | _ => 1
def Sd27_10_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd27_10_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd27_10_cbAt (s b : Nat) : Nat := (Sd27_10_cbT s (b / 64)).getD (b % 64) 0
def Sd27_10_cpAt (s i : Nat) : Nat := (Sd27_10_cpT s (i / 64)).getD (i % 64) 0
def Sd27_10_cvAt (k : Nat) : Nat :=
  let e := (Sd27_10_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd27_10_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd27_10_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd27_10_cpAt s) (fun k => Sd27_10_checkCutByIdx s ws (Sd27_10_cvAt k)) (h1 / Sd27_10_CM s) 12
    (Sd27_10_cbAt s (h1 % Sd27_10_CM s)) (Sd27_10_cbAt s (h1 % Sd27_10_CM s + 1))
def Sd27_10_cutHit (s : Nat) (ws : List Nat) : Bool := Sd27_10_cutHitH s (hk 0 ws) ws
theorem Sd27_10_cutHitH_sound {u ys} (h : Sd27_10_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d27_10 Sd27_10_goalM u ys := by
  unfold Sd27_10_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd27_10_checkCutByIdx u ys (Sd27_10_cvAt k) = true := hk1
  unfold Sd27_10_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd27_10_cutHit_sound {u ys} (h : Sd27_10_cutHit u ys = true) : ¬ RunD dom_d27_10 Sd27_10_goalM u ys := Sd27_10_cutHitH_sound h
def Sd27_10_symsG : List (List (Nat × Nat)) := []
theorem Sd27_10_symsG_ok : Sd27_10_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d27_10 == dom_d27_10) && (applyMoves ms Sd27_10_goalM == Sd27_10_goalM)) = true := by decide +kernel
def Sd27_10_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28), (1, 2, 18446744069414584320, 32), (0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28)]
set_option maxRecDepth 100000 in
def Sd27_10_xsG : List Nat := [(70368744194048 * 18446744073709551616 + 70368744194048), (74766790688768 * 18446744073709551616 + 74766790688768), (74766790706176 * 18446744073709551616 + 0)]
def Sd27_10_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd27_10_symsG cz (hk 0 cz)
def Sd27_10_oriC (zs : List Nat) : List Nat := capply dom_d27_10 Sd27_10_goalM (csel (ckeys Sd27_10_xsG Sd27_10_goalM zs) Sd27_10_netG) zs
def Sd27_10_ori (zs : List Nat) : List Nat := Sd27_10_oriP (Sd27_10_oriC zs)
theorem Sd27_10_ori_ok {u ys} (h : RunD dom_d27_10 Sd27_10_goalM u ys) : RunD dom_d27_10 Sd27_10_goalM u (Sd27_10_ori ys) :=
  pickMin_runD 0 (Sd27_10_oriC ys) (capply_runD (csel (ckeys Sd27_10_xsG Sd27_10_goalM ys) Sd27_10_netG) ys h) Sd27_10_symsG (Sd27_10_oriC ys) (hk 0 (Sd27_10_oriC ys)) Sd27_10_symsG_ok (capply_runD (csel (ckeys Sd27_10_xsG Sd27_10_goalM ys) Sd27_10_netG) ys h)
def Sd27_10_Z (s : Nat) := bar dom_d27_10 Sd27_10_goalM Sd27_10_pairsG Sd27_10_r1sG Sd27_10_r2sG Sd27_10_mpG Sd27_10_SD Sd27_10_SS Sd27_10_NN Sd27_10_htAt Sd27_10_idxH Sd27_10_ori 0 Sd27_10_pool6G Sd27_10_cutHitH s
theorem Sd27_10_z0 : ∀ i, 0 ≤ i → i < 0 → Sd27_10_Z 0 i = true := by omega
theorem Sd27_10_z1 : ∀ i, 0 ≤ i → i < 0 → Sd27_10_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_10_z2 : ∀ i, 0 ≤ i → i < 1 → Sd27_10_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd27_10_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_10_z3 : ∀ i, 0 ≤ i → i < 1 → Sd27_10_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd27_10_Z 3) 1 0 = true)
theorem Sd27_10_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd27_10_NN s, Sd27_10_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd27_10_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_10_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_10_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd27_10_z3 i (Nat.zero_le i) hi
def Sd27_10_RootG (s : Nat) : Bool :=
  scr dom_d27_10 Sd27_10_goalM s Sd27_10_pool6G Sd27_10_xsM || Sd27_10_cutHit s (Sd27_10_ori Sd27_10_xsM) || found Sd27_10_SS Sd27_10_NN Sd27_10_idx s (Sd27_10_ori Sd27_10_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd27_10_rootChecked : span Sd27_10_RootG 2 2 = true := by decide +kernel
theorem Sd27_10_proper_failG : ∀ zs ∈ Sd27_10_xsM.sublists, zs ≠ Sd27_10_xsM → unorientedCov Sd27_10_pairsG zs = false := by decide +kernel
theorem Sd27_10_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d27_10 Sd27_10_goalM s Sd27_10_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd27_10_rootChecked s hmin (by omega)
  unfold Sd27_10_RootG at hr
  rw [scr_no Sd27_10_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd27_10_cutHit_sound hcut (Sd27_10_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd27_10_SD_eq (by decide +kernel) Sd27_10_ori_ok Sd27_10_cutHitH_sound Sd27_10_checked s hs _ hf.1 (Run.perm hf.2 (Sd27_10_ori_ok h))
theorem Sd27_10_noCircuit : Lower dom_d27_10 roots_d27_10 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd27_10_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd27_10_proper_failG Sd27_10_noRunFull
theorem low_d27_10 : Lower dom_d27_10 roots_d27_10 goalT 4 := Sd27_10_noCircuit

def dom_d11_10 : Nat := (4899991162510656512 * 18446744073709551616 + 4899991162510656512)
set_option maxRecDepth 100000 in
def roots_d11_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_10 : Lower dom_d11_10 roots_d11_10 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899916395719950336 * 18446744073709551616 + 4899916395719950336), 42, 58)] (by decide +kernel) (by decide +kernel) low_d27_10

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 4899991162510656512), 38, 46)] (by decide +kernel) (by decide +kernel) low_d11_10

def dom_d19_2 : Nat := (75058848482372 * 18446744073709551616 + 75058848482372)
set_option maxRecDepth 100000 in
def roots_d19_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_2 : Lower dom_d19_2 roots_d19_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((74766790706176 * 18446744073709551616 + 74766790706176), 38, 46)] (by decide +kernel) (by decide +kernel) low_d27_10

def dom_d17_0 : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
set_option maxRecDepth 100000 in
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((75058848482372 * 18446744073709551616 + 75058848482372), 68, 70)] (by decide +kernel) (by decide +kernel) low_d19_2

def dom_d89_72 : Nat := (93458488382720 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d89_72 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def isoMv_d89_72 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30), (14757395258967641292, 62), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
theorem lowT_d89_72 : Lower dom_d27_10 roots_d27_10 (applyMoves isoMv_d89_72 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_10
theorem low_d89_72 : Lower dom_d89_72 roots_d89_72 goalT 4 :=
  lower_iso isoMv_d89_72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d89_72

def dom_d73_72 : Nat := (6124988953138320640 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d73_72 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d73_72 : Lower dom_d73_72 roots_d73_72 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((6124895494649937920 * 18446744073709551616 + 0), 104, 120)] (by decide +kernel) (by decide +kernel) low_d89_72

def dom_d65_64 : Nat := (6148914691236517205 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d65_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_64 : Lower dom_d65_64 roots_d65_64 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((6124988953138320640 * 18446744073709551616 + 0), 100, 108)] (by decide +kernel) (by decide +kernel) low_d73_72

def dom_d37_32 : Nat := (361700864106168320 * 18446744073709551616 + 361700864106168320)
set_option maxRecDepth 100000 in
def roots_d37_32 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd37_32_pairsG : List (Nat × Nat) := [(34, 98), (40, 56), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (96, 98), (96, 112), (104, 106), (104, 120)]
set_option maxRecDepth 100000 in
def Sd37_32_r1sG : List Nat := [34, 40, 42, 42, 48, 48, 50, 50, 96, 96, 104, 104]
set_option maxRecDepth 100000 in
def Sd37_32_r2sG : List Nat := [98, 56, 58, 106, 56, 112, 58, 114, 98, 112, 106, 120]
def Sd37_32_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd37_32_pool6G : List Nat := []
def Sd37_32_xsM : List Nat := roots_d37_32.map (· &&& dom_d37_32)
def Sd37_32_goalM : Nat := goalT &&& dom_d37_32
def Sd37_32_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd37_32_dictT : Nat → List Nat
  | 0 => [(289360691284934656 * 18446744073709551616 + 289360691284934656), (360293467747778560 * 18446744073709551616 + 360293467747778560), (361695345073192960 * 18446744073709551616 + 361695345073192960), (361700864106168320 * 18446744073709551616 + 0)]
  | _ => []
def Sd37_32_wireAt (i : Nat) : Nat := (Sd37_32_dictT (i / 64)).getD (i % 64) 0
def Sd37_32_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd37_32_stT : Nat → Nat → List (List Nat)
  | 3 => Sd37_32_stT_L3
  | _ => fun _ => []
def Sd37_32_SS (s j : Nat) : List Nat := ((Sd37_32_stT s (j / 64)).getD (j % 64) []).map Sd37_32_wireAt
def Sd37_32_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd37_32_SS s j).map (fun w => (w, projBit Sd37_32_r1sG w, projBit Sd37_32_r2sG w))
theorem Sd37_32_SD_eq (s j : Nat) :
    Sd37_32_SD s j = (Sd37_32_SS s j).map (fun w => (w, projBit Sd37_32_r1sG w, projBit Sd37_32_r2sG w)) := rfl
def Sd37_32_htAt (s i : Nat) : Nat := hk 0 (Sd37_32_SS s i)
def Sd37_32_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd37_32_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd37_32_btT : Nat → Nat → List Nat
  | 3 => Sd37_32_btT_L3
  | _ => fun _ => []
def Sd37_32_btAt (s b : Nat) : Nat := (Sd37_32_btT s (b / 64)).getD (b % 64) 0
def Sd37_32_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd37_32_htAt s) (Sd37_32_NN s) h1 4 (Sd37_32_btAt s (h1 % Sd37_32_BM s))
def Sd37_32_idx (s : Nat) (zs : List Nat) : Nat := Sd37_32_idxH s (hk 0 zs)
def Sd37_32_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd37_32_CM : Nat → Nat
  | _ => 1
def Sd37_32_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd37_32_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd37_32_cbAt (s b : Nat) : Nat := (Sd37_32_cbT s (b / 64)).getD (b % 64) 0
def Sd37_32_cpAt (s i : Nat) : Nat := (Sd37_32_cpT s (i / 64)).getD (i % 64) 0
def Sd37_32_cvAt (k : Nat) : Nat :=
  let e := (Sd37_32_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd37_32_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd37_32_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd37_32_cpAt s) (fun k => Sd37_32_checkCutByIdx s ws (Sd37_32_cvAt k)) (h1 / Sd37_32_CM s) 12
    (Sd37_32_cbAt s (h1 % Sd37_32_CM s)) (Sd37_32_cbAt s (h1 % Sd37_32_CM s + 1))
def Sd37_32_cutHit (s : Nat) (ws : List Nat) : Bool := Sd37_32_cutHitH s (hk 0 ws) ws
theorem Sd37_32_cutHitH_sound {u ys} (h : Sd37_32_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d37_32 Sd37_32_goalM u ys := by
  unfold Sd37_32_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd37_32_checkCutByIdx u ys (Sd37_32_cvAt k) = true := hk1
  unfold Sd37_32_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd37_32_cutHit_sound {u ys} (h : Sd37_32_cutHit u ys = true) : ¬ RunD dom_d37_32 Sd37_32_goalM u ys := Sd37_32_cutHitH_sound h
def Sd37_32_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (18446462603027742720, 48)]]
theorem Sd37_32_symsG_ok : Sd37_32_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d37_32 == dom_d37_32) && (applyMoves ms Sd37_32_goalM == Sd37_32_goalM)) = true := by decide +kernel
def Sd37_32_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd37_32_xsG : List Nat := []
def Sd37_32_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd37_32_symsG cz (hk 0 cz)
def Sd37_32_oriC (zs : List Nat) : List Nat := capply dom_d37_32 Sd37_32_goalM (csel (ckeys Sd37_32_xsG Sd37_32_goalM zs) Sd37_32_netG) zs
def Sd37_32_ori (zs : List Nat) : List Nat := Sd37_32_oriP (Sd37_32_oriC zs)
theorem Sd37_32_ori_ok {u ys} (h : RunD dom_d37_32 Sd37_32_goalM u ys) : RunD dom_d37_32 Sd37_32_goalM u (Sd37_32_ori ys) :=
  pickMin_runD 0 (Sd37_32_oriC ys) (capply_runD (csel (ckeys Sd37_32_xsG Sd37_32_goalM ys) Sd37_32_netG) ys h) Sd37_32_symsG (Sd37_32_oriC ys) (hk 0 (Sd37_32_oriC ys)) Sd37_32_symsG_ok (capply_runD (csel (ckeys Sd37_32_xsG Sd37_32_goalM ys) Sd37_32_netG) ys h)
def Sd37_32_Z (s : Nat) := bar dom_d37_32 Sd37_32_goalM Sd37_32_pairsG Sd37_32_r1sG Sd37_32_r2sG Sd37_32_mpG Sd37_32_SD Sd37_32_SS Sd37_32_NN Sd37_32_htAt Sd37_32_idxH Sd37_32_ori 0 Sd37_32_pool6G Sd37_32_cutHitH s
theorem Sd37_32_z0 : ∀ i, 0 ≤ i → i < 0 → Sd37_32_Z 0 i = true := by omega
theorem Sd37_32_z1 : ∀ i, 0 ≤ i → i < 0 → Sd37_32_Z 1 i = true := by omega
theorem Sd37_32_z2 : ∀ i, 0 ≤ i → i < 0 → Sd37_32_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd37_32_z3 : ∀ i, 0 ≤ i → i < 1 → Sd37_32_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd37_32_Z 3) 1 0 = true)
theorem Sd37_32_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd37_32_NN s, Sd37_32_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd37_32_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_32_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_32_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_32_z3 i (Nat.zero_le i) hi
def Sd37_32_RootG (s : Nat) : Bool :=
  scr dom_d37_32 Sd37_32_goalM s Sd37_32_pool6G Sd37_32_xsM || Sd37_32_cutHit s (Sd37_32_ori Sd37_32_xsM) || found Sd37_32_SS Sd37_32_NN Sd37_32_idx s (Sd37_32_ori Sd37_32_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd37_32_rootChecked : span Sd37_32_RootG 1 3 = true := by decide +kernel
theorem Sd37_32_proper_failG : ∀ zs ∈ Sd37_32_xsM.sublists, zs ≠ Sd37_32_xsM → unorientedCov Sd37_32_pairsG zs = false := by decide +kernel
theorem Sd37_32_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d37_32 Sd37_32_goalM s Sd37_32_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd37_32_rootChecked s hmin (by omega)
  unfold Sd37_32_RootG at hr
  rw [scr_no Sd37_32_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd37_32_cutHit_sound hcut (Sd37_32_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd37_32_SD_eq (by decide +kernel) Sd37_32_ori_ok Sd37_32_cutHitH_sound Sd37_32_checked s hs _ hf.1 (Run.perm hf.2 (Sd37_32_ori_ok h))
theorem Sd37_32_noCircuit : Lower dom_d37_32 roots_d37_32 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd37_32_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd37_32_proper_failG Sd37_32_noRunFull
theorem low_d37_32 : Lower dom_d37_32 roots_d37_32 goalT 4 := Sd37_32_noCircuit

def dom_d5_0 : Nat := (361700864190383365 * 18446744073709551616 + 361700864190383365)
set_option maxRecDepth 100000 in
def roots_d5_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_0 : Lower dom_d5_0 roots_d5_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((361700864106168320 * 18446744073709551616 + 361700864106168320), 24, 56)] (by decide +kernel) (by decide +kernel) low_d37_32

def dom_d21_20 : Nat := (5787125522518507520 * 18446744073709551616 + 5787125522518507520)
set_option maxRecDepth 100000 in
def roots_d21_20 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd21_20_pairsG : List (Nat × Nat) := [(22, 86), (28, 60), (30, 62), (30, 94), (52, 60), (52, 116), (54, 62), (54, 118), (84, 86), (84, 116), (92, 94), (92, 124)]
set_option maxRecDepth 100000 in
def Sd21_20_r1sG : List Nat := [22, 28, 30, 30, 52, 52, 54, 54, 84, 84, 92, 92]
set_option maxRecDepth 100000 in
def Sd21_20_r2sG : List Nat := [86, 60, 62, 94, 60, 116, 62, 118, 86, 116, 94, 124]
def Sd21_20_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd21_20_pool6G : List Nat := []
def Sd21_20_xsM : List Nat := roots_d21_20.map (· &&& dom_d21_20)
def Sd21_20_goalM : Nat := goalT &&& dom_d21_20
def Sd21_20_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd21_20_dictT : Nat → List Nat
  | 0 => [(4629700418014806016 * 18446744073709551616 + 4629700418014806016), (5764607524376412160 * 18446744073709551616 + 5764607524376412160), (5787125521171087360 * 18446744073709551616 + 5787125521171087360), (5787125522518507520 * 18446744073709551616 + 0)]
  | _ => []
def Sd21_20_wireAt (i : Nat) : Nat := (Sd21_20_dictT (i / 64)).getD (i % 64) 0
def Sd21_20_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd21_20_stT : Nat → Nat → List (List Nat)
  | 3 => Sd21_20_stT_L3
  | _ => fun _ => []
def Sd21_20_SS (s j : Nat) : List Nat := ((Sd21_20_stT s (j / 64)).getD (j % 64) []).map Sd21_20_wireAt
def Sd21_20_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd21_20_SS s j).map (fun w => (w, projBit Sd21_20_r1sG w, projBit Sd21_20_r2sG w))
theorem Sd21_20_SD_eq (s j : Nat) :
    Sd21_20_SD s j = (Sd21_20_SS s j).map (fun w => (w, projBit Sd21_20_r1sG w, projBit Sd21_20_r2sG w)) := rfl
def Sd21_20_htAt (s i : Nat) : Nat := hk 0 (Sd21_20_SS s i)
def Sd21_20_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd21_20_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd21_20_btT : Nat → Nat → List Nat
  | 3 => Sd21_20_btT_L3
  | _ => fun _ => []
def Sd21_20_btAt (s b : Nat) : Nat := (Sd21_20_btT s (b / 64)).getD (b % 64) 0
def Sd21_20_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd21_20_htAt s) (Sd21_20_NN s) h1 4 (Sd21_20_btAt s (h1 % Sd21_20_BM s))
def Sd21_20_idx (s : Nat) (zs : List Nat) : Nat := Sd21_20_idxH s (hk 0 zs)
def Sd21_20_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd21_20_CM : Nat → Nat
  | _ => 1
def Sd21_20_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd21_20_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd21_20_cbAt (s b : Nat) : Nat := (Sd21_20_cbT s (b / 64)).getD (b % 64) 0
def Sd21_20_cpAt (s i : Nat) : Nat := (Sd21_20_cpT s (i / 64)).getD (i % 64) 0
def Sd21_20_cvAt (k : Nat) : Nat :=
  let e := (Sd21_20_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd21_20_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd21_20_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd21_20_cpAt s) (fun k => Sd21_20_checkCutByIdx s ws (Sd21_20_cvAt k)) (h1 / Sd21_20_CM s) 12
    (Sd21_20_cbAt s (h1 % Sd21_20_CM s)) (Sd21_20_cbAt s (h1 % Sd21_20_CM s + 1))
def Sd21_20_cutHit (s : Nat) (ws : List Nat) : Bool := Sd21_20_cutHitH s (hk 0 ws) ws
theorem Sd21_20_cutHitH_sound {u ys} (h : Sd21_20_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d21_20 Sd21_20_goalM u ys := by
  unfold Sd21_20_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd21_20_checkCutByIdx u ys (Sd21_20_cvAt k) = true := hk1
  unfold Sd21_20_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd21_20_cutHit_sound {u ys} (h : Sd21_20_cutHit u ys = true) : ¬ RunD dom_d21_20 Sd21_20_goalM u ys := Sd21_20_cutHitH_sound h
def Sd21_20_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (18446744069414584320, 32)]]
theorem Sd21_20_symsG_ok : Sd21_20_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d21_20 == dom_d21_20) && (applyMoves ms Sd21_20_goalM == Sd21_20_goalM)) = true := by decide +kernel
def Sd21_20_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd21_20_xsG : List Nat := []
def Sd21_20_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd21_20_symsG cz (hk 0 cz)
def Sd21_20_oriC (zs : List Nat) : List Nat := capply dom_d21_20 Sd21_20_goalM (csel (ckeys Sd21_20_xsG Sd21_20_goalM zs) Sd21_20_netG) zs
def Sd21_20_ori (zs : List Nat) : List Nat := Sd21_20_oriP (Sd21_20_oriC zs)
theorem Sd21_20_ori_ok {u ys} (h : RunD dom_d21_20 Sd21_20_goalM u ys) : RunD dom_d21_20 Sd21_20_goalM u (Sd21_20_ori ys) :=
  pickMin_runD 0 (Sd21_20_oriC ys) (capply_runD (csel (ckeys Sd21_20_xsG Sd21_20_goalM ys) Sd21_20_netG) ys h) Sd21_20_symsG (Sd21_20_oriC ys) (hk 0 (Sd21_20_oriC ys)) Sd21_20_symsG_ok (capply_runD (csel (ckeys Sd21_20_xsG Sd21_20_goalM ys) Sd21_20_netG) ys h)
def Sd21_20_Z (s : Nat) := bar dom_d21_20 Sd21_20_goalM Sd21_20_pairsG Sd21_20_r1sG Sd21_20_r2sG Sd21_20_mpG Sd21_20_SD Sd21_20_SS Sd21_20_NN Sd21_20_htAt Sd21_20_idxH Sd21_20_ori 0 Sd21_20_pool6G Sd21_20_cutHitH s
theorem Sd21_20_z0 : ∀ i, 0 ≤ i → i < 0 → Sd21_20_Z 0 i = true := by omega
theorem Sd21_20_z1 : ∀ i, 0 ≤ i → i < 0 → Sd21_20_Z 1 i = true := by omega
theorem Sd21_20_z2 : ∀ i, 0 ≤ i → i < 0 → Sd21_20_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd21_20_z3 : ∀ i, 0 ≤ i → i < 1 → Sd21_20_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd21_20_Z 3) 1 0 = true)
theorem Sd21_20_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd21_20_NN s, Sd21_20_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd21_20_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_20_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_20_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_20_z3 i (Nat.zero_le i) hi
def Sd21_20_RootG (s : Nat) : Bool :=
  scr dom_d21_20 Sd21_20_goalM s Sd21_20_pool6G Sd21_20_xsM || Sd21_20_cutHit s (Sd21_20_ori Sd21_20_xsM) || found Sd21_20_SS Sd21_20_NN Sd21_20_idx s (Sd21_20_ori Sd21_20_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd21_20_rootChecked : span Sd21_20_RootG 1 3 = true := by decide +kernel
theorem Sd21_20_proper_failG : ∀ zs ∈ Sd21_20_xsM.sublists, zs ≠ Sd21_20_xsM → unorientedCov Sd21_20_pairsG zs = false := by decide +kernel
theorem Sd21_20_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d21_20 Sd21_20_goalM s Sd21_20_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd21_20_rootChecked s hmin (by omega)
  unfold Sd21_20_RootG at hr
  rw [scr_no Sd21_20_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd21_20_cutHit_sound hcut (Sd21_20_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd21_20_SD_eq (by decide +kernel) Sd21_20_ori_ok Sd21_20_cutHitH_sound Sd21_20_checked s hs _ hf.1 (Run.perm hf.2 (Sd21_20_ori_ok h))
theorem Sd21_20_noCircuit : Lower dom_d21_20 roots_d21_20 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd21_20_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd21_20_proper_failG Sd21_20_noRunFull
theorem low_d21_20 : Lower dom_d21_20 roots_d21_20 goalT 4 := Sd21_20_noCircuit

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5787125522518507520 * 18446744073709551616 + 5787125522518507520), 100, 116)] (by decide +kernel) (by decide +kernel) low_d21_20

def dom_d35_32 : Nat := (1229782937960972288 * 18446744073709551616 + 1229782937960972288)
set_option maxRecDepth 100000 in
def roots_d35_32 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d35_32 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (18374966859414961920, 56)]
theorem lowT_d35_32 : Lower dom_d37_32 roots_d37_32 (applyMoves isoMv_d35_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d37_32
theorem low_d35_32 : Lower dom_d35_32 roots_d35_32 goalT 4 :=
  lower_iso isoMv_d35_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d35_32

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919131751843889152 * 18446744073709551616 + 4919131751843889152), 96, 98)] (by decide +kernel) (by decide +kernel) low_d35_32

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1229782937960972288 * 18446744073709551616 + 1229782937960972288), 12, 44)] (by decide +kernel) (by decide +kernel) low_d35_32

def dom_d81_64 : Nat := (93823560602965 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d81_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d81_64 : Lower dom_d81_64 roots_d81_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((93458488382720 * 18446744073709551616 + 0), 100, 108)] (by decide +kernel) (by decide +kernel) low_d89_72

def dom_d19_18 : Nat := (4919056694140731392 * 18446744073709551616 + 4919056694140731392)
set_option maxRecDepth 100000 in
def roots_d19_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d19_18 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d19_18 : Lower dom_d21_20 roots_d21_20 (applyMoves isoMv_d19_18 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d21_20
theorem low_d19_18 : Lower dom_d19_18 roots_d19_18 goalT 4 :=
  lower_iso isoMv_d19_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d19_18

def dom_d17_16 : Nat := (6148820867675914240 * 18446744073709551616 + 6148820867675914240)
set_option maxRecDepth 100000 in
def roots_d17_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_16 : Lower dom_d17_16 roots_d17_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4919056694140731392 * 18446744073709551616 + 4919056694140731392), 84, 86)] (by decide +kernel) (by decide +kernel) low_d19_18

def dom_d73_64 : Nat := (23925738098196565 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d73_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d73_64 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446744069414584320, 32)]
theorem lowT_d73_64 : Lower dom_d37_32 roots_d37_32 (applyMoves isoMv_d73_64 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d37_32
theorem low_d73_64 : Lower dom_d73_64 roots_d73_64 goalT 4 :=
  lower_iso isoMv_d73_64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d73_64

def dom_d9_0 : Nat := (23925738098196565 * 18446744073709551616 + 23925738098196565)
set_option maxRecDepth 100000 in
def roots_d9_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_0 : Lower dom_d9_0 roots_d9_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((23925738098196565 * 18446744073709551616 + 0), 6, 70)] (by decide +kernel) (by decide +kernel) low_d73_64

def dom_d25_8 : Nat := (93458488382720 * 18446744073709551616 + 93458488382720)
set_option maxRecDepth 100000 in
def roots_d25_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_8 : Lower dom_d25_8 roots_d25_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((74766790706176 * 18446744073709551616 + 74766790706176), 76, 78)] (by decide +kernel) (by decide +kernel) low_d27_10

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(6, 70), (12, 44), (14, 46), (14, 78), (22, 86), (24, 56), (26, 58), (28, 60), (30, 62), (30, 94), (34, 98), (36, 44), (38, 46), (38, 102), (40, 44), (40, 56), (42, 46), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 70), (66, 98), (68, 70), (74, 78), (74, 106), (76, 78), (76, 108), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116), (88, 120), (90, 94), (90, 122), (92, 94), (92, 124), (96, 98), (96, 112), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [6, 12, 14, 14, 22, 24, 26, 28, 30, 30, 34, 36, 38, 38, 40, 40, 42, 42, 42, 48, 48, 50, 50, 52, 52, 54, 54, 66, 66, 68, 74, 74, 76, 76, 80, 82, 82, 84, 84, 88, 90, 90, 92, 92, 96, 96, 100, 100, 100, 104, 104, 104]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [70, 44, 46, 78, 86, 56, 58, 60, 62, 94, 98, 44, 46, 102, 44, 56, 46, 58, 106, 56, 112, 58, 114, 60, 116, 62, 118, 70, 98, 70, 78, 106, 78, 108, 112, 86, 114, 86, 116, 120, 94, 122, 94, 124, 98, 112, 102, 108, 116, 106, 108, 120]
def Sd1_0_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 5 => 2
  | 6 => 52
  | 7 => 23
  | 8 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(4919131752989213764 * 18446744073709551616 + 0), (5787213827046133840 * 18446744073709551616 + 5787213827046133840), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148895926524396612 * 18446744073709551616 + 0), (6148895926524396612 * 18446744073709551616 + 6148820867675914240), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (6124988951712235520 * 18446744073709551616 + 6124988951712235520), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148914689804861440 * 18446744073709551616 + 0), (4919131752989213764 * 18446744073709551616 + 4919131752989213764), (6148914691236517205 * 18446744073709551616 + 0), 6148914691236517205, (1431655765 * 18446744073709551616 + 1431655765), (6147507294793912400 * 18446744073709551616 + 6147507294793912400), (1431655765 * 18446744073709551616 + 6148914691236517205), (361700864190383365 * 18446744073709551616 + 361700864190383365), (93823560602965 * 18446744073709551616 + 93823560602965), (6148909170771886080 * 18446744073709551616 + 6148909170771886080), (6076574518398440532 * 18446744073709551616 + 5787213827046133840), (1229782938247303441 * 18446744073709551616 + 1229782938247303441), (6124988953143891285 * 18446744073709551616 + 6124988953143891285), (6148914691152302160 * 18446744073709551616 + 0), (6148891511298015296 * 18446744073709551616 + 6148891511298015296), (4919131752921841728 * 18446744073709551616 + 4919131752921841728), (6148820867675936085 * 18446744073709551616 + 6148820867675936085), (6124988953054433280 * 18446744073709551616 + 6124988953054433280), (6148820866244280320 * 18446744073709551616 + 6148820866244280320), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (6148908828606156800 * 18446744073709551616 + 6148908828606156800), (6148909172203540560 * 18446744073709551616 + 6148909172203540560), (6124988953138298880 * 18446744073709551616 + 6124988953138298880), (6124983455580180480 * 18446744073709551616 + 6124983455580180480), (6148914691152302160 * 18446744073709551616 + 6148914691152302160), (1229782938247303441 * 18446744073709551616 + 6148914691236517205), (23925739524281685 * 18446744073709551616 + 23925739524281685), (93823560581120 * 18446744073709551616 + 93823560581120), (23925738098196565 * 18446744073709551616 + 23925738098196565), (6148914326164275200 * 18446744073709551616 + 6148914326164275200), (5764695485306654720 * 18446744073709551616 + 5764695485306654720), (4919131751843889152 * 18446744073709551616 + 4919131751843889152), (5787213827046133840 * 18446744073709551616 + 0), (6148914691236495360 * 18446744073709551616 + 6148914691236495360), (4629771061636907072 * 18446744073709551616 + 4629771061636907072)]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [0, 1, 6, 7, 8]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[9, 1, 6, 7, 5, 10], [11, 12, 9, 1, 2, 7], [9, 1, 6, 13, 7, 5, 10], [9, 1, 6, 7, 8, 10], [14, 9, 1, 2, 7, 5, 10], [0, 1, 2, 4, 5, 10], [11, 15, 9, 2, 7, 5], [12, 16, 9, 1, 2, 10], [12, 0, 1, 2, 7, 10], [9, 1, 2, 7, 17, 5, 10], [15, 0, 1, 2, 7, 5, 10], [0, 1, 18, 2, 7, 5, 10], [15, 9, 6, 7, 5, 10], [16, 15, 9, 2, 5, 10], [19, 1, 6, 7, 5, 10], [15, 0, 2, 7, 5, 10], [12, 9, 1, 20, 7, 10], [9, 1, 2, 7, 5, 21, 10], [9, 1, 2, 22, 5, 10], [23, 1, 2, 7, 5, 10], [12, 9, 1, 2, 24, 10], [9, 1, 25, 7, 5, 10], [9, 1, 6, 26, 5, 10], [0, 27, 1, 2, 7, 5, 10], [9, 1, 2, 28, 5, 10], [9, 1, 6, 7, 29, 5, 10], [9, 1, 30, 7, 5, 10], [9, 1, 31, 7, 5, 10], [12, 9, 1, 2, 7, 10], [9, 27, 2, 7, 32, 10], [11, 19, 1, 2, 7, 5], [33, 1, 2, 7, 5, 10], [15, 9, 2, 7, 5, 10], [9, 1, 2, 24, 5, 10], [9, 1, 6, 7, 8, 5, 10], [11, 9, 1, 6, 7, 5], [12, 15, 9, 2, 7, 10], [34, 9, 1, 7, 5, 10], [12, 19, 1, 2, 7, 10], [35, 9, 1, 2, 5, 10], [12, 36, 9, 1, 7, 10], [16, 9, 1, 6, 5, 10], [0, 1, 6, 7, 5, 10], [15, 19, 2, 7, 5, 10], [36, 15, 9, 7, 5, 10], [12, 9, 1, 2, 26, 10], [12, 9, 1, 6, 7, 10], [9, 1, 2, 4, 5, 10], [15, 9, 2, 26, 5, 10], [9, 1, 6, 7, 37, 5, 10], [0, 1, 2, 7, 8, 5], [9, 1, 2, 7, 5, 21]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[9, 1, 2, 26, 5, 10], [9, 27, 1, 2, 7, 5, 10], [12, 9, 1, 2, 7, 5, 10], [15, 9, 1, 2, 7, 5, 10], [9, 1, 6, 7, 5, 10], [9, 1, 2, 7, 5, 10], [19, 1, 2, 7, 5, 10], [9, 1, 2, 7, 8, 5, 10], [12, 9, 1, 2, 7, 10], [16, 9, 1, 2, 5, 10], [9, 38, 1, 2, 7, 5, 10], [9, 1, 2, 7, 5, 32, 10], [0, 1, 2, 7, 5, 10], [15, 9, 2, 7, 5, 10], [39, 9, 1, 2, 7, 5, 10], [9, 40, 1, 2, 7, 5, 10], [9, 1, 2, 7, 5, 41, 10], [36, 9, 1, 7, 5, 10], [9, 1, 2, 7, 29, 5, 10], [0, 9, 1, 2, 7, 5, 10], [11, 9, 1, 2, 7, 5], [9, 1, 6, 2, 7, 5, 10], [42, 9, 1, 2, 7, 5, 10]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[9, 1, 2, 7, 5, 10]]
  | _ => []
def Sd1_0_stT : Nat → Nat → List (List Nat)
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
  | 5 => 4
  | 6 => 79
  | 7 => 35
  | 8 => 2
  | _ => 1
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 2]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3, 3, 3, 4, 7, 7, 7, 8, 9, 10, 11, 13, 14, 16, 17, 17, 17, 18, 19, 21, 21, 23, 24, 24, 24, 25, 27, 27, 27, 28, 28, 28, 28, 30, 30, 31, 32, 32, 33, 33, 34, 35, 35, 36, 36, 36, 37, 37, 39, 39, 41, 42, 43, 44, 44, 45, 47, 47, 48, 48]
  | 1 => [48, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 51, 51, 51, 52]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 2, 3, 4, 5, 5, 7, 8, 8, 10, 10, 10, 10, 10, 10, 10, 12, 12, 13, 14, 15, 15, 17, 18, 18, 19, 19, 21, 22, 23, 23]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_btT : Nat → Nat → List Nat
  | 5 => Sd1_0_btT_L5
  | 6 => Sd1_0_btT_L6
  | 7 => Sd1_0_btT_L7
  | 8 => Sd1_0_btT_L8
  | _ => fun _ => []
def Sd1_0_btAt (s b : Nat) : Nat := (Sd1_0_btT s (b / 64)).getD (b % 64) 0
def Sd1_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_0_htAt s) (Sd1_0_NN s) h1 4 (Sd1_0_btAt s (h1 % Sd1_0_BM s))
def Sd1_0_idx (s : Nat) (zs : List Nat) : Nat := Sd1_0_idxH s (hk 0 zs)
def Sd1_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(10, 0), (1, 0), (315649, 0), (4, 0), (1081603, 0), (12, 0), (839909890, 0), (2, 0), (0, 0), (9, 0), (6, 0), (14, 0), (594176, 0), (819456, 0), (819458, 0), (1048834, 0), (7, 0), (790787, 0), (540936, 0), (16648, 0), (803072, 0), (266497, 0), (1359483392, 0), (295170, 0), (295179, 0), (545028, 0), (528644, 0), (13, 0), (819467, 0), (3, 0), (5, 0), (11, 0), (8, 0), (15, 0), (540929, 0), (1097987, 0), (528640, 0), (540930, 0), (819460, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 48
  | 6 => 172
  | 7 => 12
  | _ => 1
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [19554722316289, 7894339092480, 22725627805696, 56223914328066]
  | _ => []
def Sd1_0_cpT_L5 : Nat → List Nat
  | 0 => [845003554826, 3746186985480, 2514671763456, 4384168542212, 5384603041820, 4772327456773, 274898223109, 2171170258954, 3508151451671, 3679990054937, 827960262656, 4799914115088, 1076563542017, 1956448239632, 5616227319810, 2309372182538, 3214699659280, 710702465033, 1680132866048, 2567515799568, 5756581314585, 439024025606, 1421364822016, 3282614943760, 833175814144, 2572261916688, 3144464990230, 4826201718800, 4540866363408, 4693318959114, 1688543756303, 3215392243735, 443949973511, 3943939309572, 115774849028, 1116209348608, 4243234553861, 4301255081984, 1296165437449, 2283459641348, 2607088402432, 3703070392334, 5042921537550, 2682715111424, 3381306261528, 3482286620682, 5433770835968, 151415554053, 478211145736, 1478645645325, 5599251464193, 5810455576576, 5525120221184, 2736897064980, 3737331564558, 4076115591168, 4808453324810, 4814767194112, 4098100297738, 1477582258181, 2206108221457, 5285508939793, 5457897521176, 383361810432]
  | 1 => [2164202536960, 813238452225, 1217364164620, 545662566400, 2985766748181, 1588024377358, 2430684364818, 3721150922760, 3778264432645, 3944550760458, 3948420464645, 5547687542796, 71303561219, 4683015782414, 2348270944260, 5011210043406, 703738740745, 1033105178624, 2419704070160, 511441567753, 3745870774288, 1010921897995, 3300122427395, 2254199455744, 2687082954771, 4250388070427, 1763046260740, 2017359036425, 4536102551573, 133632294912, 4152295030810]
  | _ => []
def Sd1_0_cpT_L6 : Nat → List Nat
  | 0 => [412269281287, 431588638755, 873098510339, 100763762704, 11230314504, 848415621128, 304814882824, 1022053580834, 251406712836, 587713806344, 767113166856, 768146276359, 1136408723464, 1257558179869, 963559817227, 1093260935178, 1282987458568, 406692954128, 1110342107168, 1288350072839, 1303923458056, 313178193934, 1540197974017, 152397611037, 408855838736, 1402969849863, 1528547901447, 1239330390016, 1319329660935, 391613710365, 1042600230926, 1111935549447, 1415007305735, 125159342081, 351081005059, 742862553089, 1114545455105, 1523091505160, 531895549957, 654332788745, 935145832448, 1243102380061, 1371678638109, 1221685149723, 577931313184, 489157427216, 1295824781346, 1343528173576, 388981063714, 201373122575, 782728560644, 1040986734593, 1236719829019, 1579393744909, 477890215965, 480063455240, 1239111696400, 1625051561985, 252704522241, 566054813730, 1373193502721, 398193590282, 434061770765, 10482286593]
  | 1 => [282670268417, 1626362544136, 298740285448, 341832237086, 395023941647, 604757032967, 1016633753601, 6913589277, 109790035976, 148031930375, 1368392400912, 358248218625, 928941080586, 1276912861192, 1124960829447, 1317651742751, 483460251648, 959920668682, 1479967768584, 13335265288, 47987949575, 286863785985, 301309952003, 1001485565957, 154870743048, 701073063937, 757421244427, 883035471877, 1590568943645, 1292365332496, 1562581794817, 578197127171, 1130754211841, 348978216980, 412119531521, 929071235072, 1355129683976, 348430794779, 565910437919, 740120985601, 1324364005379, 1038460715037, 335159033871, 1164266569735, 1115740831773, 1590251618320, 24760680449, 367347761163, 917194735617, 1351270400031, 1544125153309, 1574811271184, 676557160455, 785201692692, 1373499228163, 1612769525791, 71260176413, 699664367624, 722214977539, 485904547855, 1042450481152, 1169631084553, 247283056673, 773206507536]
  | 2 => [18133090333, 289468776464, 1090223079456, 8397848590, 384460390401, 503564271616, 1295620243472, 269574864904, 657172004877, 1164064260128, 63915425799, 1014549315591, 403084017671, 807155204103, 88155160592, 827992113182, 907628380189, 356182786077, 907365515293, 116499873822, 912625565697, 897276051469, 617286926371, 745863184415, 746873290759, 867113500709, 501750038529, 1387017273354, 377980977160, 1128669773839, 41436053533, 1598380769293, 150627680266, 158679695391, 518323503105, 717712719885, 635191492609, 427797381141, 913055416328, 705661304868, 1186368651265, 526082179101, 746981097480, 986513735684, 1267442450462, 865682587678, 1519863267360, 563084722183, 618085023752, 1604574445569, 338095898653, 466672156701, 1308623306759, 313038274580, 1402280673311, 178181242912, 820731576350, 1361747968033, 797071900703, 1319189741576, 587853660175, 1008311926804, 1074612994057, 1182249910302]
  | 3 => [438521692168, 683531304960, 11386552321, 173271744513, 1514005856265, 1317275697167, 1265522442241, 135980253185, 629073969153, 1543386365972, 1598694817822, 1029432279047, 1463353933834, 1123089645597, 1248415973396, 964753489958, 968426848260, 1082556940289, 1433310199816, 636292038663, 748480167946, 1372104359943, 1385808723977, 1543036862465, 276904607749, 735381618693, 1075163627527, 1594418331658, 1057404026909, 1068852641812, 1293337231394, 626230099997, 412645261319, 424307458078, 515636330523, 741379866633, 1327938273312, 756861435911, 186315833345, 285157752833, 932849057799, 1164906266629, 199551746049, 685562462209, 725454946311, 1282166620189, 1513516826658, 357101010951, 7994736641, 30793465885, 772831313936, 228444667904, 242199560208, 797799546909, 1014146203649, 1431223402506, 1346359590919, 133454233608, 694646210576, 543341019137, 622537211933, 936899444747, 1630921883680, 283631091742]
  | 4 => [477670408199, 1157710938115, 1225340026890, 1507931258889, 885715238942, 446263918599, 1214936186896, 1323486609437, 639118671879, 1563180007438, 1203746701321, 1315893411843, 1027995336714, 61017096206, 1014796451841, 1001530130462, 1363185631265, 225283342367, 570277560328, 628044529669, 830901780490, 1067168563207, 1263254634499, 133522587678, 1081927139359, 1542260588547, 1351730855944, 1634195996702, 961334214663, 60483502094, 1191870201857, 950757490718, 796378857502, 1059877158920, 1066634969089, 1516046188549, 689627856925, 817112219649, 1088265322512, 1211207843870, 1269449621508, 63304499230, 771756523551, 1149620125704, 191049236488, 211229016078, 358747078687, 802736111645, 1453690912769, 159560302593, 376779243530, 564144242688, 1101500710941, 1217380483080, 1435734376457, 283073314831, 1046307340298, 96516112393, 1433317146625, 536845287453, 1446907609099, 57715851271, 693635448837, 888190402592]
  | 5 => [565882191879, 1463959879711, 575787696129, 1433067061253, 584005845024, 930937372682, 1416297054215, 119881662474, 485763973128, 1265115856906, 333228802059, 1536749142051, 244871069697, 1017471107102, 1269137539082, 181579415560, 578019786784, 968921841679, 169606512649, 540517662728, 397108314113, 608999374856]
  | _ => []
def Sd1_0_cpT_L7 : Nat → List Nat
  | 0 => [5909193031687, 4111714484225, 9104411852801, 13087128092680, 18025000599581, 4846041694237, 2184365801501, 13370837106695, 5417727754248, 8859219132424, 9160701640733, 14536096219137, 14541873872903, 14571750621185, 10647696637953, 6285478068232, 9826395881475, 15288435277831, 18910391828487, 17449121021959, 18908386754568, 1573657313281, 2219814158344]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 4 => Sd1_0_cpT_L4
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | 7 => Sd1_0_cpT_L7
  | _ => fun _ => []
def Sd1_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 6, 6, 10, 12, 12, 15, 16, 17, 21, 24, 28, 30, 32, 34, 38, 43, 46, 47, 52, 53, 58, 59, 63, 65, 67, 69, 69, 70, 76, 78, 80, 80, 81, 83, 84, 84, 84, 85, 87, 89, 90, 93, 93, 95, 95, 95]
  | _ => []
def Sd1_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 4, 6, 8, 11, 11, 14, 17, 18, 19, 21, 23, 27, 29, 33, 37, 38, 43, 43, 43, 44, 45, 48, 49, 49, 49, 54, 54, 58, 61, 61, 63, 66, 68, 71, 74, 75, 78, 80, 81, 83, 88, 88, 93, 95, 97, 99, 100, 101, 105, 106, 107, 107, 108, 110, 114, 116, 120, 122, 123, 126, 126, 127]
  | 1 => [128, 129, 129, 131, 131, 135, 138, 140, 142, 144, 145, 146, 147, 149, 149, 150, 154, 156, 158, 160, 160, 164, 165, 167, 169, 173, 175, 178, 181, 183, 186, 188, 192, 194, 197, 198, 199, 202, 203, 203, 205, 207, 211, 211, 216, 216, 220, 223, 224, 227, 228, 229, 230, 234, 237, 239, 240, 241, 243, 248, 249, 251, 255, 256]
  | 2 => [260, 261, 264, 266, 268, 269, 271, 273, 279, 282, 284, 285, 287, 288, 291, 292, 293, 297, 300, 301, 301, 304, 305, 311, 311, 312, 313, 315, 315, 317, 317, 318, 320, 321, 322, 324, 327, 330, 331, 332, 335, 338, 340, 341, 342]
  | _ => []
def Sd1_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 3, 5, 6, 8, 9, 14, 15, 16, 19, 21, 23]
  | _ => []
def Sd1_0_cbT : Nat → Nat → List Nat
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
  | 0 => checkCutEntry dom_d3_2 roots_d3_2 6 s ws hint
  | 1 => checkCutEntry dom_d11_10 roots_d11_10 5 s ws hint
  | 2 => checkCutEntry dom_d17_0 roots_d17_0 6 s ws hint
  | 3 => checkCutEntry dom_d65_64 roots_d65_64 6 s ws hint
  | 4 => checkCutEntry dom_d73_72 roots_d73_72 5 s ws hint
  | 5 => checkCutEntry dom_d5_0 roots_d5_0 5 s ws hint
  | 6 => checkCutEntry dom_d5_4 roots_d5_4 5 s ws hint
  | 7 => checkCutEntry dom_d33_32 roots_d33_32 5 s ws hint
  | 8 => checkCutEntry dom_d19_2 roots_d19_2 5 s ws hint
  | 9 => checkCutEntry dom_d3_0 roots_d3_0 5 s ws hint
  | 10 => checkCutEntry dom_d35_32 roots_d35_32 4 s ws hint
  | 11 => checkCutEntry dom_d81_64 roots_d81_64 5 s ws hint
  | 12 => checkCutEntry dom_d37_32 roots_d37_32 4 s ws hint
  | 13 => checkCutEntry dom_d17_16 roots_d17_16 5 s ws hint
  | 14 => checkCutEntry dom_d9_0 roots_d9_0 5 s ws hint
  | 15 => checkCutEntry dom_d25_8 roots_d25_8 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_8 _ hc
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
theorem Sd1_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 3 i = true := by omega
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 2 → Sd1_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 5) 2 0 = true)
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
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 52 → Sd1_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 24 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd1_0_z6_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd1_0_z6_1 i (by omega) (by omega) else span_ok Sd1_0_z6_2 i (by omega) (by omega))) else (if h2 : i < 16 then span_ok Sd1_0_z6_3 i (by omega) (by omega) else (if h3 : i < 20 then span_ok Sd1_0_z6_4 i (by omega) (by omega) else span_ok Sd1_0_z6_5 i (by omega) (by omega)))) else (if h1 : i < 36 then (if h2 : i < 28 then span_ok Sd1_0_z6_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd1_0_z6_7 i (by omega) (by omega) else span_ok Sd1_0_z6_8 i (by omega) (by omega))) else (if h2 : i < 44 then (if h3 : i < 40 then span_ok Sd1_0_z6_9 i (by omega) (by omega) else span_ok Sd1_0_z6_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok Sd1_0_z6_11 i (by omega) (by omega) else span_ok Sd1_0_z6_12 i (by omega) (by omega)))))
theorem Sd1_0_z7_0 : span (Sd1_0_Z 7) 4 0 = true := by decide +kernel
theorem Sd1_0_z7_1 : span (Sd1_0_Z 7) 4 4 = true := by decide +kernel
theorem Sd1_0_z7_2 : span (Sd1_0_Z 7) 4 8 = true := by decide +kernel
theorem Sd1_0_z7_3 : span (Sd1_0_Z 7) 4 12 = true := by decide +kernel
theorem Sd1_0_z7_4 : span (Sd1_0_Z 7) 4 16 = true := by decide +kernel
theorem Sd1_0_z7_5 : span (Sd1_0_Z 7) 3 20 = true := by decide +kernel
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 23 → Sd1_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_0_z7_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_0_z7_1 i (by omega) (by omega) else span_ok Sd1_0_z7_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok Sd1_0_z7_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok Sd1_0_z7_4 i (by omega) (by omega) else span_ok Sd1_0_z7_5 i (by omega) (by omega))))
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

def dom_d15_11 : Nat := (576469548530665472 * 18446744073709551616 + 576469548530665472)
set_option maxRecDepth 100000 in
def roots_d15_11 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_11_pairsG : List (Nat × Nat) := [(27, 59), (27, 91), (43, 59), (43, 107), (75, 91), (75, 107)]
set_option maxRecDepth 100000 in
def Sd15_11_r1sG : List Nat := [27, 27, 43, 43, 75, 75]
set_option maxRecDepth 100000 in
def Sd15_11_r2sG : List Nat := [59, 91, 59, 107, 91, 107]
def Sd15_11_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_11_pool6G : List Nat := []
def Sd15_11_xsM : List Nat := roots_d15_11.map (· &&& dom_d15_11)
def Sd15_11_goalM : Nat := goalT &&& dom_d15_11
def Sd15_11_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_11_dictT : Nat → List Nat
  | 0 => [(576460752437641216 * 18446744073709551616 + 576460752437641216), (576469548396445696 * 18446744073709551616 + 576469548396445696), (576469548530665472 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_11_wireAt (i : Nat) : Nat := (Sd15_11_dictT (i / 64)).getD (i % 64) 0
def Sd15_11_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_11_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_11_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_11_stT_L2
  | 3 => Sd15_11_stT_L3
  | _ => fun _ => []
def Sd15_11_SS (s j : Nat) : List Nat := ((Sd15_11_stT s (j / 64)).getD (j % 64) []).map Sd15_11_wireAt
def Sd15_11_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_11_SS s j).map (fun w => (w, projBit Sd15_11_r1sG w, projBit Sd15_11_r2sG w))
theorem Sd15_11_SD_eq (s j : Nat) :
    Sd15_11_SD s j = (Sd15_11_SS s j).map (fun w => (w, projBit Sd15_11_r1sG w, projBit Sd15_11_r2sG w)) := rfl
def Sd15_11_htAt (s i : Nat) : Nat := hk 0 (Sd15_11_SS s i)
def Sd15_11_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_11_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_11_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_11_btT : Nat → Nat → List Nat
  | 2 => Sd15_11_btT_L2
  | 3 => Sd15_11_btT_L3
  | _ => fun _ => []
def Sd15_11_btAt (s b : Nat) : Nat := (Sd15_11_btT s (b / 64)).getD (b % 64) 0
def Sd15_11_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_11_htAt s) (Sd15_11_NN s) h1 4 (Sd15_11_btAt s (h1 % Sd15_11_BM s))
def Sd15_11_idx (s : Nat) (zs : List Nat) : Nat := Sd15_11_idxH s (hk 0 zs)
def Sd15_11_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_11_CM : Nat → Nat
  | _ => 1
def Sd15_11_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_11_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_11_cbAt (s b : Nat) : Nat := (Sd15_11_cbT s (b / 64)).getD (b % 64) 0
def Sd15_11_cpAt (s i : Nat) : Nat := (Sd15_11_cpT s (i / 64)).getD (i % 64) 0
def Sd15_11_cvAt (k : Nat) : Nat :=
  let e := (Sd15_11_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_11_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_11_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_11_cpAt s) (fun k => Sd15_11_checkCutByIdx s ws (Sd15_11_cvAt k)) (h1 / Sd15_11_CM s) 12
    (Sd15_11_cbAt s (h1 % Sd15_11_CM s)) (Sd15_11_cbAt s (h1 % Sd15_11_CM s + 1))
def Sd15_11_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_11_cutHitH s (hk 0 ws) ws
theorem Sd15_11_cutHitH_sound {u ys} (h : Sd15_11_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_11 Sd15_11_goalM u ys := by
  unfold Sd15_11_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_11_checkCutByIdx u ys (Sd15_11_cvAt k) = true := hk1
  unfold Sd15_11_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_11_cutHit_sound {u ys} (h : Sd15_11_cutHit u ys = true) : ¬ RunD dom_d15_11 Sd15_11_goalM u ys := Sd15_11_cutHitH_sound h
def Sd15_11_symsG : List (List (Nat × Nat)) := []
theorem Sd15_11_symsG_ok : Sd15_11_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_11 == dom_d15_11) && (applyMoves ms Sd15_11_goalM == Sd15_11_goalM)) = true := by decide +kernel
def Sd15_11_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_11_xsG : List Nat := [(576460752437641216 * 18446744073709551616 + 576460752437641216), (576469548396445696 * 18446744073709551616 + 576469548396445696), (576469548530665472 * 18446744073709551616 + 0)]
def Sd15_11_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_11_symsG cz (hk 0 cz)
def Sd15_11_oriC (zs : List Nat) : List Nat := capply dom_d15_11 Sd15_11_goalM (csel (ckeys Sd15_11_xsG Sd15_11_goalM zs) Sd15_11_netG) zs
def Sd15_11_ori (zs : List Nat) : List Nat := Sd15_11_oriP (Sd15_11_oriC zs)
theorem Sd15_11_ori_ok {u ys} (h : RunD dom_d15_11 Sd15_11_goalM u ys) : RunD dom_d15_11 Sd15_11_goalM u (Sd15_11_ori ys) :=
  pickMin_runD 0 (Sd15_11_oriC ys) (capply_runD (csel (ckeys Sd15_11_xsG Sd15_11_goalM ys) Sd15_11_netG) ys h) Sd15_11_symsG (Sd15_11_oriC ys) (hk 0 (Sd15_11_oriC ys)) Sd15_11_symsG_ok (capply_runD (csel (ckeys Sd15_11_xsG Sd15_11_goalM ys) Sd15_11_netG) ys h)
def Sd15_11_Z (s : Nat) := bar dom_d15_11 Sd15_11_goalM Sd15_11_pairsG Sd15_11_r1sG Sd15_11_r2sG Sd15_11_mpG Sd15_11_SD Sd15_11_SS Sd15_11_NN Sd15_11_htAt Sd15_11_idxH Sd15_11_ori 0 Sd15_11_pool6G Sd15_11_cutHitH s
theorem Sd15_11_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_11_Z 0 i = true := by omega
theorem Sd15_11_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_11_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_11_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_11_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_11_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_11_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_11_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_11_Z 3) 1 0 = true)
theorem Sd15_11_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_11_NN s, Sd15_11_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_11_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_11_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_11_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_11_z3 i (Nat.zero_le i) hi
def Sd15_11_RootG (s : Nat) : Bool :=
  scr dom_d15_11 Sd15_11_goalM s Sd15_11_pool6G Sd15_11_xsM || Sd15_11_cutHit s (Sd15_11_ori Sd15_11_xsM) || found Sd15_11_SS Sd15_11_NN Sd15_11_idx s (Sd15_11_ori Sd15_11_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_11_rootChecked : span Sd15_11_RootG 2 2 = true := by decide +kernel
theorem Sd15_11_proper_failG : ∀ zs ∈ Sd15_11_xsM.sublists, zs ≠ Sd15_11_xsM → unorientedCov Sd15_11_pairsG zs = false := by decide +kernel
theorem Sd15_11_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_11 Sd15_11_goalM s Sd15_11_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_11_rootChecked s hmin (by omega)
  unfold Sd15_11_RootG at hr
  rw [scr_no Sd15_11_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_11_cutHit_sound hcut (Sd15_11_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_11_SD_eq (by decide +kernel) Sd15_11_ori_ok Sd15_11_cutHitH_sound Sd15_11_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_11_ori_ok h))
theorem Sd15_11_noCircuit : Lower dom_d15_11 roots_d15_11 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_11_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_11_proper_failG Sd15_11_noRunFull
theorem low_d15_11 : Lower dom_d15_11 roots_d15_11 goalT 4 := Sd15_11_noCircuit

def dom_d43_11 : Nat := (2281736192 * 18446744073709551616 + 2281736192)
set_option maxRecDepth 100000 in
def roots_d43_11 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d43_11 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d43_11 : Lower dom_d15_11 roots_d15_11 (applyMoves isoMv_d43_11 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_11
theorem low_d43_11 : Lower dom_d43_11 roots_d43_11 goalT 4 :=
  lower_iso isoMv_d43_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d43_11

def dom_d75_11 : Nat := 9799982325021313024
set_option maxRecDepth 100000 in
def roots_d75_11 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_11 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28), (17361641481138401520, 60)]
theorem lowT_d75_11 : Lower dom_d15_11 roots_d15_11 (applyMoves isoMv_d75_11 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_11
theorem low_d75_11 : Lower dom_d75_11 roots_d75_11 goalT 4 :=
  lower_iso isoMv_d75_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_11

def dom_d11_11 : Nat := (9799982325021313024 * 18446744073709551616 + 9799982325021313024)
set_option maxRecDepth 100000 in
def roots_d11_11 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd11_11_pairsG : List (Nat × Nat) := [(15, 31), (15, 47), (15, 79), (27, 31), (27, 59), (27, 91), (43, 47), (43, 59), (43, 107), (75, 79), (75, 91), (75, 107)]
set_option maxRecDepth 100000 in
def Sd11_11_r1sG : List Nat := [15, 15, 15, 27, 27, 27, 43, 43, 43, 75, 75, 75]
set_option maxRecDepth 100000 in
def Sd11_11_r2sG : List Nat := [31, 47, 79, 31, 59, 91, 47, 59, 107, 79, 91, 107]
def Sd11_11_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd11_11_pool6G : List Nat := []
def Sd11_11_xsM : List Nat := roots_d11_11.map (· &&& dom_d11_11)
def Sd11_11_goalM : Nat := goalT &&& dom_d11_11
def Sd11_11_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd11_11_dictT : Nat → List Nat
  | 0 => [(9223512776490647552 * 18446744073709551616 + 9223512776490647552), (9799982325021278208 * 18446744073709551616 + 9799982325021278208), (9799982325021313024 * 18446744073709551616 + 9799832791439900672), (9799982325021313024 * 18446744073709551616 + 9799982322739576832), (9799832791439900672 * 18446744073709551616 + 9799832791439900672), (9799982322739576832 * 18446744073709551616 + 9799982322739576832), (9799982325021313024 * 18446744073709551616 + 0), (9799982325021313024 * 18446744073709551616 + 9799982325021278208), (149533581412352 * 18446744073709551616 + 149533581412352), (576469548530665472 * 18446744073709551616 + 576469548530665472), 2281736192]
  | _ => []
def Sd11_11_wireAt (i : Nat) : Nat := (Sd11_11_dictT (i / 64)).getD (i % 64) 0
def Sd11_11_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd11_11_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 2, 3], [0, 4, 5, 6, 7], [8, 9, 5, 6], [10, 0, 4, 5, 6]]
  | _ => []
def Sd11_11_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6], [0, 4, 5, 6, 3], [9, 4, 5, 6]]
  | _ => []
def Sd11_11_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6]]
  | _ => []
def Sd11_11_stT : Nat → Nat → List (List Nat)
  | 3 => Sd11_11_stT_L3
  | 4 => Sd11_11_stT_L4
  | 5 => Sd11_11_stT_L5
  | 6 => Sd11_11_stT_L6
  | _ => fun _ => []
def Sd11_11_SS (s j : Nat) : List Nat := ((Sd11_11_stT s (j / 64)).getD (j % 64) []).map Sd11_11_wireAt
def Sd11_11_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd11_11_SS s j).map (fun w => (w, projBit Sd11_11_r1sG w, projBit Sd11_11_r2sG w))
theorem Sd11_11_SD_eq (s j : Nat) :
    Sd11_11_SD s j = (Sd11_11_SS s j).map (fun w => (w, projBit Sd11_11_r1sG w, projBit Sd11_11_r2sG w)) := rfl
def Sd11_11_htAt (s i : Nat) : Nat := hk 0 (Sd11_11_SS s i)
def Sd11_11_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd11_11_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd11_11_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2, 2, 4]
  | _ => []
def Sd11_11_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 3]
  | _ => []
def Sd11_11_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_11_btT : Nat → Nat → List Nat
  | 3 => Sd11_11_btT_L3
  | 4 => Sd11_11_btT_L4
  | 5 => Sd11_11_btT_L5
  | 6 => Sd11_11_btT_L6
  | _ => fun _ => []
def Sd11_11_btAt (s b : Nat) : Nat := (Sd11_11_btT s (b / 64)).getD (b % 64) 0
def Sd11_11_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd11_11_htAt s) (Sd11_11_NN s) h1 4 (Sd11_11_btAt s (h1 % Sd11_11_BM s))
def Sd11_11_idx (s : Nat) (zs : List Nat) : Nat := Sd11_11_idxH s (hk 0 zs)
def Sd11_11_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (2, 0)]
  | _ => []
def Sd11_11_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd11_11_cpT_L2 : Nat → List Nat
  | 0 => [77159328251904]
  | _ => []
def Sd11_11_cpT_L3 : Nat → List Nat
  | 0 => [41731911122946, 10593094598657, 62731835146240, 82362361249793]
  | _ => []
def Sd11_11_cpT_L4 : Nat → List Nat
  | 0 => [517672992770, 6355856785409, 42703705473024, 55305056681984, 23531535007744, 38674985713665, 24222017650688, 27145371058177]
  | _ => []
def Sd11_11_cpT_L5 : Nat → List Nat
  | 0 => [96687464316929, 138262641704960]
  | _ => []
def Sd11_11_cpT : Nat → Nat → List Nat
  | 2 => Sd11_11_cpT_L2
  | 3 => Sd11_11_cpT_L3
  | 4 => Sd11_11_cpT_L4
  | 5 => Sd11_11_cpT_L5
  | _ => fun _ => []
def Sd11_11_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_11_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 1, 4]
  | _ => []
def Sd11_11_cbT_L4 : Nat → List Nat
  | 0 => [0, 4, 6, 8, 8, 8]
  | _ => []
def Sd11_11_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd11_11_cbT : Nat → Nat → List Nat
  | 2 => Sd11_11_cbT_L2
  | 3 => Sd11_11_cbT_L3
  | 4 => Sd11_11_cbT_L4
  | 5 => Sd11_11_cbT_L5
  | _ => fun _ => []
def Sd11_11_cbAt (s b : Nat) : Nat := (Sd11_11_cbT s (b / 64)).getD (b % 64) 0
def Sd11_11_cpAt (s i : Nat) : Nat := (Sd11_11_cpT s (i / 64)).getD (i % 64) 0
def Sd11_11_cvAt (k : Nat) : Nat :=
  let e := (Sd11_11_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd11_11_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d15_11 roots_d15_11 4 s ws hint
  | 1 => checkCutEntry dom_d43_11 roots_d43_11 4 s ws hint
  | 2 => checkCutEntry dom_d75_11 roots_d75_11 4 s ws hint
  | _ => false
def Sd11_11_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd11_11_cpAt s) (fun k => Sd11_11_checkCutByIdx s ws (Sd11_11_cvAt k)) (h1 / Sd11_11_CM s) 12
    (Sd11_11_cbAt s (h1 % Sd11_11_CM s)) (Sd11_11_cbAt s (h1 % Sd11_11_CM s + 1))
def Sd11_11_cutHit (s : Nat) (ws : List Nat) : Bool := Sd11_11_cutHitH s (hk 0 ws) ws
theorem Sd11_11_cutHitH_sound {u ys} (h : Sd11_11_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d11_11 Sd11_11_goalM u ys := by
  unfold Sd11_11_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd11_11_checkCutByIdx u ys (Sd11_11_cvAt k) = true := hk1
  unfold Sd11_11_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_11 _ hc
  · contradiction
theorem Sd11_11_cutHit_sound {u ys} (h : Sd11_11_cutHit u ys = true) : ¬ RunD dom_d11_11 Sd11_11_goalM u ys := Sd11_11_cutHitH_sound h
def Sd11_11_symsG : List (List (Nat × Nat)) := []
theorem Sd11_11_symsG_ok : Sd11_11_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d11_11 == dom_d11_11) && (applyMoves ms Sd11_11_goalM == Sd11_11_goalM)) = true := by decide +kernel
def Sd11_11_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (2, 3, 18446744069414584320, 32), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd11_11_xsG : List Nat := [(9223512776490647552 * 18446744073709551616 + 9223512776490647552), (9799832791439900672 * 18446744073709551616 + 9799832791439900672), (9799982322739576832 * 18446744073709551616 + 9799982322739576832), (9799982325021313024 * 18446744073709551616 + 0)]
def Sd11_11_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd11_11_symsG cz (hk 0 cz)
def Sd11_11_oriC (zs : List Nat) : List Nat := capply dom_d11_11 Sd11_11_goalM (csel (ckeys Sd11_11_xsG Sd11_11_goalM zs) Sd11_11_netG) zs
def Sd11_11_ori (zs : List Nat) : List Nat := Sd11_11_oriP (Sd11_11_oriC zs)
theorem Sd11_11_ori_ok {u ys} (h : RunD dom_d11_11 Sd11_11_goalM u ys) : RunD dom_d11_11 Sd11_11_goalM u (Sd11_11_ori ys) :=
  pickMin_runD 0 (Sd11_11_oriC ys) (capply_runD (csel (ckeys Sd11_11_xsG Sd11_11_goalM ys) Sd11_11_netG) ys h) Sd11_11_symsG (Sd11_11_oriC ys) (hk 0 (Sd11_11_oriC ys)) Sd11_11_symsG_ok (capply_runD (csel (ckeys Sd11_11_xsG Sd11_11_goalM ys) Sd11_11_netG) ys h)
def Sd11_11_Z (s : Nat) := bar dom_d11_11 Sd11_11_goalM Sd11_11_pairsG Sd11_11_r1sG Sd11_11_r2sG Sd11_11_mpG Sd11_11_SD Sd11_11_SS Sd11_11_NN Sd11_11_htAt Sd11_11_idxH Sd11_11_ori 0 Sd11_11_pool6G Sd11_11_cutHitH s
theorem Sd11_11_z0 : ∀ i, 0 ≤ i → i < 0 → Sd11_11_Z 0 i = true := by omega
theorem Sd11_11_z1 : ∀ i, 0 ≤ i → i < 0 → Sd11_11_Z 1 i = true := by omega
theorem Sd11_11_z2 : ∀ i, 0 ≤ i → i < 0 → Sd11_11_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_11_z3 : ∀ i, 0 ≤ i → i < 1 → Sd11_11_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd11_11_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_11_z4 : ∀ i, 0 ≤ i → i < 4 → Sd11_11_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd11_11_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_11_z5 : ∀ i, 0 ≤ i → i < 3 → Sd11_11_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd11_11_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_11_z6 : ∀ i, 0 ≤ i → i < 1 → Sd11_11_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd11_11_Z 6) 1 0 = true)
theorem Sd11_11_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd11_11_NN s, Sd11_11_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd11_11_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_11_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_11_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_11_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_11_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_11_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_11_z6 i (Nat.zero_le i) hi
def Sd11_11_RootG (s : Nat) : Bool :=
  scr dom_d11_11 Sd11_11_goalM s Sd11_11_pool6G Sd11_11_xsM || Sd11_11_cutHit s (Sd11_11_ori Sd11_11_xsM) || found Sd11_11_SS Sd11_11_NN Sd11_11_idx s (Sd11_11_ori Sd11_11_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_11_rootChecked : span Sd11_11_RootG 4 3 = true := by decide +kernel
theorem Sd11_11_proper_failG : ∀ zs ∈ Sd11_11_xsM.sublists, zs ≠ Sd11_11_xsM → unorientedCov Sd11_11_pairsG zs = false := by decide +kernel
theorem Sd11_11_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d11_11 Sd11_11_goalM s Sd11_11_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd11_11_rootChecked s hmin (by omega)
  unfold Sd11_11_RootG at hr
  rw [scr_no Sd11_11_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd11_11_cutHit_sound hcut (Sd11_11_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd11_11_SD_eq (by decide +kernel) Sd11_11_ori_ok Sd11_11_cutHitH_sound Sd11_11_checked s hs _ hf.1 (Run.perm hf.2 (Sd11_11_ori_ok h))
theorem Sd11_11_noCircuit : Lower dom_d11_11 roots_d11_11 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd11_11_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd11_11_proper_failG Sd11_11_noRunFull
theorem low_d11_11 : Lower dom_d11_11 roots_d11_11 goalT 7 := Sd11_11_noCircuit

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982325021313024 * 18446744073709551616 + 9799982325021313024), 23, 31)] (by decide +kernel) (by decide +kernel) low_d11_11

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 69, 71)] (by decide +kernel) (by decide +kernel) low_d3_3

def dom_d2_2 : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
set_option maxRecDepth 100000 in
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 30, 31)] (by decide +kernel) (by decide +kernel) low_d3_3

def dom_d7_3 : Nat := (578721382704613384 * 18446744073709551616 + 578721382704613384)
set_option maxRecDepth 100000 in
def roots_d7_3 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_3 : Lower dom_d7_3 roots_d7_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((576469548530665472 * 18446744073709551616 + 576469548530665472), 51, 59)] (by decide +kernel) (by decide +kernel) low_d15_11

def dom_d5_1 : Nat := (723401728380766730 * 18446744073709551616 + 723401728380766730)
set_option maxRecDepth 100000 in
def roots_d5_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_1 : Lower dom_d5_1 roots_d5_1 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578721382704613384 * 18446744073709551616 + 578721382704613384), 97, 99)] (by decide +kernel) (by decide +kernel) low_d7_3

def dom_d6_2 : Nat := (868082074056920076 * 18446744073709551616 + 868082074056920076)
set_option maxRecDepth 100000 in
def roots_d6_2 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d6_2 : Lower dom_d6_2 roots_d6_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578721382704613384 * 18446744073709551616 + 578721382704613384), 82, 83)] (by decide +kernel) (by decide +kernel) low_d7_3

def dom_d13_9 : Nat := (720586935663331840 * 18446744073709551616 + 720586935663331840)
set_option maxRecDepth 100000 in
def roots_d13_9 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_9 : Lower dom_d13_9 roots_d13_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((576469548530665472 * 18446744073709551616 + 576469548530665472), 105, 107)] (by decide +kernel) (by decide +kernel) low_d15_11

def dom_d12_8 : Nat := (1080880403494997760 * 18446744073709551616 + 1080880403494997760)
set_option maxRecDepth 100000 in
def roots_d12_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d12_8 : Lower dom_d12_8 roots_d12_8 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((720586935663331840 * 18446744073709551616 + 720586935663331840), 88, 89)] (by decide +kernel) (by decide +kernel) low_d13_9

def dom_d22_16 : Nat := (217017207094444032 * 18446744073709551616 + 217017207094444032)
set_option maxRecDepth 100000 in
def roots_d22_16 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d22_16 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d22_16 : Lower dom_d37_32 roots_d37_32 (applyMoves isoMv_d22_16 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d37_32
theorem low_d22_16 : Lower dom_d22_16 roots_d22_16 goalT 4 :=
  lower_iso isoMv_d22_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d22_16

def dom_d4_0 : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
set_option maxRecDepth 100000 in
def roots_d4_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd4_0_pairsG : List (Nat × Nat) := [(17, 81), (19, 83), (24, 56), (25, 57), (25, 89), (26, 58), (27, 59), (27, 91), (34, 98), (35, 99), (40, 56), (41, 57), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (65, 81), (66, 98), (67, 83), (67, 99), (73, 89), (74, 106), (75, 91), (75, 107), (80, 81), (80, 112), (82, 83), (82, 114), (88, 89), (88, 120), (90, 91), (90, 122), (96, 98), (96, 112), (97, 99), (97, 113), (104, 106), (104, 120), (105, 107), (105, 121)]
set_option maxRecDepth 100000 in
def Sd4_0_r1sG : List Nat := [17, 19, 24, 25, 25, 26, 27, 27, 34, 35, 40, 41, 42, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 65, 66, 67, 67, 73, 74, 75, 75, 80, 80, 82, 82, 88, 88, 90, 90, 96, 96, 97, 97, 104, 104, 105, 105]
set_option maxRecDepth 100000 in
def Sd4_0_r2sG : List Nat := [81, 83, 56, 57, 89, 58, 59, 91, 98, 99, 56, 57, 58, 106, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 81, 98, 83, 99, 89, 106, 91, 107, 81, 112, 83, 114, 89, 120, 91, 122, 98, 112, 99, 113, 106, 120, 107, 121]
def Sd4_0_mpG : Nat := 2 ^ 48 - 1
set_option maxRecDepth 100000 in
def Sd4_0_pool6G : List Nat := []
def Sd4_0_xsM : List Nat := roots_d4_0.map (· &&& dom_d4_0)
def Sd4_0_goalM : Nat := goalT &&& dom_d4_0
def Sd4_0_NN : Nat → Nat
  | 6 => 3
  | 7 => 1
  | _ => 0
def Sd4_0_dictT : Nat → List Nat
  | 0 => [(723401728380766730 * 18446744073709551616 + 723401728380766730), (868082074056920076 * 18446744073709551616 + 868082074056920076), (1080880403494997760 * 18446744073709551616 + 1080880403494997760), (1085086035472220160 * 18446744073709551616 + 0), (1085086035472220160 * 18446744073709551616 + 1085086035472220160), (1085102592318504960 * 18446744073709551616 + 1085102592318504960), (1085102592571150095 * 18446744073709551616 + 0), (868082073854803968 * 18446744073709551616 + 868082073854803968), (252645135 * 18446744073709551616 + 252645135)]
  | _ => []
def Sd4_0_wireAt (i : Nat) : Nat := (Sd4_0_dictT (i / 64)).getD (i % 64) 0
def Sd4_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5, 6], [0, 7, 2, 4, 5, 6], [8, 0, 1, 2, 4, 6]]
  | _ => []
def Sd4_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 4, 5, 6]]
  | _ => []
def Sd4_0_stT : Nat → Nat → List (List Nat)
  | 6 => Sd4_0_stT_L6
  | 7 => Sd4_0_stT_L7
  | _ => fun _ => []
def Sd4_0_SS (s j : Nat) : List Nat := ((Sd4_0_stT s (j / 64)).getD (j % 64) []).map Sd4_0_wireAt
def Sd4_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd4_0_SS s j).map (fun w => (w, projBit Sd4_0_r1sG w, projBit Sd4_0_r2sG w))
theorem Sd4_0_SD_eq (s j : Nat) :
    Sd4_0_SD s j = (Sd4_0_SS s j).map (fun w => (w, projBit Sd4_0_r1sG w, projBit Sd4_0_r2sG w)) := rfl
def Sd4_0_htAt (s i : Nat) : Nat := hk 0 (Sd4_0_SS s i)
def Sd4_0_BM : Nat → Nat
  | 6 => 5
  | 7 => 2
  | _ => 1
def Sd4_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1]
  | _ => []
def Sd4_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd4_0_btT : Nat → Nat → List Nat
  | 6 => Sd4_0_btT_L6
  | 7 => Sd4_0_btT_L7
  | _ => fun _ => []
def Sd4_0_btAt (s b : Nat) : Nat := (Sd4_0_btT s (b / 64)).getD (b % 64) 0
def Sd4_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd4_0_htAt s) (Sd4_0_NN s) h1 4 (Sd4_0_btAt s (h1 % Sd4_0_BM s))
def Sd4_0_idx (s : Nat) (zs : List Nat) : Nat := Sd4_0_idxH s (hk 0 zs)
def Sd4_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(4, 0), (1048833, 0), (3, 0), (786688, 0), (0, 0), (1065218, 0), (1, 0), (2, 0)]
  | _ => []
def Sd4_0_CM : Nat → Nat
  | 5 => 7
  | 6 => 7
  | _ => 1
def Sd4_0_cpT_L5 : Nat → List Nat
  | 0 => [5021034545154, 13460734738436, 4544909410304, 10543224782848, 3870542987264, 4679830667265, 15209804333060, 8700712779779, 9135279308802, 18555303821314, 24519683407877, 28172315066368]
  | _ => []
def Sd4_0_cpT_L6 : Nat → List Nat
  | 0 => [5046096035846, 297021800454, 2128521068551, 4102378749959, 924292481028, 8358399836167, 6170188840964, 15209804333060, 2110574297095, 2803435569154, 3613677715463, 28128181878786]
  | _ => []
def Sd4_0_cpT : Nat → Nat → List Nat
  | 5 => Sd4_0_cpT_L5
  | 6 => Sd4_0_cpT_L6
  | _ => fun _ => []
def Sd4_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 6, 7, 7, 12]
  | _ => []
def Sd4_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 3, 4, 6, 8, 10, 12]
  | _ => []
def Sd4_0_cbT : Nat → Nat → List Nat
  | 5 => Sd4_0_cbT_L5
  | 6 => Sd4_0_cbT_L6
  | _ => fun _ => []
def Sd4_0_cbAt (s b : Nat) : Nat := (Sd4_0_cbT s (b / 64)).getD (b % 64) 0
def Sd4_0_cpAt (s i : Nat) : Nat := (Sd4_0_cpT s (i / 64)).getD (i % 64) 0
def Sd4_0_cvAt (k : Nat) : Nat :=
  let e := (Sd4_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd4_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_1 roots_d5_1 6 s ws hint
  | 1 => checkCutEntry dom_d6_2 roots_d6_2 6 s ws hint
  | 2 => checkCutEntry dom_d12_8 roots_d12_8 6 s ws hint
  | 3 => checkCutEntry dom_d37_32 roots_d37_32 4 s ws hint
  | 4 => checkCutEntry dom_d22_16 roots_d22_16 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d22_16 _ hc
  · contradiction
theorem Sd4_0_cutHit_sound {u ys} (h : Sd4_0_cutHit u ys = true) : ¬ RunD dom_d4_0 Sd4_0_goalM u ys := Sd4_0_cutHitH_sound h
def Sd4_0_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (18446462603027742720, 48)], [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((4294901760 * 18446744073709551616 + 4294901760), 16)], [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), (18446462603027742720, 48), ((4294901760 * 18446744073709551616 + 4294901760), 16)], [((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((4294901760 * 18446744073709551616 + 4294901760), 16), (18446462603027742720, 48)], [((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), (18446744069414584320, 32)]]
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
theorem Sd4_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 3 i = true := by omega
theorem Sd4_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 4 i = true := by omega
theorem Sd4_0_z5 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_z6 : ∀ i, 0 ≤ i → i < 3 → Sd4_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd4_0_Z 6) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_z7 : ∀ i, 0 ≤ i → i < 1 → Sd4_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd4_0_Z 7) 1 0 = true)
theorem Sd4_0_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd4_0_NN s, Sd4_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd4_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z7 i (Nat.zero_le i) hi
def Sd4_0_RootG (s : Nat) : Bool :=
  scr dom_d4_0 Sd4_0_goalM s Sd4_0_pool6G Sd4_0_xsM || Sd4_0_cutHit s (Sd4_0_ori Sd4_0_xsM) || found Sd4_0_SS Sd4_0_NN Sd4_0_idx s (Sd4_0_ori Sd4_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_rootChecked : span Sd4_0_RootG 3 5 = true := by decide +kernel
theorem Sd4_0_proper_failG : ∀ zs ∈ Sd4_0_xsM.sublists, zs ≠ Sd4_0_xsM → unorientedCov Sd4_0_pairsG zs = false := by decide +kernel
theorem Sd4_0_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d4_0 Sd4_0_goalM s Sd4_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd4_0_rootChecked s hmin (by omega)
  unfold Sd4_0_RootG at hr
  rw [scr_no Sd4_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd4_0_cutHit_sound hcut (Sd4_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd4_0_SD_eq (by decide +kernel) Sd4_0_ori_ok Sd4_0_cutHitH_sound Sd4_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd4_0_ori_ok h))
theorem Sd4_0_noCircuit : Lower dom_d4_0 roots_d4_0 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd4_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd4_0_proper_failG Sd4_0_noRunFull
theorem low_d4_0 : Lower dom_d4_0 roots_d4_0 goalT 8 := Sd4_0_noCircuit

def dom_d9_9 : Nat := (12249977906276641280 * 18446744073709551616 + 12249977906276641280)
set_option maxRecDepth 100000 in
def roots_d9_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_9 : Lower dom_d9_9 roots_d9_9 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982325021313024 * 18446744073709551616 + 9799982325021313024), 77, 79)] (by decide +kernel) (by decide +kernel) low_d11_11

def dom_d8_8 : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
set_option maxRecDepth 100000 in
def roots_d8_8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d8_8 : Lower dom_d8_8 roots_d8_8 goalT 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249977906276641280 * 18446744073709551616 + 12249977906276641280), 28, 29)] (by decide +kernel) (by decide +kernel) low_d9_9

def dom_d58_26 : Nat := (3422552064 * 18446744073709551616 + 3422552064)
set_option maxRecDepth 100000 in
def roots_d58_26 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 6 0]

def isoMv_d58_26 : List (Nat × Nat) := [((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d58_26 : Lower dom_d15_11 roots_d15_11 (applyMoves isoMv_d58_26 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_11
theorem low_d58_26 : Lower dom_d58_26 roots_d58_26 goalT 4 :=
  lower_iso isoMv_d58_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d58_26

def dom_d26_26 : Nat := (14699749187159851008 * 18446744073709551616 + 14699749187159851008)
set_option maxRecDepth 100000 in
def roots_d26_26 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d26_26 : Lower dom_d26_26 roots_d26_26 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((14699749183737298944 * 18446744073709551616 + 14699749183737298944), 26, 58)] (by decide +kernel) (by decide +kernel) low_d58_26

def dom_d22_18 : Nat := (868068828377776128 * 18446744073709551616 + 868068828377776128)
set_option maxRecDepth 100000 in
def roots_d22_18 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d22_18 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d22_18 : Lower dom_d21_20 roots_d21_20 (applyMoves isoMv_d22_18 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d21_20
theorem low_d22_18 : Lower dom_d22_18 roots_d22_18 goalT 4 :=
  lower_iso isoMv_d22_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d22_18

def dom_d50_18 : Nat := (3435921408 * 18446744073709551616 + 3435921408)
set_option maxRecDepth 100000 in
def roots_d50_18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d50_18 : Lower dom_d50_18 roots_d50_18 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3422552064 * 18446744073709551616 + 3422552064), 23, 31)] (by decide +kernel) (by decide +kernel) low_d58_26

def dom_d18_18 : Nat := (14757170082422194176 * 18446744073709551616 + 14757170082422194176)
set_option maxRecDepth 100000 in
def roots_d18_18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd18_18_pairsG : List (Nat × Nat) := [(19, 83), (22, 86), (23, 31), (23, 87), (26, 58), (27, 31), (27, 59), (27, 91), (30, 31), (30, 62), (30, 94), (50, 58), (50, 114), (51, 59), (51, 115), (54, 62), (54, 118), (55, 63), (55, 119), (82, 83), (82, 86), (82, 114), (90, 91), (90, 94), (90, 122)]
set_option maxRecDepth 100000 in
def Sd18_18_r1sG : List Nat := [19, 22, 23, 23, 26, 27, 27, 27, 30, 30, 30, 50, 50, 51, 51, 54, 54, 55, 55, 82, 82, 82, 90, 90, 90]
set_option maxRecDepth 100000 in
def Sd18_18_r2sG : List Nat := [83, 86, 31, 87, 58, 31, 59, 91, 31, 62, 94, 58, 114, 59, 115, 62, 118, 63, 119, 83, 86, 114, 91, 94, 122]
def Sd18_18_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd18_18_pool6G : List Nat := []
def Sd18_18_xsM : List Nat := roots_d18_18.map (· &&& dom_d18_18)
def Sd18_18_goalM : Nat := goalT &&& dom_d18_18
def Sd18_18_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd18_18_dictT : Nat → List Nat
  | 0 => [14699749187159851008, (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (13889101254044418048 * 18446744073709551616 + 13889101254044418048), (14757170078986272768 * 18446744073709551616 + 14757170078986272768), (14757170082422194176 * 18446744073709551616 + 0), (868068828377776128 * 18446744073709551616 + 868068828377776128), (14699749187159851008 * 18446744073709551616 + 14699749187159851008), (14757170082422194176 * 18446744073709551616 + 9838113388281462784), (14467813806296268800 * 18446744073709551616 + 14467813806296268800), 14757170082422194176]
  | _ => []
def Sd18_18_wireAt (i : Nat) : Nat := (Sd18_18_dictT (i / 64)).getD (i % 64) 0
def Sd18_18_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd18_18_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 1, 6, 3, 4], [1, 2, 6, 3, 4, 7], [1, 2, 8, 6, 3, 4], [9, 1, 2, 6, 3, 4], [9, 1, 2, 6, 3]]
  | _ => []
def Sd18_18_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 6, 3, 4]]
  | _ => []
def Sd18_18_stT : Nat → Nat → List (List Nat)
  | 4 => Sd18_18_stT_L4
  | 5 => Sd18_18_stT_L5
  | 6 => Sd18_18_stT_L6
  | _ => fun _ => []
def Sd18_18_SS (s j : Nat) : List Nat := ((Sd18_18_stT s (j / 64)).getD (j % 64) []).map Sd18_18_wireAt
def Sd18_18_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd18_18_SS s j).map (fun w => (w, projBit Sd18_18_r1sG w, projBit Sd18_18_r2sG w))
theorem Sd18_18_SD_eq (s j : Nat) :
    Sd18_18_SD s j = (Sd18_18_SS s j).map (fun w => (w, projBit Sd18_18_r1sG w, projBit Sd18_18_r2sG w)) := rfl
def Sd18_18_htAt (s i : Nat) : Nat := hk 0 (Sd18_18_SS s i)
def Sd18_18_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd18_18_btT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd18_18_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 3, 4, 4]
  | _ => []
def Sd18_18_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd18_18_btT : Nat → Nat → List Nat
  | 4 => Sd18_18_btT_L4
  | 5 => Sd18_18_btT_L5
  | 6 => Sd18_18_btT_L6
  | _ => fun _ => []
def Sd18_18_btAt (s b : Nat) : Nat := (Sd18_18_btT s (b / 64)).getD (b % 64) 0
def Sd18_18_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd18_18_htAt s) (Sd18_18_NN s) h1 4 (Sd18_18_btAt s (h1 % Sd18_18_BM s))
def Sd18_18_idx (s : Nat) (zs : List Nat) : Nat := Sd18_18_idxH s (hk 0 zs)
def Sd18_18_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (3, 0), (2, 0)]
  | _ => []
def Sd18_18_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd18_18_cpT_L4 : Nat → List Nat
  | 0 => [33701678219264, 48783762587649, 60193145356290, 36181924249601]
  | _ => []
def Sd18_18_cpT_L5 : Nat → List Nat
  | 0 => [9191366787072, 1166512881664, 7016697954306, 9864800829440, 4825650823169, 5133421051904, 8859528724483, 18057344843779, 8295055622147, 11764772175875, 22255795830785, 22324857143296, 10074849083392, 11622409306115, 12503068180483, 20861424500736, 9094206914560, 9426196365315, 11054836350976, 15485126311936]
  | _ => []
def Sd18_18_cpT : Nat → Nat → List Nat
  | 4 => Sd18_18_cpT_L4
  | 5 => Sd18_18_cpT_L5
  | _ => fun _ => []
def Sd18_18_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 4]
  | _ => []
def Sd18_18_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 4, 8, 10, 12, 14, 16, 17, 20]
  | _ => []
def Sd18_18_cbT : Nat → Nat → List Nat
  | 4 => Sd18_18_cbT_L4
  | 5 => Sd18_18_cbT_L5
  | _ => fun _ => []
def Sd18_18_cbAt (s b : Nat) : Nat := (Sd18_18_cbT s (b / 64)).getD (b % 64) 0
def Sd18_18_cpAt (s i : Nat) : Nat := (Sd18_18_cpT s (i / 64)).getD (i % 64) 0
def Sd18_18_cvAt (k : Nat) : Nat :=
  let e := (Sd18_18_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd18_18_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d26_26 roots_d26_26 5 s ws hint
  | 1 => checkCutEntry dom_d22_18 roots_d22_18 4 s ws hint
  | 2 => checkCutEntry dom_d50_18 roots_d50_18 5 s ws hint
  | 3 => checkCutEntry dom_d19_18 roots_d19_18 4 s ws hint
  | _ => false
def Sd18_18_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd18_18_cpAt s) (fun k => Sd18_18_checkCutByIdx s ws (Sd18_18_cvAt k)) (h1 / Sd18_18_CM s) 12
    (Sd18_18_cbAt s (h1 % Sd18_18_CM s)) (Sd18_18_cbAt s (h1 % Sd18_18_CM s + 1))
def Sd18_18_cutHit (s : Nat) (ws : List Nat) : Bool := Sd18_18_cutHitH s (hk 0 ws) ws
theorem Sd18_18_cutHitH_sound {u ys} (h : Sd18_18_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d18_18 Sd18_18_goalM u ys := by
  unfold Sd18_18_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd18_18_checkCutByIdx u ys (Sd18_18_cvAt k) = true := hk1
  unfold Sd18_18_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d26_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d22_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d50_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_18 _ hc
  · contradiction
theorem Sd18_18_cutHit_sound {u ys} (h : Sd18_18_cutHit u ys = true) : ¬ RunD dom_d18_18 Sd18_18_goalM u ys := Sd18_18_cutHitH_sound h
def Sd18_18_symsG : List (List (Nat × Nat)) := []
theorem Sd18_18_symsG_ok : Sd18_18_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d18_18 == dom_d18_18) && (applyMoves ms Sd18_18_goalM == Sd18_18_goalM)) = true := by decide +kernel
def Sd18_18_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
set_option maxRecDepth 100000 in
def Sd18_18_xsG : List Nat := [(9838113388281462784 * 18446744073709551616 + 9838113388281462784), (13889101254044418048 * 18446744073709551616 + 13889101254044418048)]
def Sd18_18_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd18_18_symsG cz (hk 0 cz)
def Sd18_18_oriC (zs : List Nat) : List Nat := capply dom_d18_18 Sd18_18_goalM (csel (ckeys Sd18_18_xsG Sd18_18_goalM zs) Sd18_18_netG) zs
def Sd18_18_ori (zs : List Nat) : List Nat := Sd18_18_oriP (Sd18_18_oriC zs)
theorem Sd18_18_ori_ok {u ys} (h : RunD dom_d18_18 Sd18_18_goalM u ys) : RunD dom_d18_18 Sd18_18_goalM u (Sd18_18_ori ys) :=
  pickMin_runD 0 (Sd18_18_oriC ys) (capply_runD (csel (ckeys Sd18_18_xsG Sd18_18_goalM ys) Sd18_18_netG) ys h) Sd18_18_symsG (Sd18_18_oriC ys) (hk 0 (Sd18_18_oriC ys)) Sd18_18_symsG_ok (capply_runD (csel (ckeys Sd18_18_xsG Sd18_18_goalM ys) Sd18_18_netG) ys h)
def Sd18_18_Z (s : Nat) := bar dom_d18_18 Sd18_18_goalM Sd18_18_pairsG Sd18_18_r1sG Sd18_18_r2sG Sd18_18_mpG Sd18_18_SD Sd18_18_SS Sd18_18_NN Sd18_18_htAt Sd18_18_idxH Sd18_18_ori 0 Sd18_18_pool6G Sd18_18_cutHitH s
theorem Sd18_18_z0 : ∀ i, 0 ≤ i → i < 0 → Sd18_18_Z 0 i = true := by omega
theorem Sd18_18_z1 : ∀ i, 0 ≤ i → i < 0 → Sd18_18_Z 1 i = true := by omega
theorem Sd18_18_z2 : ∀ i, 0 ≤ i → i < 0 → Sd18_18_Z 2 i = true := by omega
theorem Sd18_18_z3 : ∀ i, 0 ≤ i → i < 0 → Sd18_18_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_18_z4 : ∀ i, 0 ≤ i → i < 1 → Sd18_18_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd18_18_Z 4) 1 0 = true)
theorem Sd18_18_z5_0 : span (Sd18_18_Z 5) 4 0 = true := by decide +kernel
theorem Sd18_18_z5_1 : span (Sd18_18_Z 5) 1 4 = true := by decide +kernel
theorem Sd18_18_z5 : ∀ i, 0 ≤ i → i < 5 → Sd18_18_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd18_18_z5_0 i (by omega) (by omega) else span_ok Sd18_18_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_18_z6 : ∀ i, 0 ≤ i → i < 1 → Sd18_18_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd18_18_Z 6) 1 0 = true)
theorem Sd18_18_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd18_18_NN s, Sd18_18_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd18_18_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd18_18_z6 i (Nat.zero_le i) hi
def Sd18_18_RootG (s : Nat) : Bool :=
  scr dom_d18_18 Sd18_18_goalM s Sd18_18_pool6G Sd18_18_xsM || Sd18_18_cutHit s (Sd18_18_ori Sd18_18_xsM) || found Sd18_18_SS Sd18_18_NN Sd18_18_idx s (Sd18_18_ori Sd18_18_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd18_18_rootChecked : span Sd18_18_RootG 3 4 = true := by decide +kernel
theorem Sd18_18_proper_failG : ∀ zs ∈ Sd18_18_xsM.sublists, zs ≠ Sd18_18_xsM → unorientedCov Sd18_18_pairsG zs = false := by decide +kernel
theorem Sd18_18_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d18_18 Sd18_18_goalM s Sd18_18_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd18_18_rootChecked s hmin (by omega)
  unfold Sd18_18_RootG at hr
  rw [scr_no Sd18_18_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd18_18_cutHit_sound hcut (Sd18_18_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd18_18_SD_eq (by decide +kernel) Sd18_18_ori_ok Sd18_18_cutHitH_sound Sd18_18_checked s hs _ hf.1 (Run.perm hf.2 (Sd18_18_ori_ok h))
theorem Sd18_18_noCircuit : Lower dom_d18_18 roots_d18_18 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd18_18_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd18_18_proper_failG Sd18_18_noRunFull
theorem low_d18_18 : Lower dom_d18_18 roots_d18_18 goalT 7 := Sd18_18_noCircuit

def dom_d16_16 : Nat := (18446462603027742720 * 18446744073709551616 + 18446462603027742720)
set_option maxRecDepth 100000 in
def roots_d16_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d16_16 : Lower dom_d16_16 roots_d16_16 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((14757170082422194176 * 18446744073709551616 + 14757170082422194176), 84, 86)] (by decide +kernel) (by decide +kernel) low_d18_18

def dom_d89_73 : Nat := (186916976765440 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d89_73 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def isoMv_d89_73 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30), (14757395258967641292, 62), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
theorem lowT_d89_73 : Lower dom_d15_11 roots_d15_11 (applyMoves isoMv_d89_73 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_11
theorem low_d89_73 : Lower dom_d89_73 roots_d89_73 goalT 4 :=
  lower_iso isoMv_d89_73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d89_73

def dom_d73_73 : Nat := (12249977906276641280 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d73_73 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d73_73 : Lower dom_d73_73 roots_d73_73 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249790989299875840 * 18446744073709551616 + 0), 73, 89)] (by decide +kernel) (by decide +kernel) low_d89_73

def dom_d76_72 : Nat := (1080880403494997760 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d76_72 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d76_72 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (18446462603027742720, 48)]
theorem lowT_d76_72 : Lower dom_d21_20 roots_d21_20 (applyMoves isoMv_d76_72 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d21_20
theorem low_d76_72 : Lower dom_d76_72 roots_d76_72 goalT 4 :=
  lower_iso isoMv_d76_72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d76_72

def dom_d74_72 : Nat := (3674993371882992384 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d74_72 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d74_72 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446462603027742720, 48)]
theorem lowT_d74_72 : Lower dom_d21_20 roots_d21_20 (applyMoves isoMv_d74_72 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d21_20
theorem low_d74_72 : Lower dom_d74_72 roots_d74_72 goalT 4 :=
  lower_iso isoMv_d74_72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d74_72

def dom_d72_72 : Nat := (18374966859414961920 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d72_72 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd72_72_pairsG : List (Nat × Nat) := [(73, 89), (74, 78), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 108), (77, 79), (77, 93), (77, 109), (88, 89), (88, 120), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94), (92, 124), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
set_option maxRecDepth 100000 in
def Sd72_72_r1sG : List Nat := [73, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 88, 88, 90, 90, 90, 92, 92, 92, 104, 104, 104, 105, 105, 105]
set_option maxRecDepth 100000 in
def Sd72_72_r2sG : List Nat := [89, 78, 106, 79, 91, 107, 78, 108, 79, 93, 109, 89, 120, 91, 94, 122, 93, 94, 124, 106, 108, 120, 107, 109, 121]
def Sd72_72_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd72_72_pool6G : List Nat := []
def Sd72_72_xsM : List Nat := roots_d72_72.map (· &&& dom_d72_72)
def Sd72_72_goalM : Nat := goalT &&& dom_d72_72
def Sd72_72_NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd72_72_dictT : Nat → List Nat
  | 0 => [(12249977906276641280 * 18446744073709551616 + 0), (14699973487531969536 * 18446744073709551616 + 0), (17294086455919964160 * 18446744073709551616 + 0), (18374686483949813760 * 18446744073709551616 + 0), (18374966855136706560 * 18446744073709551616 + 0), (18374966859163299840 * 18446744073709551616 + 0), (1080880403494997760 * 18446744073709551616 + 0), (4278255360 * 18446744073709551616 + 0), (18158790778715962368 * 18446744073709551616 + 0)]
  | _ => []
def Sd72_72_wireAt (i : Nat) : Nat := (Sd72_72_dictT (i / 64)).getD (i % 64) 0
def Sd72_72_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 0, 1, 3, 4], [7, 0, 1, 2, 3], [0, 1, 2, 8, 3, 4], [7, 0, 1, 2, 3, 4]]
  | _ => []
def Sd72_72_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd72_72_stT : Nat → Nat → List (List Nat)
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
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd72_72_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 1, 2, 4]
  | _ => []
def Sd72_72_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd72_72_btT : Nat → Nat → List Nat
  | 5 => Sd72_72_btT_L5
  | 6 => Sd72_72_btT_L6
  | _ => fun _ => []
def Sd72_72_btAt (s b : Nat) : Nat := (Sd72_72_btT s (b / 64)).getD (b % 64) 0
def Sd72_72_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd72_72_htAt s) (Sd72_72_NN s) h1 4 (Sd72_72_btAt s (h1 % Sd72_72_BM s))
def Sd72_72_idx (s : Nat) (zs : List Nat) : Nat := Sd72_72_idxH s (hk 0 zs)
def Sd72_72_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (0, 0), (2, 0), (4, 0), (1, 0)]
  | _ => []
def Sd72_72_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd72_72_cpT_L4 : Nat → List Nat
  | 0 => [28411435876352, 86419939262466, 34079511150593, 72010029465602, 52773573885953]
  | _ => []
def Sd72_72_cpT_L5 : Nat → List Nat
  | 0 => [15722748510209, 21750435872769, 13468672393219, 13234711101441, 2653027762177, 6728660484097, 4965979324420, 19509267660801, 23238824493059, 23608104058882, 7013439569922, 23025757847553, 9539278798851, 14295633035264, 21263076687873, 3292214984707, 16607995756547, 3925901901824, 14392792842241, 23513116966913]
  | _ => []
def Sd72_72_cpT : Nat → Nat → List Nat
  | 4 => Sd72_72_cpT_L4
  | 5 => Sd72_72_cpT_L5
  | _ => fun _ => []
def Sd72_72_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 4, 5]
  | _ => []
def Sd72_72_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 6, 10, 12, 15, 17, 19, 19, 20]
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
  | 0 => checkCutEntry dom_d73_72 roots_d73_72 5 s ws hint
  | 1 => checkCutEntry dom_d73_73 roots_d73_73 5 s ws hint
  | 2 => checkCutEntry dom_d76_72 roots_d76_72 4 s ws hint
  | 3 => checkCutEntry dom_d74_72 roots_d74_72 4 s ws hint
  | 4 => checkCutEntry dom_d89_72 roots_d89_72 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_73 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d89_72 _ hc
  · contradiction
theorem Sd72_72_cutHit_sound {u ys} (h : Sd72_72_cutHit u ys = true) : ¬ RunD dom_d72_72 Sd72_72_goalM u ys := Sd72_72_cutHitH_sound h
def Sd72_72_symsG : List (List (Nat × Nat)) := []
theorem Sd72_72_symsG_ok : Sd72_72_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d72_72 == dom_d72_72) && (applyMoves ms Sd72_72_goalM == Sd72_72_goalM)) = true := by decide +kernel
def Sd72_72_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
set_option maxRecDepth 100000 in
def Sd72_72_xsG : List Nat := [(14699973487531969536 * 18446744073709551616 + 0), (17294086455919964160 * 18446744073709551616 + 0)]
def Sd72_72_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd72_72_symsG cz (hk 0 cz)
def Sd72_72_oriC (zs : List Nat) : List Nat := capply dom_d72_72 Sd72_72_goalM (csel (ckeys Sd72_72_xsG Sd72_72_goalM zs) Sd72_72_netG) zs
def Sd72_72_ori (zs : List Nat) : List Nat := Sd72_72_oriP (Sd72_72_oriC zs)
theorem Sd72_72_ori_ok {u ys} (h : RunD dom_d72_72 Sd72_72_goalM u ys) : RunD dom_d72_72 Sd72_72_goalM u (Sd72_72_ori ys) :=
  pickMin_runD 0 (Sd72_72_oriC ys) (capply_runD (csel (ckeys Sd72_72_xsG Sd72_72_goalM ys) Sd72_72_netG) ys h) Sd72_72_symsG (Sd72_72_oriC ys) (hk 0 (Sd72_72_oriC ys)) Sd72_72_symsG_ok (capply_runD (csel (ckeys Sd72_72_xsG Sd72_72_goalM ys) Sd72_72_netG) ys h)
def Sd72_72_Z (s : Nat) := bar dom_d72_72 Sd72_72_goalM Sd72_72_pairsG Sd72_72_r1sG Sd72_72_r2sG Sd72_72_mpG Sd72_72_SD Sd72_72_SS Sd72_72_NN Sd72_72_htAt Sd72_72_idxH Sd72_72_ori 0 Sd72_72_pool6G Sd72_72_cutHitH s
theorem Sd72_72_z0 : ∀ i, 0 ≤ i → i < 0 → Sd72_72_Z 0 i = true := by omega
theorem Sd72_72_z1 : ∀ i, 0 ≤ i → i < 0 → Sd72_72_Z 1 i = true := by omega
theorem Sd72_72_z2 : ∀ i, 0 ≤ i → i < 0 → Sd72_72_Z 2 i = true := by omega
theorem Sd72_72_z3 : ∀ i, 0 ≤ i → i < 0 → Sd72_72_Z 3 i = true := by omega
theorem Sd72_72_z4 : ∀ i, 0 ≤ i → i < 0 → Sd72_72_Z 4 i = true := by omega
theorem Sd72_72_z5_0 : span (Sd72_72_Z 5) 4 0 = true := by decide +kernel
theorem Sd72_72_z5_1 : span (Sd72_72_Z 5) 1 4 = true := by decide +kernel
theorem Sd72_72_z5 : ∀ i, 0 ≤ i → i < 5 → Sd72_72_Z 5 i = true := fun i _ hi =>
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

def dom_d64_64 : Nat := (18446744073709551615 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d64_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d64_64 : Lower dom_d64_64 roots_d64_64 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18374966859414961920 * 18446744073709551616 + 0), 100, 108)] (by decide +kernel) (by decide +kernel) low_d72_72

def dom_d75_9 : Nat := 2449995581255328256
set_option maxRecDepth 100000 in
def roots_d75_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_9 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((4294901760 * 18446744073709551616 + 4294901760), 16), (18446462603027742720, 48)]
theorem lowT_d75_9 : Lower dom_d27_10 roots_d27_10 (applyMoves isoMv_d75_9 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d27_10
theorem low_d75_9 : Lower dom_d75_9 roots_d75_9 goalT 4 :=
  lower_iso isoMv_d75_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_9

def dom_d11_9 : Nat := (2449995581255328256 * 18446744073709551616 + 2449995581255328256)
set_option maxRecDepth 100000 in
def roots_d11_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_9 : Lower dom_d11_9 roots_d11_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449995581255328256 * 18446744073709551616 + 0), 25, 89)] (by decide +kernel) (by decide +kernel) low_d75_9

def dom_d35_33 : Nat := (2459565875921944576 * 18446744073709551616 + 2459565875921944576)
set_option maxRecDepth 100000 in
def roots_d35_33 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d35_33 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18374966859414961920, 56), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d35_33 : Lower dom_d21_20 roots_d21_20 (applyMoves isoMv_d35_33 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d21_20
theorem low_d35_33 : Lower dom_d35_33 roots_d35_33 goalT 4 :=
  lower_iso isoMv_d35_33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d35_33

def dom_d67_1 : Nat := 2459565876494606882
set_option maxRecDepth 100000 in
def roots_d67_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_1 : Lower dom_d67_1 roots_d67_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2449995581255328256, 21, 29)] (by decide +kernel) (by decide +kernel) low_d75_9

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d7_5 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), ((187647121205930 * 18446744073709551616 + 187647121205930), 15), (12297829382473034410, 63), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d7_5 : Lower dom_d21_20 roots_d21_20 (applyMoves isoMv_d7_5 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d21_20
theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 4 :=
  lower_iso isoMv_d7_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d7_5

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_1_pairsG : List (Nat × Nat) := [(13, 29), (13, 45), (17, 81), (21, 29), (21, 85), (25, 29), (25, 57), (25, 89), (37, 45), (41, 45), (41, 57), (49, 57), (49, 113), (53, 61), (53, 117), (65, 81), (69, 85), (73, 89), (77, 93), (77, 109), (97, 113), (101, 109), (101, 117), (105, 109), (105, 121)]
set_option maxRecDepth 100000 in
def Sd3_1_r1sG : List Nat := [13, 13, 17, 21, 21, 25, 25, 25, 37, 41, 41, 49, 49, 53, 53, 65, 69, 73, 77, 77, 97, 101, 101, 105, 105]
set_option maxRecDepth 100000 in
def Sd3_1_r2sG : List Nat := [29, 45, 81, 29, 85, 29, 57, 89, 45, 45, 57, 57, 113, 61, 117, 81, 85, 89, 93, 109, 113, 109, 117, 109, 121]
def Sd3_1_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd3_1_pool6G : List Nat := []
def Sd3_1_xsM : List Nat := roots_d3_1.map (· &&& dom_d3_1)
def Sd3_1_goalM : Nat := goalT &&& dom_d3_1
def Sd3_1_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd3_1_dictT : Nat → List Nat
  | 0 => [(2314885530818453536 * 18446744073709551616 + 2314885530818453536), (2449995581255328256 * 18446744073709551616 + 2449995581255328256), (2459528347070365696 * 18446744073709551616 + 2459528347070365696), (2459565875921944576 * 18446744073709551616 + 2459565875921944576), (2459565876494606882 * 18446744073709551616 + 37529424241186), (37529424241186 * 18446744073709551616 + 37529424241186), (2459565876494606882 * 18446744073709551616 + 0), (2314850209007403008 * 18446744073709551616 + 2314850209007403008), (2314885530279477248 * 18446744073709551616 + 2314885530279477248), (144680345676153346 * 18446744073709551616 + 144680345676153346)]
  | _ => []
def Sd3_1_wireAt (i : Nat) : Nat := (Sd3_1_dictT (i / 64)).getD (i % 64) 0
def Sd3_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 0, 1, 2, 3, 6], [7, 0, 1, 2, 3, 6], [8, 0, 1, 2, 3, 6], [9, 1, 2, 3, 6], [5, 0, 1, 3, 6]]
  | _ => []
def Sd3_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 6]]
  | _ => []
def Sd3_1_stT : Nat → Nat → List (List Nat)
  | 4 => Sd3_1_stT_L4
  | 5 => Sd3_1_stT_L5
  | 6 => Sd3_1_stT_L6
  | _ => fun _ => []
def Sd3_1_SS (s j : Nat) : List Nat := ((Sd3_1_stT s (j / 64)).getD (j % 64) []).map Sd3_1_wireAt
def Sd3_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_1_SS s j).map (fun w => (w, projBit Sd3_1_r1sG w, projBit Sd3_1_r2sG w))
theorem Sd3_1_SD_eq (s j : Nat) :
    Sd3_1_SD s j = (Sd3_1_SS s j).map (fun w => (w, projBit Sd3_1_r1sG w, projBit Sd3_1_r2sG w)) := rfl
def Sd3_1_htAt (s i : Nat) : Nat := hk 0 (Sd3_1_SS s i)
def Sd3_1_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd3_1_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_1_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2, 2, 3, 4]
  | _ => []
def Sd3_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_1_btT : Nat → Nat → List Nat
  | 4 => Sd3_1_btT_L4
  | 5 => Sd3_1_btT_L5
  | 6 => Sd3_1_btT_L6
  | _ => fun _ => []
def Sd3_1_btAt (s b : Nat) : Nat := (Sd3_1_btT s (b / 64)).getD (b % 64) 0
def Sd3_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_1_htAt s) (Sd3_1_NN s) h1 4 (Sd3_1_btAt s (h1 % Sd3_1_BM s))
def Sd3_1_idx (s : Nat) (zs : List Nat) : Nat := Sd3_1_idxH s (hk 0 zs)
def Sd3_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (0, 0), (1, 0), (2, 0)]
  | _ => []
def Sd3_1_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd3_1_cpT_L4 : Nat → List Nat
  | 0 => [43352982552576, 63801878118400, 80503961747457, 93666519416834]
  | _ => []
def Sd3_1_cpT_L5 : Nat → List Nat
  | 0 => [21955625943041, 2112090472451, 3741941628931, 13816432361474, 2490282016771, 2480352198657, 18461378478081, 23093170995203, 15711848431617, 10530382544897, 22056308441089, 3905218871298, 5977630375938, 11338344759299, 13589272395777, 20871425622017, 758281076737, 20867439788034, 6880996163585, 15496767799299]
  | _ => []
def Sd3_1_cpT : Nat → Nat → List Nat
  | 4 => Sd3_1_cpT_L4
  | 5 => Sd3_1_cpT_L5
  | _ => fun _ => []
def Sd3_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd3_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 5, 5, 8, 9, 11, 16, 18, 20]
  | _ => []
def Sd3_1_cbT : Nat → Nat → List Nat
  | 4 => Sd3_1_cbT_L4
  | 5 => Sd3_1_cbT_L5
  | _ => fun _ => []
def Sd3_1_cbAt (s b : Nat) : Nat := (Sd3_1_cbT s (b / 64)).getD (b % 64) 0
def Sd3_1_cpAt (s i : Nat) : Nat := (Sd3_1_cpT s (i / 64)).getD (i % 64) 0
def Sd3_1_cvAt (k : Nat) : Nat :=
  let e := (Sd3_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d11_9 roots_d11_9 5 s ws hint
  | 1 => checkCutEntry dom_d35_33 roots_d35_33 4 s ws hint
  | 2 => checkCutEntry dom_d67_1 roots_d67_1 5 s ws hint
  | 3 => checkCutEntry dom_d7_5 roots_d7_5 4 s ws hint
  | _ => false
def Sd3_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd3_1_cpAt s) (fun k => Sd3_1_checkCutByIdx s ws (Sd3_1_cvAt k)) (h1 / Sd3_1_CM s) 12
    (Sd3_1_cbAt s (h1 % Sd3_1_CM s)) (Sd3_1_cbAt s (h1 % Sd3_1_CM s + 1))
def Sd3_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_1_cutHitH s (hk 0 ws) ws
theorem Sd3_1_cutHitH_sound {u ys} (h : Sd3_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_1 Sd3_1_goalM u ys := by
  unfold Sd3_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd3_1_checkCutByIdx u ys (Sd3_1_cvAt k) = true := hk1
  unfold Sd3_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_5 _ hc
  · contradiction
theorem Sd3_1_cutHit_sound {u ys} (h : Sd3_1_cutHit u ys = true) : ¬ RunD dom_d3_1 Sd3_1_goalM u ys := Sd3_1_cutHitH_sound h
def Sd3_1_symsG : List (List (Nat × Nat)) := []
theorem Sd3_1_symsG_ok : Sd3_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_1 == dom_d3_1) && (applyMoves ms Sd3_1_goalM == Sd3_1_goalM)) = true := by decide +kernel
def Sd3_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4042322160 * 18446744073709551616 + 4042322160), 28)]
set_option maxRecDepth 100000 in
def Sd3_1_xsG : List Nat := [(2314885530818453536 * 18446744073709551616 + 2314885530818453536), (2459565875921944576 * 18446744073709551616 + 2459565875921944576)]
def Sd3_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_1_symsG cz (hk 0 cz)
def Sd3_1_oriC (zs : List Nat) : List Nat := capply dom_d3_1 Sd3_1_goalM (csel (ckeys Sd3_1_xsG Sd3_1_goalM zs) Sd3_1_netG) zs
def Sd3_1_ori (zs : List Nat) : List Nat := Sd3_1_oriP (Sd3_1_oriC zs)
theorem Sd3_1_ori_ok {u ys} (h : RunD dom_d3_1 Sd3_1_goalM u ys) : RunD dom_d3_1 Sd3_1_goalM u (Sd3_1_ori ys) :=
  pickMin_runD 0 (Sd3_1_oriC ys) (capply_runD (csel (ckeys Sd3_1_xsG Sd3_1_goalM ys) Sd3_1_netG) ys h) Sd3_1_symsG (Sd3_1_oriC ys) (hk 0 (Sd3_1_oriC ys)) Sd3_1_symsG_ok (capply_runD (csel (ckeys Sd3_1_xsG Sd3_1_goalM ys) Sd3_1_netG) ys h)
def Sd3_1_Z (s : Nat) := bar dom_d3_1 Sd3_1_goalM Sd3_1_pairsG Sd3_1_r1sG Sd3_1_r2sG Sd3_1_mpG Sd3_1_SD Sd3_1_SS Sd3_1_NN Sd3_1_htAt Sd3_1_idxH Sd3_1_ori 0 Sd3_1_pool6G Sd3_1_cutHitH s
theorem Sd3_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 0 i = true := by omega
theorem Sd3_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 1 i = true := by omega
theorem Sd3_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 2 i = true := by omega
theorem Sd3_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_z4 : ∀ i, 0 ≤ i → i < 1 → Sd3_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd3_1_Z 4) 1 0 = true)
theorem Sd3_1_z5_0 : span (Sd3_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_1_z5_1 : span (Sd3_1_Z 5) 1 4 = true := by decide +kernel
theorem Sd3_1_z5 : ∀ i, 0 ≤ i → i < 5 → Sd3_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_1_z5_0 i (by omega) (by omega) else span_ok Sd3_1_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_z6 : ∀ i, 0 ≤ i → i < 1 → Sd3_1_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd3_1_Z 6) 1 0 = true)
theorem Sd3_1_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd3_1_NN s, Sd3_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z6 i (Nat.zero_le i) hi
def Sd3_1_RootG (s : Nat) : Bool :=
  scr dom_d3_1 Sd3_1_goalM s Sd3_1_pool6G Sd3_1_xsM || Sd3_1_cutHit s (Sd3_1_ori Sd3_1_xsM) || found Sd3_1_SS Sd3_1_NN Sd3_1_idx s (Sd3_1_ori Sd3_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_rootChecked : span Sd3_1_RootG 3 4 = true := by decide +kernel
theorem Sd3_1_proper_failG : ∀ zs ∈ Sd3_1_xsM.sublists, zs ≠ Sd3_1_xsM → unorientedCov Sd3_1_pairsG zs = false := by decide +kernel
theorem Sd3_1_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d3_1 Sd3_1_goalM s Sd3_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_1_rootChecked s hmin (by omega)
  unfold Sd3_1_RootG at hr
  rw [scr_no Sd3_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_1_cutHit_sound hcut (Sd3_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_1_SD_eq (by decide +kernel) Sd3_1_ori_ok Sd3_1_cutHitH_sound Sd3_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_1_ori_ok h))
theorem Sd3_1_noCircuit : Lower dom_d3_1 roots_d3_1 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd3_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_1_proper_failG Sd3_1_noRunFull
theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 7 := Sd3_1_noCircuit

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 28, 29)] (by decide +kernel) (by decide +kernel) low_d3_1

def dom_d5_5 : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
set_option maxRecDepth 100000 in
def roots_d5_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_5 : Lower dom_d5_5 roots_d5_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 69, 71)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d6_4 : Nat := (3472328296227680304 * 18446744073709551616 + 3472328296227680304)
set_option maxRecDepth 100000 in
def roots_d6_4 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d6_4 : Lower dom_d6_4 roots_d6_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 2314885530818453536), 28, 29)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d4_4 : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
set_option maxRecDepth 100000 in
def roots_d4_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd4_4_pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (12, 44), (13, 29), (13, 45), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (21, 29), (21, 85), (22, 86), (23, 31), (23, 87), (28, 29), (28, 60), (30, 31), (30, 62), (30, 94), (36, 44), (37, 45), (38, 46), (38, 102), (39, 47), (39, 103), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (68, 70), (69, 71), (69, 85), (76, 78), (76, 108), (77, 79), (77, 93), (77, 109), (84, 85), (84, 86), (84, 116), (92, 93), (92, 94), (92, 124), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
set_option maxRecDepth 100000 in
def Sd4_4_r1sG : List Nat := [6, 7, 12, 13, 13, 14, 14, 15, 15, 15, 21, 21, 22, 23, 23, 28, 28, 30, 30, 30, 36, 37, 38, 38, 39, 39, 52, 52, 53, 53, 54, 54, 55, 55, 68, 69, 69, 76, 76, 77, 77, 77, 84, 84, 84, 92, 92, 92, 100, 100, 100, 101, 101, 101]
set_option maxRecDepth 100000 in
def Sd4_4_r2sG : List Nat := [70, 71, 44, 29, 45, 46, 78, 31, 47, 79, 29, 85, 86, 31, 87, 29, 60, 31, 62, 94, 44, 45, 46, 102, 47, 103, 60, 116, 61, 117, 62, 118, 63, 119, 70, 71, 85, 78, 108, 79, 93, 109, 85, 86, 116, 93, 94, 124, 102, 108, 116, 103, 109, 117]
def Sd4_4_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd4_4_pool6G : List Nat := []
def Sd4_4_xsM : List Nat := roots_d4_4.map (· &&& dom_d4_4)
def Sd4_4_goalM : Nat := goalT &&& dom_d4_4
def Sd4_4_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd4_4_dictT : Nat → List Nat
  | 0 => [(11574427654092267680 * 18446744073709551616 + 11574427654092267680), (13889313184910721216 * 18446744073709551616 + 13889313184910721216), (17294086455919964160 * 18446744073709551616 + 17294086455919964160), (17361376567555522560 * 18446744073709551616 + 17361376567555522560), (17361641477096079360 * 18446744073709551616 + 17361641477096079360), (17361641481138401520 * 18446744073709551616 + 0)]
  | _ => []
def Sd4_4_wireAt (i : Nat) : Nat := (Sd4_4_dictT (i / 64)).getD (i % 64) 0
def Sd4_4_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd4_4_stT : Nat → Nat → List (List Nat)
  | 6 => Sd4_4_stT_L6
  | _ => fun _ => []
def Sd4_4_SS (s j : Nat) : List Nat := ((Sd4_4_stT s (j / 64)).getD (j % 64) []).map Sd4_4_wireAt
def Sd4_4_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd4_4_SS s j).map (fun w => (w, projBit Sd4_4_r1sG w, projBit Sd4_4_r2sG w))
theorem Sd4_4_SD_eq (s j : Nat) :
    Sd4_4_SD s j = (Sd4_4_SS s j).map (fun w => (w, projBit Sd4_4_r1sG w, projBit Sd4_4_r2sG w)) := rfl
def Sd4_4_htAt (s i : Nat) : Nat := hk 0 (Sd4_4_SS s i)
def Sd4_4_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd4_4_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd4_4_btT : Nat → Nat → List Nat
  | 6 => Sd4_4_btT_L6
  | _ => fun _ => []
def Sd4_4_btAt (s b : Nat) : Nat := (Sd4_4_btT s (b / 64)).getD (b % 64) 0
def Sd4_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd4_4_htAt s) (Sd4_4_NN s) h1 4 (Sd4_4_btAt s (h1 % Sd4_4_BM s))
def Sd4_4_idx (s : Nat) (zs : List Nat) : Nat := Sd4_4_idxH s (hk 0 zs)
def Sd4_4_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (1, 0)]
  | _ => []
def Sd4_4_CM : Nat → Nat
  | 5 => 3
  | _ => 1
def Sd4_4_cpT_L5 : Nat → List Nat
  | 0 => [20763487830016, 62391467835394, 4218051756032, 7818844241921]
  | _ => []
def Sd4_4_cpT : Nat → Nat → List Nat
  | 5 => Sd4_4_cpT_L5
  | _ => fun _ => []
def Sd4_4_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd4_4_cbT : Nat → Nat → List Nat
  | 5 => Sd4_4_cbT_L5
  | _ => fun _ => []
def Sd4_4_cbAt (s b : Nat) : Nat := (Sd4_4_cbT s (b / 64)).getD (b % 64) 0
def Sd4_4_cpAt (s i : Nat) : Nat := (Sd4_4_cpT s (i / 64)).getD (i % 64) 0
def Sd4_4_cvAt (k : Nat) : Nat :=
  let e := (Sd4_4_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd4_4_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_4 roots_d5_4 5 s ws hint
  | 1 => checkCutEntry dom_d5_5 roots_d5_5 5 s ws hint
  | 2 => checkCutEntry dom_d6_4 roots_d6_4 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_4 _ hc
  · contradiction
theorem Sd4_4_cutHit_sound {u ys} (h : Sd4_4_cutHit u ys = true) : ¬ RunD dom_d4_4 Sd4_4_goalM u ys := Sd4_4_cutHitH_sound h
def Sd4_4_symsG : List (List (Nat × Nat)) := []
theorem Sd4_4_symsG_ok : Sd4_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_4 == dom_d4_4) && (applyMoves ms Sd4_4_goalM == Sd4_4_goalM)) = true := by decide +kernel
def Sd4_4_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd4_4_xsG : List Nat := []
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
theorem Sd4_4_z5 : ∀ i, 0 ≤ i → i < 0 → Sd4_4_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_z6 : ∀ i, 0 ≤ i → i < 1 → Sd4_4_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd4_4_Z 6) 1 0 = true)
theorem Sd4_4_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd4_4_NN s, Sd4_4_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd4_4_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_4_z6 i (Nat.zero_le i) hi
def Sd4_4_RootG (s : Nat) : Bool :=
  scr dom_d4_4 Sd4_4_goalM s Sd4_4_pool6G Sd4_4_xsM || Sd4_4_cutHit s (Sd4_4_ori Sd4_4_xsM) || found Sd4_4_SS Sd4_4_NN Sd4_4_idx s (Sd4_4_ori Sd4_4_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_4_rootChecked : span Sd4_4_RootG 2 5 = true := by decide +kernel
theorem Sd4_4_proper_failG : ∀ zs ∈ Sd4_4_xsM.sublists, zs ≠ Sd4_4_xsM → unorientedCov Sd4_4_pairsG zs = false := by decide +kernel
theorem Sd4_4_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d4_4 Sd4_4_goalM s Sd4_4_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd4_4_rootChecked s hmin (by omega)
  unfold Sd4_4_RootG at hr
  rw [scr_no Sd4_4_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd4_4_cutHit_sound hcut (Sd4_4_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd4_4_SD_eq (by decide +kernel) Sd4_4_ori_ok Sd4_4_cutHitH_sound Sd4_4_checked s hs _ hf.1 (Run.perm hf.2 (Sd4_4_ori_ok h))
theorem Sd4_4_noCircuit : Lower dom_d4_4 roots_d4_4 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd4_4_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd4_4_proper_failG Sd4_4_noRunFull
theorem low_d4_4 : Lower dom_d4_4 roots_d4_4 goalT 7 := Sd4_4_noCircuit

def dom_d35_3 : Nat := (2290649224 * 18446744073709551616 + 2290649224)
set_option maxRecDepth 100000 in
def roots_d35_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_3 : Lower dom_d35_3 roots_d35_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2281736192 * 18446744073709551616 + 2281736192), 23, 31)] (by decide +kernel) (by decide +kernel) low_d43_11

def dom_d33_1 : Nat := (2863311530 * 18446744073709551616 + 2863311530)
set_option maxRecDepth 100000 in
def roots_d33_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_1 : Lower dom_d33_1 roots_d33_1 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2290649224 * 18446744073709551616 + 2290649224), 69, 71)] (by decide +kernel) (by decide +kernel) low_d35_3

def dom_d32_0 : Nat := (4294967295 * 18446744073709551616 + 4294967295)
set_option maxRecDepth 100000 in
def roots_d32_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d32_0 : Lower dom_d32_0 roots_d32_0 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2863311530 * 18446744073709551616 + 2863311530), 28, 29)] (by decide +kernel) (by decide +kernel) low_d33_1

def dom_d66_0 : Nat := 3689348814741910323
set_option maxRecDepth 100000 in
def roots_d66_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d66_0 : Lower dom_d66_0 roots_d66_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2459565876494606882, 28, 29)] (by decide +kernel) (by decide +kernel) low_d67_1

def dom_d48_16 : Nat := (4294901760 * 18446744073709551616 + 4294901760)
set_option maxRecDepth 100000 in
def roots_d48_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d48_16 : Lower dom_d48_16 roots_d48_16 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3435921408 * 18446744073709551616 + 3435921408), 84, 86)] (by decide +kernel) (by decide +kernel) low_d50_18

def dom_d8_0 : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
set_option maxRecDepth 100000 in
def roots_d8_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d8_0 : Lower dom_d8_0 roots_d8_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((47851476196393130 * 18446744073709551616 + 47851476196393130), 80, 81)] (by decide +kernel) (by decide +kernel) low_d9_0

def dom_d72_64 : Nat := (71777214294589695 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d72_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d72_64 : Lower dom_d72_64 roots_d72_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((47851476196393130 * 18446744073709551616 + 0), 80, 81)] (by decide +kernel) (by decide +kernel) low_d73_64

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (12, 44), (13, 29), (13, 45), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (17, 81), (19, 83), (21, 29), (21, 85), (22, 86), (23, 31), (23, 87), (24, 56), (25, 29), (25, 57), (26, 58), (27, 31), (27, 59), (28, 29), (28, 60), (30, 31), (36, 44), (37, 45), (38, 46), (39, 47), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (48, 56), (49, 57), (50, 58), (65, 81), (66, 70), (67, 71), (67, 83), (68, 70), (69, 71), (69, 85), (74, 78), (76, 78), (77, 79), (80, 81), (82, 83), (84, 85), (84, 86), (88, 89), (90, 91), (92, 93), (92, 94), (96, 98), (97, 99), (100, 102)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [6, 7, 12, 13, 13, 14, 14, 15, 15, 15, 17, 19, 21, 21, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 30, 36, 37, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 48, 49, 50, 65, 66, 67, 67, 68, 69, 69, 74, 76, 77, 80, 82, 84, 84, 88, 90, 92, 92, 96, 97, 100]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [70, 71, 44, 29, 45, 46, 78, 31, 47, 79, 81, 83, 29, 85, 86, 31, 87, 56, 29, 57, 58, 31, 59, 29, 60, 31, 44, 45, 46, 47, 44, 56, 45, 57, 46, 58, 47, 59, 56, 57, 58, 81, 70, 71, 83, 70, 71, 85, 78, 78, 79, 81, 83, 85, 86, 89, 91, 93, 94, 98, 99, 102]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [60685139327075, 54114061023587, 90397728324725, 16923101323878, 73882689488465, 60689588841584, 82761140302947, 41829078890338, 106869057924152, 111481935843696]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | 7 => 25
  | 8 => 38
  | 9 => 12
  | 10 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 0), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446742978492887040 * 18446744073709551616 + 18374966859163299840), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (1085102592571150095 * 18446744073709551616 + 1085102592571150095), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446744073709486080 * 18446744073709551616 + 18446744069414584320), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (18446744073709551615 * 18446744073709551616 + 0), (18374966859163299840 * 18446744073709551616 + 18374966859163299840), (18446462603027742720 * 18446744073709551616 + 0), (281470681808895 * 18446744073709551616 + 281470681808895), (18446744073709551615 * 18446744073709551616 + 18446744069414584320), (18446744069414584320 * 18446744073709551616 + 18446744073709551615), 18446744073709551615, (4294967295 * 18446744073709551616 + 4294967295), (71777214546251775 * 18446744073709551616 + 71777214546251775), (65535 * 18446744073709551616 + 4294967295), (18446727516610621680 * 18446744073709551616 + 17361641481138401520), (18446744073456906480 * 18446744073709551616 + 18446744073456906480), (18446744073456906480 * 18446744073709551616 + 17361641481138401520), (18446744069414584320 * 18446744073709551616 + 0), (4294967295 * 18446744073709551616 + 0), (18446727516357980400 * 18446744073709551616 + 18446727516357980400), (18446462598732840960 * 18446744073709551616 + 18446462598732840960)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[6, 0, 1, 7, 3, 8], [0, 9, 2, 3, 4, 5, 10], [0, 1, 2, 11, 12, 3, 5], [13, 0, 9, 2, 11, 14]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[13, 0, 9, 2, 7, 5, 15], [16, 17, 13, 0, 9, 2, 7], [16, 0, 9, 2, 11, 3, 5], [6, 0, 9, 7, 3, 8, 10], [0, 9, 2, 11, 12, 3, 5, 10], [13, 6, 0, 9, 7, 5, 14], [18, 0, 9, 2, 3, 5, 10], [16, 17, 6, 0, 9, 7, 3], [16, 13, 6, 0, 9, 7, 5], [19, 0, 9, 2, 7, 3, 10], [17, 0, 9, 2, 11, 3, 10], [13, 0, 9, 2, 11, 5, 10], [17, 0, 9, 7, 3, 20, 10], [13, 0, 9, 2, 7, 21, 14], [0, 1, 2, 7, 3, 8], [17, 13, 6, 0, 9, 7, 10], [0, 9, 2, 11, 3, 14], [0, 1, 2, 7, 12, 3, 5, 21], [17, 13, 0, 1, 2, 7, 10], [17, 0, 1, 2, 7, 12, 3], [0, 1, 2, 11, 3, 5, 10], [13, 6, 0, 9, 7, 14], [17, 6, 0, 1, 7, 3, 10], [13, 6, 0, 1, 7, 5, 10], [6, 0, 1, 7, 12, 3, 5]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[6, 0, 9, 7, 3, 5, 14], [13, 6, 0, 9, 7, 5, 10], [0, 9, 2, 11, 3, 5, 10], [0, 9, 2, 7, 3, 5, 8, 10], [0, 9, 7, 3, 20, 5, 10], [17, 0, 9, 2, 7, 12, 3, 10], [6, 0, 1, 7, 3, 5, 10], [0, 9, 7, 3, 5, 22, 10], [6, 0, 9, 7, 3, 23, 5, 10], [24, 17, 0, 9, 2, 7, 3], [0, 9, 2, 7, 3, 5, 15], [0, 9, 2, 7, 12, 3, 5, 21, 10], [17, 0, 9, 2, 7, 3, 21, 10], [16, 17, 0, 9, 2, 7, 3], [17, 0, 9, 2, 7, 3, 14], [0, 9, 2, 7, 3, 21, 14], [17, 13, 0, 9, 2, 7, 10], [16, 17, 0, 9, 2, 7, 3, 5], [16, 0, 9, 2, 7, 3, 5, 21], [24, 0, 9, 2, 7, 3, 5], [13, 0, 9, 2, 7, 14], [17, 0, 1, 2, 7, 3, 10], [13, 0, 9, 2, 7, 5, 21, 10], [16, 13, 0, 9, 2, 7, 5], [6, 0, 9, 7, 12, 3, 5, 10], [13, 0, 9, 2, 7, 5, 14], [17, 0, 1, 2, 7, 3, 5, 10], [0, 1, 2, 7, 12, 3, 5], [0, 1, 2, 7, 3, 5, 21, 10], [17, 6, 0, 9, 7, 3, 10], [13, 0, 1, 2, 7, 5, 10], [0, 9, 7, 3, 25, 5, 10], [6, 0, 9, 7, 3, 14], [17, 6, 0, 9, 7, 3, 5, 10], [0, 9, 2, 7, 3, 8, 10], [24, 17, 0, 9, 2, 7, 3, 10], [6, 0, 9, 7, 26, 3, 5, 10], [16, 6, 0, 9, 7, 3, 5]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 9, 2, 7, 3, 23, 5, 10], [17, 0, 9, 2, 7, 3, 10], [17, 0, 9, 2, 7, 3, 5, 10], [13, 0, 9, 2, 7, 5, 10], [0, 9, 2, 7, 3, 5, 21, 10], [6, 0, 9, 7, 3, 5, 10], [0, 9, 2, 7, 3, 14], [0, 9, 2, 7, 3, 5, 14], [0, 9, 2, 7, 26, 3, 5, 10], [16, 0, 9, 2, 7, 3, 5], [0, 9, 2, 7, 12, 3, 5, 10], [0, 1, 2, 7, 3, 5, 10]]
  | _ => []
def S127_stT_L10 : Nat → List (List Nat)
  | 0 => [[0, 9, 2, 7, 3, 5, 10]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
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
  | 5 => 2
  | 6 => 7
  | 7 => 38
  | 8 => 58
  | 9 => 19
  | 10 => 2
  | _ => 1
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 3, 4]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 3, 5, 5, 5, 5, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 12, 12, 12, 13, 13, 16, 16, 17, 18, 18, 21, 21, 21, 22, 22, 23, 25, 25]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2, 4, 4, 5, 5, 7, 9, 9, 10, 10, 10, 10, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 14, 15, 16, 17, 17, 17, 17, 18, 20, 22, 22, 23, 23, 23, 23, 25, 28, 29, 29, 29, 30, 30, 30, 30, 31, 32, 33, 34, 34, 34, 35, 35]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 4, 4, 5, 5, 6, 6, 8, 10, 11]
  | _ => []
def S127_btT_L10 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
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
  | 0 => [(1108623875, 0), (1360135, 0), (9, 0), (1959601111809, 0), (1161863685, 0), (42017286, 0), (1163149829, 0), (1414562307, 0), (1449049215744, 0), (6, 0), (11, 0), (1645236736, 0), (1449066009349, 0), (1645236743, 0), (1662292486, 0), (1225459516164, 0), (1976797774597, 0), (1449049215746, 0), (14, 0), (110187013, 0), (1632944640, 0), (41222, 0), (1179959808, 0), (0, 0), (73990, 0), (1112818180, 0), (8, 0), (1413538311, 0), (1959601111808, 0), (1358995972, 0), (1179959815, 0), (1447429202689, 0), (1225459499776, 0), (1359028740, 0), (1391611405060, 0), (1447429202688, 0), (1391611421444, 0), (1447429202690, 0), (1413505536, 0), (1391628198660, 0), (1447445979908, 0), (1413538304, 0), (1393820160, 0), (1393836547, 0), (17, 0), (1393820161, 0), (1645236738, 0), (1414566404, 0), (1327364, 0), (1413505538, 0), (1085702, 0), (807176, 0), (1413554690, 0), (1179959812, 0), (1347845, 0), (1632961026, 0), (1413538305, 0), (1413554692, 0), (1413538307, 0), (1081603, 0), (25256450, 0), (1134853, 0), (1442914820, 0), (1347846, 0)]
  | 1 => [(25223682, 0), (1342202368, 0), (1380611, 0), (1342235137, 0), (24832, 0), (1649459716, 0), (1632961024, 0), (1380614, 0), (42000900, 0), (1649721860, 0), (1413538306, 0), (58810882, 0), (90368, 0), (1632944642, 0), (1124098560, 0), (1632682498, 0), (1342235136, 0), (57600, 0), (10, 0), (15, 0), (1442914816, 0), (1342251521, 0), (73991, 0), (1649738244, 0), (25240064, 0), (58794497, 0), (5, 0), (3, 0), (4, 0), (1376512, 0), (1380608, 0), (57603, 0), (58794496, 0), (1413521924, 0), (1442914819, 0), (1310976, 0), (1632682496, 0), (7, 0), (16, 0), (1179959811, 0), (75588096, 0), (1413538308, 0), (1442914818, 0), (1359012356, 0), (24840, 0), (25240066, 0), (1413521925, 0), (42017284, 0), (75588098, 0), (1179959810, 0), (58794498, 0), (1085701, 0), (1327363, 0), (1342251520, 0), (73984, 0), (1393836548, 0), (58794500, 0), (1414550016, 0), (1649738245, 0), (1380613, 0), (1096024576, 0), (2, 0), (1413554688, 0), (1327365, 0)]
  | 2 => [(1662030341, 0), (1069319, 0), (1178690052, 0), (1645236737, 0), (1380617, 0), (90374, 0), (1179959809, 0), (24833, 0), (42033668, 0), (13, 0), (58810884, 0), (1085700, 0), (90375, 0), (1632682497, 0), (1632944641, 0), (1380612, 0), (1065229, 0), (1649738246, 0), (1327369, 0), (1360130, 0), (12, 0), (41220, 0), (573706, 0), (41221, 0), (1178690049, 0), (1380610, 0), (73988, 0), (25256449, 0), (75588100, 0), (58810881, 0), (1178690048, 0), (57607, 0), (73989, 0), (1413505537, 0), (25256448, 0), (58810880, 0), (24834, 0), (1178690050, 0), (1380615, 0), (75588097, 0), (1097984, 0), (1632961025, 0), (24839, 0), (1414550018, 0), (1096024577, 0), (90371, 0), (1085709, 0), (25223681, 0), (1360128, 0), (1360131, 0), (1342202369, 0), (1069312, 0), (1414566405, 0), (25223680, 0), (1442914817, 0), (25240065, 0), (1112818181, 0), (73986, 0), (1360129, 0), (1097986, 0), (1376517, 0), (1097985, 0), (1376516, 0), (1376518, 0)]
  | 3 => [(1380609, 0), (1097987, 0), (1097988, 0), (90370, 0), (1, 0), (1069314, 0), (73987, 0), (1069313, 0), (73985, 0), (1376515, 0), (90372, 0), (57604, 0), (90373, 0), (1360132, 0), (57602, 0), (57601, 0), (1376514, 0), (1376513, 0), (1310977, 0), (90369, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 6 => 30
  | 7 => 412
  | 8 => 414
  | 9 => 27
  | _ => 1
def S127_cpT_L6 : Nat → List Nat
  | 0 => [444548055044, 1213446750217, 2009058902034, 7568335241257, 141585416192, 498139922437, 1597777707020, 7085445152773, 9263061467151, 3573860728838, 7280975675429, 4858161659934, 1149445406728, 6428242673695, 1576069693446, 1600890863629, 9270212034604, 1349688950794, 3886465810440, 1632951140366, 8483861233707, 3497142976533, 7168902103076, 1828481662993, 3627730731030, 3839895404571, 5825799323680, 6044003205154, 6646739173391, 3725923844121, 1669254086671, 1794286223376, 2079499616275, 8562819727392, 584148123654, 3707183824920, 7378942951463, 3821490602010, 5080252547079, 4701476290589, 6010064404494, 338428231682, 7358294327334, 8120675991594, 371419906051, 2080059162629, 6036416036897, 6601939353635, 1049497567239, 1382537887755, 2616470011924, 4082974326812, 4428145098766, 5627405336607, 3838875926542, 7422879203368, 8701930569741, 254602510337, 3660579667991]
  | _ => []
def S127_cpT_L7_g0 : Nat → List Nat
  | 0 => [151824891986, 497912971429, 661139947620, 676146642994, 156173729847, 361680011306, 569007734786, 429645758530, 511607242831, 674541928489, 219132657678, 211002916965, 212791066687, 328095760499, 614351568937, 661581004918, 543103516713, 114344394813, 277446721583, 282223509526, 296615411840, 342814818345, 660707934388, 232176287745, 371033309247, 425689415731, 574172430509, 269502775314, 354984067185, 498205196353, 960233473, 209465638937, 481641627748, 399277686907, 648210284650, 328793587825, 239668363374, 283292205153, 285168959497, 435635093627, 629689483335, 127419285621, 378663141402, 117102936117, 372665548919, 511354798166, 665433800724, 220620193794, 409302597701, 478614257779, 515901096013, 642445410482, 437225586714, 520527282217, 663025680466, 27240693823, 243249250437, 27799191574, 83760447587, 406397059227, 60641640509, 242417926214, 347622735979, 135279018047]
  | 1 => [249485000804, 592958259233, 11649220661, 25565069373, 253459628123, 90977468521, 601087017077, 435466272852, 71793967106, 136081834047, 276238565516, 354441625750, 485935480852, 676340760625, 109158924397, 645035131059, 663059431511, 218140770325, 344532910228, 397244629092, 654570553386, 475001389114, 596848279601, 377901875211, 552429682826, 322918154387, 383033802794, 443154366485, 127029084276, 413596450889, 93142319198, 274551210123, 456752037909, 409212747860, 451895689226, 503241834566, 217092259977, 413459218501, 155660714084, 243956776982, 291755589657, 66661384283, 78919499817, 231705083974, 280251858982, 576008749104, 675016802488, 151491707003, 152831393911, 326716883061, 520232960009, 494808924289, 658350211198, 82172379191, 253778853908, 75008770144, 98394636354, 281509953562, 433941446719, 651001462854, 90668531816, 199725547522, 452663181373, 488921563205]
  | 2 => [560746266666, 590034895023, 5953421338, 52558364741, 449943961727, 562698125353, 664268570806, 392972009498, 102952468501, 401538482196, 33295171653, 500170686533, 61877846074, 187885158525, 408664211505, 409417547846, 459876401311, 52206764102, 430679654505, 487732150400, 531355992123, 540547743864, 545271840896, 49535909910, 131196452983, 193008631939, 400931160161, 512879100031, 463775924298, 467405635610, 658471321629, 318680924257, 31569215530, 159954567188, 373606645839, 438380724343, 471506616386, 573644800128, 68982341725, 363268145254, 427454758934, 105286336619, 259710255167, 306315198551, 367841312868, 385128857624, 56960221270, 515220373547, 528598368383, 96749158426, 587955896405, 85413724229, 74618568799, 137021227121, 287052005463, 376491868226, 597904850968, 447935086594, 493215416393, 10247274546, 56852217929, 354958311524, 488314568713, 627317080166]
  | 3 => [191499141166, 294972948595, 429532839969, 637664165929, 47037939765, 37589024841, 148705050634, 107451187299, 490499276919, 524497584241, 567944347650, 604222062613, 532338114683, 627363479607, 582789890114, 471699488818, 15391457334, 45048594511, 65813086277, 294560727105, 515283943450, 98909356111, 339170558039, 377900499021, 464589160555, 672659079285, 15906045990, 25546195004, 402587779204, 166076153969, 269940555800, 634339786908, 209920393284, 394220077209, 608715145286, 102096830507, 228540809354, 544783663217, 651043471475, 142214758486, 204554043453, 20262289434, 89707577417, 470898638967, 460081725573, 569242681355, 398969798735, 526427685009, 359252164628, 416765640747, 646317932585, 43458756685, 477358260386, 626752356374, 659189071882, 298805428279, 319569920087, 112948871217, 300756303951, 402395496599, 663537909873, 352666189879, 571410022572, 578014150755]
  | 4 => [59486699607, 377507348632, 606776983561, 616183955529, 671944999095, 80644669514, 300609175625, 301692158052, 644608229502, 49342447693, 70106939465, 89128697958, 51112771605, 103203209293, 274019123263, 621002948785, 34772221976, 571792621691, 652726632503, 86274670686, 409131352122, 434271813670, 613984829545, 541786505302, 37970772031, 80471851019, 133234950193, 163389374488, 250339983475, 390800736372, 655337324598, 114711003189, 24556142642, 209802035253, 542096883787, 603981807649, 550193659963, 162386214974, 403263651917, 530721538098, 24128651322, 76852166698, 176273096763, 321705345143, 207320252551, 215203643430, 289178255374, 547726884940, 669295968369, 187196440609, 247640358995, 655425536127, 448026312809, 251989196849, 162628829206, 251067695207, 504867520534, 587966840909, 679814955141, 295795228779, 558678540420, 535865720886, 660996096181, 504096817274]
  | 5 => [30214914113, 416896647314, 676655857826, 220827418743, 323069083649, 642643197962, 644176674849, 67831332956, 108033277973, 580213997719, 254633836598, 372937326719, 408128323740, 612507844692, 99428991030, 263969832971, 628062355577, 204497944578, 261218369585, 298885906564, 18552455224, 36963549255, 304688201873, 495753887773, 56576770114, 221608607881, 480005193825, 338261901395, 449350336555, 476442656929, 587435933721, 83159744581, 93318807590, 96992821311, 222411423768, 642947547306, 361012658222, 480004669597, 134291521610, 338233393173, 453360943253, 100583538787, 231094485058, 589536559217, 606748934205, 134785925240, 488245297271, 558445035583, 73456484440, 185493225585, 607048630273, 663269081151, 2591227950, 559599779866, 682335600651, 204799672454, 622475280489, 229512511553, 381298737198, 451567943738, 554674487412, 41069117499, 586072915969, 308982054962]
  | 6 => [336916578391, 442070270055, 514236153971, 43811471438, 45509312565, 52038074452, 103184662598, 581138514079, 66590408775, 591766159480, 245299478661, 559570944022, 667687387258, 572987408530, 463267430411, 624006987888, 87453597769, 495704146070, 599057301542, 402157076518, 500052983854, 658526896244, 109139460122, 176686694402, 330661232730, 266547036183, 327520550950, 160714129534, 439997169764, 669893525563, 487231914037, 556670320699, 177987846193, 249865895984, 280525340674, 443343372360, 220371746875, 440674746487, 177099702385, 387604676630, 448468549790, 313194774674, 377705332769, 643430744120, 32861323331, 49761878098, 463457419364, 128715325506, 681034579978, 25922306110, 327414317078, 518530007060, 537451233306, 48173023313, 55877566486, 451949887607, 505233014822, 112923902053, 222832820266, 371876626433, 505811042350, 38320472138, 475173945366, 569160695849]
  | 7 => [332328468509, 51500679251, 565862531243, 137342287993, 341382594571, 444291022902, 598765862996, 75683201121, 251335671892, 303518711890, 641921253450, 83609714779, 627224018966, 288121225322, 586297180310, 352292831298, 467809599611, 626578751588, 382867472481, 479158272011, 233590030358, 302053654589, 473336578089, 467751272468, 573287694451, 616911536197, 630827384947, 144168255609, 278564176013, 458132291687, 537135415432, 153468207229, 266038214717, 578347991106, 541745086514, 566850879541, 130487681077, 201797992531, 513499398224, 647766147230, 442790903962, 123448328218, 63625232422, 175022997621, 678754189431, 84801290303, 111224487989, 298586407017, 282775846926, 59714502744, 204294127716, 493220331684, 72093401154, 161891025023, 268796756021, 188064137319, 263316242526, 305307254822, 545334952007, 532321009833, 657739612227, 547403857958, 588919406618, 594557403312]
  | _ => []
def S127_cpT_L7_g1 : Nat → List Nat
  | 0 => [426051633198, 451535962225, 459976605856, 10562306099, 185351274538, 421691261085, 577876263031, 609379680298, 673712570454, 577581547574, 621205389385, 635121238070, 219003355179, 282858029198, 415385387105, 525253476463, 497629593624, 589490946177, 380121841751, 448481656881, 519596736625, 65439399989, 434548703243, 34022555718, 458050961478, 520318419112, 530893963305, 432887627798, 124453126258, 151651156092, 396086018059, 89992069149, 108016369727, 233434972184, 342226042946, 369834590229, 208587980820, 507879424041, 612142481482, 654798225508, 675671310479, 130083127414, 458448568344, 482118467711, 582610583573, 487645446224, 122977910897, 143742402613, 279352836199, 381113139262, 472046239768, 259737649178, 617772482654, 39987249201, 176838672497, 204418449434, 336620683273, 158477123708, 277838954529, 622369898534, 89609404519, 592656859252, 224119750667, 259012100184]
  | 1 => [295181549695, 338805391479, 671926779913, 458031149, 21193687097, 46094614548, 98191605831, 193274380420, 32811909186, 682039640134, 163929391115, 476899115121, 21338914854, 143852830842, 187476672599, 201392521338, 449294893085, 481478574227, 620784582722, 652300255301, 599912284270, 666368540763, 118246670360, 254646288405, 277625110627, 478173921337, 213246541960, 659092078612, 311689019403, 423958413386, 114871763028, 541365043284, 683049812027, 41576759372, 416225362025, 595409502325, 374733799569, 673765523563, 571112947754, 631023665190, 475058470934, 62360911961, 313792069642, 37581553736, 70105104395, 328269299773, 111815229502, 550050267192, 295936262287, 65350402097, 278133407754, 294647365691, 642684682286, 261293080601, 656594108489, 19477954581, 503601365159, 111167668334, 403367591938, 446666768499, 563250659407, 609316175931, 628490633279, 4647813167]
  | 2 => [270974910587, 349525377124, 148095107093, 678642647050, 341205581835, 417729871918, 619516264472, 515819569207, 526802616380, 45781090365, 103320780861, 59091845199, 379027652658, 508245704834, 571304706069, 94575984642, 24579211323, 63509757990, 225363361862, 315345076357, 396884377672, 515183149185, 86680862821, 432732045409, 471118053438, 633336234071, 31200247849, 40840396875, 163912941642, 461322846353, 502070706311, 47120777225, 288051036206, 30191058967, 446568202319, 122194100327, 588304547944, 63033507930, 280500961309, 553956343941, 603282210886, 624832086038, 382617518151, 374194110583, 492482789409, 9468444721, 299661721661, 492652462243, 101232082999, 312848678967, 82715607138, 269402701835, 353819230228, 658543018046, 88146772047, 128243073098, 161089060917, 466854281295, 126624661619, 222865391703, 63385698381, 56458018901, 66406973464, 200156774533]
  | 3 => [115867910203, 284183625771, 405966618772, 548822974564, 581259690066, 310245130288, 449566015529, 531710214271, 6788481072, 450862055501, 585608527951, 148529152074, 207117156373, 118997254193, 188282437693, 341903605815, 590634811519, 298799202367, 592165470230, 313414189102, 440872075278, 455055048765, 677506711723, 91603795977, 119491657839, 262934560905, 71419232298, 92440625229, 141161201781, 267283398730, 455354744833, 512570163242, 345586532501, 471148134477, 10860888116, 130918514742, 641900871739, 131872653381, 607181013089, 517204803697, 517926486077, 45509115984, 565844246698, 571930116180, 143121776642, 432714023012, 553116827668, 576471892079, 525776126004, 585553543342, 124793651253, 589902381133, 362772234391, 541386735638, 39050149908, 84699447396, 426938138724, 109215154194, 164784373888, 378259505177, 646519717942, 184356831362, 276512571466, 180616757269]
  | 4 => [183610900543, 615380549693, 671852724250, 385629487191, 511048089707, 17133338679, 122750500976, 273041457226, 564713816179, 495299395689, 353556103305, 101612191849, 489784999978, 648348237999, 226011447329, 432331554878, 491736858680, 628136476833, 27248754752, 535421583380, 101482430570, 108613009449, 136166506569, 154706640901, 228940316805, 495617441909, 559542894618, 658241749151, 69451513950, 106377773164, 332446498921, 72483930145, 574562566248, 32878755908, 338456281158, 508331950233, 680694972486, 319456215082, 497977983142, 37419417655, 270716829738, 303153545360, 403730858138, 586778083454, 88750686304, 129838022694, 553866428454, 37752995866, 88993300500, 431231991828, 450218426414, 178043748481, 651217010749, 356493492358, 119388110918]
  | _ => []
def S127_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L7_g0 (c % 8)
  | 1 => S127_cpT_L7_g1 (c % 8)
  | _ => []
def S127_cpT_L8_g0 : Nat → List Nat
  | 0 => [451113582710, 640936968398, 262608388195, 315930378425, 359000572092, 445308731474, 450409988273, 508897329291, 109353959542, 25287000217, 62639177925, 361750265950, 293137743988, 42298179744, 350961860761, 555610865754, 436380696658, 641643118710, 31849578681, 367020015625, 515399286981, 566406479971, 589304823834, 667934064716, 95673581636, 420947493024, 632990990426, 99391307785, 608045170896, 191502286941, 102814253150, 334994538505, 522088022155, 644951179354, 29684072457, 461325140117, 33107017804, 151343464624, 123510194323, 343627202608, 539064729666, 48475144386, 257962213571, 117186429115, 121793347760, 471049961595, 469357494445, 115758923877, 417479786690, 569469305040, 24389222587, 68883841209, 103838974046, 279727177882, 343170089083, 405347106934, 425850699915, 578315026637, 97407598686, 157026353267, 434850234515, 463714320578, 535574413521, 27700363340]
  | 1 => [127936954434, 316080324787, 460943196259, 606809489585, 115215237324, 30334517391, 220317351957, 368499753114, 58229719213, 146411094134, 554074570843, 42560127161, 150610116629, 172011487326, 451189997715, 34647113904, 272269508676, 582661570758, 244436238500, 176471998655, 514646802592, 242719391812, 441445711895, 670136729663, 290648228030, 328022425682, 584370683998, 147435815030, 307025084622, 432290922629, 678592577659, 422588776549, 113805951144, 139832656079, 514663448652, 541268967517, 608885342412, 654638776496, 141004439670, 409379602523, 562399346736, 529275158618, 38231670877, 560126820378, 48446570595, 132453564604, 171533795526, 326166380704, 627797065776, 483311288473, 625263444171, 63064637535, 444802531446, 511102877884, 43485823101, 295742406750, 338080497817, 430664908991, 572116041892, 226035171404, 268373262531, 447055593548, 583378599945, 626795741265]
  | 2 => [646967197744, 39990067281, 223105646682, 241300603077, 627967524982, 3818979420, 432149495810, 541593960587, 635471003843, 148503396549, 133793054925, 300485771354, 159039226064, 369882562750, 423443431542, 338103500954, 555474944123, 110893924433, 206661353498, 384413794480, 587828494475, 46007124016, 88849580209, 485767708876, 526908129465, 660157890608, 397198557327, 678854525081, 9335931068, 327491322058, 339339247734, 381677338809, 476545482955, 462596276367, 563262455856, 236566478941, 354247704666, 392889041098, 300586172479, 592046653506, 655265431706, 409667436697, 497704042664, 672816955593, 563920568368, 586556375135, 426523426825, 431627829338, 418177810441, 237920125107, 254719099029, 420199661755, 26886602906, 522446307337, 348470575113, 599071785120, 131902275752, 505339838532, 231159824477, 2184052883, 213027389645, 235537694744, 440795398298, 488268365977]
  | 3 => [235366973627, 2302541892, 28418900086, 205549404354, 261689180361, 529992450139, 96524435607, 165830459416, 418561130691, 506193117338, 180623442014, 287489851473, 494957101199, 259656581326, 458299473988, 534957916253, 612932059226, 576456491100, 5386535037, 257939734609, 265259384855, 425249865930, 475173748887, 635643494598, 371742212098, 453264277689, 52679082074, 79711305904, 347219820659, 512892272741, 341534834841, 461774651474, 525363249306, 183545364482, 515961782449, 130059206746, 398719778959, 94884528229, 398512095417, 480572670095, 658384945270, 261322637321, 329012543690, 100962271241, 365591134217, 531865206969, 191615401993, 333953433749, 472007770314, 430910210235, 344942641305, 415472353370, 74304651440, 487099924670, 177750212800, 538553942170, 587336384718, 37265408091, 170793500753, 280522850507, 4936171601, 104834007217, 203413586015, 222991024333]
  | 4 => [429494632541, 471832723664, 627540295798, 344102338753, 535785898152, 679663829040, 161723121851, 200637349956, 378102743216, 621818216627, 79996846179, 183559847962, 663181000847, 22746431673, 442316619930, 544313835717, 571717124221, 304919478409, 120470175826, 256016449715, 561267736752, 615178764290, 655489630298, 664713298014, 391140212944, 593042473153, 359481147589, 388539482297, 363587829947, 195230695492, 221347053768, 415871991993, 530950783166, 338403328026, 587750506704, 438656040969, 588714541119, 666705526850, 596348502206, 148811481182, 499028787268, 214169682073, 217536856270, 272639459504, 314977550483, 375989993571, 144579035334, 673552924681, 269939441867, 144462446787, 514463039631, 121372475545, 615518634174, 397925220542, 444755804362, 520560181329, 11512316093, 51665240259, 261713297434, 256367329306, 320319127747, 293278711890, 17522884689, 592596238362]
  | 5 => [594535514302, 624473931842, 555024384197, 96998326459, 452977623066, 622020591824, 382000169042, 532371996762, 55489855490, 666826309714, 153951272969, 485289689215, 519974289499, 14558560446, 192408322166, 197864325327, 374095610061, 628709327038, 468216512603, 659900072115, 22044278911, 118078701667, 257766523065, 285837295813, 393565503556, 439493329101, 415236686018, 498475401384, 558059880602, 164969316537, 115350503629, 121192972297, 325407408222, 547076833413, 207938453552, 210789204062, 297574138009, 200000798873, 295857291358, 532472004798, 138330439886, 141081968716, 349173776587, 416768983208, 152209064073, 395074863113, 458663461069, 604294414490, 668070772934, 438343761946, 99512156186, 143530197165, 516179034202, 407235854484, 188824223908, 465165418643, 593559158874, 317052092549, 320088899707, 471854153933, 548577083531, 560419373205, 247344857221, 652108169311]
  | 6 => [579615785028, 138208477260, 250381664460, 266518724802, 369004249206, 394086318179, 192209027195, 208711057502, 254386045046, 341170979001, 112712876150, 178119442441, 339454132342, 501737521176, 579589505173, 376529617089, 210451038289, 375616831693, 678054002835, 221112500421, 283405254665, 53920071879, 240980394079, 311928291521, 10134487106, 452996956365, 580044390402, 586091462820, 639506645083, 21050425438, 241246797906, 36822450344, 514249130065, 110528954571, 253003694082, 25510936767, 187118059568, 363685740704, 592780198037, 594687295582, 539350859915, 347921907920, 668850782393, 252307898486, 524980060236, 77463093416, 441065865353, 49629823163, 475820916828, 648215265470, 255124701392, 47912976552, 48548282461, 540883157171, 609697136829, 674608840880, 324588535955, 496542875797, 152276238475, 291577135195, 307856998543, 332350226585, 214573187154, 53731328198]
  | 7 => [262642991299, 572326412314, 606286381172, 286041178289, 558477738078, 561583620105, 24981340339, 532929118401, 437871575066, 451123937486, 55440441438, 638284136566, 149662335099, 418269888710, 407207477257, 231170965506, 282401505362, 377309626555, 390632898699, 560779755705, 191066734739, 305641029750, 578452193303, 212054900745, 272482369654, 325518753987, 344541429853, 187142439066, 321143374000, 491360092365, 648753447091, 98269528211, 500643790939, 600587370505, 351453839514, 375947067577, 527893463193, 580758405288, 303444328649, 458186227907, 510241997003, 602074579062, 537594626253, 176247996569, 258420310203, 644689100901, 99037282422, 500054622299, 149625110591, 193259176096, 441085591618, 441776275661, 632769151070, 258706374809, 79917875263, 371378356397, 453841125564, 563061915724, 188999139523, 201577267379, 516025024538, 571908489376, 26544701563, 173743997125]
  | _ => []
def S127_cpT_L8_g1 : Nat → List Nat
  | 0 => [250352304137, 674973810789, 86630137949, 224986726576, 311992778916, 650451419217, 172027150515, 253775249502, 485955534857, 531221250185, 594809848011, 559264694415, 612286136469, 191989940434, 219195572388, 444924231771, 187686256816, 571490304185, 59912683714, 601311805646, 29662380126, 310533423272, 658520670357, 126335189146, 219844837561, 430688174234, 68540563546, 635694940351, 657043292251, 677420728368, 115221921908, 484682432710, 608000540875, 676365992054, 302303215801, 362517627082, 248368595038, 341719515251, 58335821906, 111042363517, 277320761435, 278897950786, 501423800517, 70141542560, 84880916659, 678953025635, 280367333466, 371278348309, 519460749466, 254946115666, 296985952346, 297372090486, 650935140560, 83453673590, 352643055642, 362637754461, 308612300868, 374366077018, 75064279131, 171917443164, 193981579417, 163051208803, 466102452432, 26789150912]
  | 1 => [473908117596, 606971625563, 124274344131, 583251918981, 12848660659, 139147018434, 476579233910, 342522593486, 291965436022, 528702767152, 640657981608, 340050771977, 322494791878, 449067352154, 477127377056, 512219938959, 442512703690, 80880795741, 280264966235, 417911996567, 571584348336, 595763527798, 638713659508, 2934964409, 5830934696, 446703403102, 489041494169, 409479479412, 513752236126, 50701008964, 277491089431, 561614225509, 442081411265, 494079967379, 9623699610, 83211059368, 184026857611, 237578420409, 444045000780, 245929935016, 70385991880, 205782581424, 661645689040, 187442266138, 287694979081, 434647597235, 291710763199, 515744464962, 117735030810, 309247279251, 217987743753, 424280232, 25832194163, 555816779930, 574837817545, 392458600656, 522591862793, 30953636033, 327213121742, 363501977743, 548159553679, 404481507443, 483233824836, 293794742474]
  | 2 => [304222372008, 439298752709, 490300244086, 532638335161, 627506479307, 557349077110, 610905620482, 613557272719, 27839496273, 172583616676, 473512869954, 615006011556, 231039107154, 326708625476, 403805634733, 673741013195, 487387365544, 581609259098, 2990211081, 569138806793, 41447260278, 52417855685, 263261192331, 296031223995, 430173323428, 504790515859, 222950785123, 272093806615, 658989383770, 386498691096, 407098818714, 591756394650, 639229362329, 174446346334, 396115771525, 417982644401, 609666203824, 59382825051, 146613076121, 235603427475, 129945108659, 657154113690, 104739110988, 144896229470, 198759088296, 241097179323, 645918097551, 76905840835, 1248002130, 517109711046, 75188994124, 566195585115, 24374214772, 276139212968, 608194920635, 636973154515, 438858088644, 311556440074, 327733805264, 492495831193, 551466827875, 612735647826, 676324245658, 160541376721]
  | 3 => [415824937051, 625716560036, 549680775311, 166091030661, 401681416201, 549473091769, 631533666447, 124538454195, 412283633673, 458491625562, 96383795333, 251923267593, 155067809883, 218043187318, 300215238850, 645972164798, 57749995614, 83773358281, 190209917113, 251889188956, 511685296176, 556235292698, 319780945946, 356529471652, 75364171930, 188493070454, 428336545971, 65921351761, 108424396925, 322096726064, 365612957890, 7193624585, 21736849507, 647504461917, 572717465699, 132444192777, 355153281106, 677741658206, 458094805186, 611501539507, 69680169059, 163902062719, 321194491930, 384783089858, 608034422860, 476843474946, 593277616282, 673509212358, 170878632083, 455507837067, 25631784986, 3686203578, 131602645085, 162532622526, 542551375999, 136785297417, 391285047483, 517889720505, 29276635226, 101346836598, 86188294269, 359142916188, 79484682331, 497254203582]
  | 4 => [566832988345, 322873262259, 365211353285, 397973782722, 489116991693, 5874843835, 534402564244, 630226354382, 52293402820, 341928968273, 140616073307, 156895936655, 268485460165, 607265095881, 365130678425, 401331060784, 490649288880, 87188701386, 445393666254, 288013680666, 407516676190, 272333471897, 65757053022, 291804676260, 301736460482, 337809440844, 124612247687, 164339318874, 582605799515, 650123149321, 40784429183, 267308826822, 192489652325, 256246415369, 307494977627, 342646194269, 444239708242, 268014977123, 424329412699, 464168222743, 186539180041, 539256488029, 656011296915, 154679967862, 308198572125, 280365301968, 489727131787, 610043035797, 383149473868, 278648455261, 340399030477, 449626308617, 200492777626, 248517492759, 408727519417, 553894805513, 379919073289, 32653377545, 611575332932]
  | _ => []
def S127_cpT_L8 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => S127_cpT_L8_g0 (c % 8)
  | 1 => S127_cpT_L8_g1 (c % 8)
  | _ => []
def S127_cpT_L9 : Nat → List Nat
  | 0 => [889149653015, 1403872673883, 4343020584983, 2229902114908, 2906218889307, 6642044043287, 1913051349117, 5874959581193, 10161596137597, 754263195740, 6926603780221, 8039943700605, 3759098691607, 2127341486205, 9032390475901, 2027644780636, 2528993280092, 5951059591191, 7287301799959, 8575137415191, 6943803834377, 792380309527, 5045645934682, 7027258818651, 8686223949916, 2734926659709, 730937688156, 1901091094619, 5032599289879, 3237922799708, 4299216846939, 5476326441156, 7313626759293, 9973589016666, 600535597065, 1733702713436, 2518094643223, 3157842264154, 10249459859581, 2494599397468, 2570698162301, 5453292765309, 7471297396828, 426602922074, 9258539679753, 4067310764055, 7740403548183, 214257369180, 6559141986327, 8297660284951, 3600910188567, 8349494214781, 9600275775511]
  | _ => []
def S127_cpT : Nat → Nat → List Nat
  | 6 => S127_cpT_L6
  | 7 => S127_cpT_L7
  | 8 => S127_cpT_L8
  | 9 => S127_cpT_L9
  | _ => fun _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 4, 9, 9, 11, 12, 13, 13, 14, 14, 17, 19, 21, 23, 27, 27, 28, 29, 30, 34, 37, 39, 41, 41, 44, 45, 48, 51, 54, 57, 59]
  | _ => []
def S127_cbT_L7 : Nat → List Nat
  | 0 => [0, 4, 4, 7, 10, 11, 11, 13, 13, 16, 17, 17, 21, 23, 24, 24, 27, 30, 33, 35, 36, 36, 41, 41, 43, 47, 48, 50, 52, 54, 55, 57, 58, 60, 62, 63, 64, 66, 69, 71, 72, 76, 78, 79, 81, 81, 85, 85, 87, 89, 92, 94, 95, 97, 100, 101, 102, 105, 111, 115, 117, 119, 122, 124]
  | 1 => [126, 127, 130, 135, 135, 136, 138, 138, 140, 143, 145, 151, 156, 159, 159, 160, 160, 166, 168, 169, 174, 176, 177, 179, 180, 185, 187, 189, 190, 192, 196, 197, 199, 204, 206, 206, 207, 208, 209, 213, 213, 218, 218, 221, 224, 227, 231, 233, 236, 238, 239, 240, 243, 245, 246, 247, 249, 253, 256, 259, 260, 261, 265, 267]
  | 2 => [268, 272, 274, 275, 279, 280, 287, 288, 292, 293, 295, 296, 297, 300, 305, 308, 309, 310, 310, 310, 315, 317, 319, 320, 323, 324, 327, 330, 330, 330, 331, 334, 336, 337, 339, 340, 341, 344, 345, 347, 348, 349, 350, 351, 355, 356, 358, 359, 361, 362, 363, 364, 365, 367, 368, 372, 372, 375, 377, 381, 383, 385, 387, 392]
  | 3 => [394, 397, 398, 400, 403, 404, 406, 409, 411, 414, 416, 420, 420, 420, 422, 425, 428, 431, 431, 433, 435, 435, 437, 438, 441, 444, 444, 445, 445, 448, 449, 449, 451, 455, 459, 459, 461, 463, 466, 468, 471, 472, 472, 475, 479, 482, 483, 483, 483, 484, 488, 489, 490, 491, 493, 496, 497, 500, 503, 506, 507, 509, 511, 512]
  | 4 => [515, 515, 521, 524, 526, 526, 528, 530, 533, 535, 539, 540, 541, 541, 543, 548, 548, 553, 554, 556, 557, 558, 563, 565, 569, 572, 574, 574, 579, 581, 581, 584, 586, 588, 588, 589, 596, 598, 598, 600, 602, 604, 606, 606, 609, 612, 614, 616, 616, 617, 618, 618, 619, 622, 623, 624, 625, 628, 628, 629, 631, 633, 635, 639]
  | 5 => [642, 644, 647, 649, 649, 651, 655, 656, 657, 658, 662, 666, 671, 673, 675, 677, 679, 681, 682, 682, 683, 685, 688, 690, 694, 695, 696, 698, 699, 700, 701, 701, 702, 702, 704, 708, 709, 712, 715, 717, 717, 717, 720, 721, 721, 723, 724, 727, 730, 732, 736, 738, 741, 743, 744, 744, 745, 746, 748, 752, 754, 754, 756, 756]
  | 6 => [758, 761, 765, 767, 767, 771, 773, 777, 778, 779, 782, 786, 788, 792, 796, 796, 799, 801, 805, 807, 809, 810, 812, 812, 815, 819, 821, 822, 823]
  | _ => []
def S127_cbT_L8 : Nat → List Nat
  | 0 => [0, 2, 8, 9, 12, 13, 16, 18, 20, 24, 25, 27, 29, 30, 34, 35, 36, 38, 41, 43, 46, 47, 48, 50, 56, 57, 57, 58, 59, 60, 63, 68, 69, 72, 74, 75, 77, 79, 82, 83, 85, 88, 90, 91, 95, 96, 100, 102, 105, 106, 108, 112, 113, 114, 115, 117, 118, 122, 123, 123, 126, 129, 132, 133]
  | 1 => [134, 137, 138, 140, 140, 143, 145, 148, 149, 154, 156, 156, 156, 161, 163, 164, 164, 166, 169, 172, 174, 174, 176, 177, 180, 182, 184, 185, 186, 187, 192, 193, 198, 201, 202, 205, 209, 210, 216, 218, 221, 222, 222, 225, 227, 228, 229, 233, 234, 235, 238, 241, 242, 244, 246, 249, 252, 254, 259, 259, 262, 266, 267, 269]
  | 2 => [269, 269, 272, 273, 274, 278, 280, 280, 282, 284, 285, 289, 291, 292, 294, 295, 296, 296, 297, 302, 304, 305, 307, 308, 309, 312, 315, 317, 318, 322, 323, 326, 328, 329, 330, 333, 338, 338, 340, 344, 346, 348, 349, 350, 354, 357, 357, 360, 364, 369, 370, 370, 372, 373, 374, 374, 376, 376, 377, 378, 378, 382, 384, 385]
  | 3 => [390, 394, 395, 397, 398, 398, 399, 400, 403, 405, 405, 407, 408, 413, 415, 417, 419, 422, 424, 425, 427, 429, 431, 434, 435, 437, 438, 440, 440, 442, 446, 446, 447, 451, 453, 454, 456, 458, 460, 462, 463, 465, 467, 468, 468, 471, 475, 476, 479, 482, 484, 485, 486, 486, 490, 491, 491, 494, 496, 501, 502, 502, 506, 507]
  | 4 => [510, 514, 518, 523, 524, 525, 528, 530, 531, 531, 532, 532, 535, 538, 542, 546, 548, 549, 550, 551, 555, 558, 561, 564, 565, 565, 566, 568, 570, 572, 573, 575, 578, 580, 580, 583, 584, 587, 587, 588, 592, 592, 592, 593, 599, 601, 603, 605, 608, 610, 615, 616, 619, 620, 622, 624, 626, 627, 627, 629, 631, 633, 634, 637]
  | 5 => [638, 639, 645, 648, 650, 650, 652, 652, 652, 656, 657, 658, 660, 666, 666, 666, 669, 669, 669, 673, 673, 677, 680, 682, 687, 688, 690, 692, 693, 696, 697, 699, 703, 705, 706, 707, 711, 714, 714, 716, 717, 720, 726, 728, 731, 735, 735, 737, 738, 739, 740, 742, 744, 745, 749, 752, 754, 755, 757, 759, 760, 762, 764, 766]
  | 6 => [769, 769, 773, 776, 776, 776, 778, 782, 784, 785, 787, 789, 790, 793, 794, 798, 800, 805, 806, 808, 809, 811, 813, 816, 817, 819, 820, 821, 824, 825, 827]
  | _ => []
def S127_cbT_L9 : Nat → List Nat
  | 0 => [0, 3, 6, 9, 12, 13, 15, 15, 20, 21, 25, 26, 26, 29, 29, 34, 34, 37, 39, 43, 45, 46, 46, 47, 48, 49, 50, 53]
  | _ => []
def S127_cbT : Nat → Nat → List Nat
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
  | 1 => checkCutEntry dom_d1_1 roots_d1_1 9 s ws hint
  | 2 => checkCutEntry dom_d2_2 roots_d2_2 9 s ws hint
  | 3 => checkCutEntry dom_d4_0 roots_d4_0 8 s ws hint
  | 4 => checkCutEntry dom_d8_8 roots_d8_8 9 s ws hint
  | 5 => checkCutEntry dom_d16_16 roots_d16_16 8 s ws hint
  | 6 => checkCutEntry dom_d64_64 roots_d64_64 8 s ws hint
  | 7 => checkCutEntry dom_d2_0 roots_d2_0 8 s ws hint
  | 8 => checkCutEntry dom_d81_64 roots_d81_64 5 s ws hint
  | 9 => checkCutEntry dom_d4_4 roots_d4_4 7 s ws hint
  | 10 => checkCutEntry dom_d32_0 roots_d32_0 7 s ws hint
  | 11 => checkCutEntry dom_d33_32 roots_d33_32 5 s ws hint
  | 12 => checkCutEntry dom_d66_0 roots_d66_0 6 s ws hint
  | 13 => checkCutEntry dom_d48_16 roots_d48_16 6 s ws hint
  | 14 => checkCutEntry dom_d35_32 roots_d35_32 4 s ws hint
  | 15 => checkCutEntry dom_d37_32 roots_d37_32 4 s ws hint
  | 16 => checkCutEntry dom_d8_0 roots_d8_0 6 s ws hint
  | 17 => checkCutEntry dom_d72_64 roots_d72_64 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d64_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d32_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d8_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_64 _ hc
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
theorem S127_z4 : ∀ i, 0 ≤ i → i < 0 → S127_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z5 : ∀ i, 0 ≤ i → i < 1 → S127_Z 5 i = true :=
  span_ok (by decide +kernel : span (S127_Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z6 : ∀ i, 0 ≤ i → i < 4 → S127_Z 6 i = true :=
  span_ok (by decide +kernel : span (S127_Z 6) 4 0 = true)
theorem S127_z7_0 : span (S127_Z 7) 4 0 = true := by decide +kernel
theorem S127_z7_1 : span (S127_Z 7) 4 4 = true := by decide +kernel
theorem S127_z7_2 : span (S127_Z 7) 4 8 = true := by decide +kernel
theorem S127_z7_3 : span (S127_Z 7) 4 12 = true := by decide +kernel
theorem S127_z7_4 : span (S127_Z 7) 4 16 = true := by decide +kernel
theorem S127_z7_5 : span (S127_Z 7) 4 20 = true := by decide +kernel
theorem S127_z7_6 : span (S127_Z 7) 1 24 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 25 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok S127_z7_1 i (by omega) (by omega) else span_ok S127_z7_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok S127_z7_3 i (by omega) (by omega) else span_ok S127_z7_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok S127_z7_5 i (by omega) (by omega) else span_ok S127_z7_6 i (by omega) (by omega))))
theorem S127_z8_0 : span (S127_Z 8) 4 0 = true := by decide +kernel
theorem S127_z8_1 : span (S127_Z 8) 4 4 = true := by decide +kernel
theorem S127_z8_2 : span (S127_Z 8) 4 8 = true := by decide +kernel
theorem S127_z8_3 : span (S127_Z 8) 4 12 = true := by decide +kernel
theorem S127_z8_4 : span (S127_Z 8) 4 16 = true := by decide +kernel
theorem S127_z8_5 : span (S127_Z 8) 4 20 = true := by decide +kernel
theorem S127_z8_6 : span (S127_Z 8) 4 24 = true := by decide +kernel
theorem S127_z8_7 : span (S127_Z 8) 4 28 = true := by decide +kernel
theorem S127_z8_8 : span (S127_Z 8) 4 32 = true := by decide +kernel
theorem S127_z8_9 : span (S127_Z 8) 2 36 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 38 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 20 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else span_ok S127_z8_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok S127_z8_2 i (by omega) (by omega) else (if h3 : i < 16 then span_ok S127_z8_3 i (by omega) (by omega) else span_ok S127_z8_4 i (by omega) (by omega)))) else (if h1 : i < 28 then (if h2 : i < 24 then span_ok S127_z8_5 i (by omega) (by omega) else span_ok S127_z8_6 i (by omega) (by omega)) else (if h2 : i < 32 then span_ok S127_z8_7 i (by omega) (by omega) else (if h3 : i < 36 then span_ok S127_z8_8 i (by omega) (by omega) else span_ok S127_z8_9 i (by omega) (by omega)))))
theorem S127_z9_0 : span (S127_Z 9) 4 0 = true := by decide +kernel
theorem S127_z9_1 : span (S127_Z 9) 4 4 = true := by decide +kernel
theorem S127_z9_2 : span (S127_Z 9) 4 8 = true := by decide +kernel
theorem S127_z9 : ∀ i, 0 ≤ i → i < 12 → S127_Z 9 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z9_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok S127_z9_1 i (by omega) (by omega) else span_ok S127_z9_2 i (by omega) (by omega)))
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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 15]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112707__k11_aux

theorem PEqualNP.Outside.V_meta_112707__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302026548492961116873523470532608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302026548492961116873523470532608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112707__k11_aux.upper, PEqualNP.Outside.V_meta_112707__k11_aux.lower⟩
