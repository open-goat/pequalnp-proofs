import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112410__k11_aux

def tabT : ℕ := 0xffe0ece0ff000000 * 2 ^ 64 + 0xe0c0000000000000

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

def dom_d43_41 : Nat := (2449995580684894208 * 18446744073709551616 + 2449995580684894208)
set_option maxRecDepth 100000 in
def roots_d43_41 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd43_41_pairsG : List (Nat × Nat) := [(45, 61), (45, 109), (57, 61), (57, 121), (105, 109), (105, 121)]
set_option maxRecDepth 100000 in
def Sd43_41_r1sG : List Nat := [45, 45, 57, 57, 105, 105]
set_option maxRecDepth 100000 in
def Sd43_41_r2sG : List Nat := [61, 109, 61, 121, 109, 121]
def Sd43_41_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd43_41_pool6G : List Nat := []
def Sd43_41_xsM : List Nat := roots_d43_41.map (· &&& dom_d43_41)
def Sd43_41_goalM : Nat := goalT &&& dom_d43_41
def Sd43_41_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd43_41_dictT : Nat → List Nat
  | 0 => [(2305878193585782784 * 18446744073709551616 + 2305878193585782784), (2449958197289549824 * 18446744073709551616 + 2449958197289549824), (2449995580684894208 * 18446744073709551616 + 0)]
  | _ => []
def Sd43_41_wireAt (i : Nat) : Nat := (Sd43_41_dictT (i / 64)).getD (i % 64) 0
def Sd43_41_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd43_41_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd43_41_stT : Nat → Nat → List (List Nat)
  | 2 => Sd43_41_stT_L2
  | 3 => Sd43_41_stT_L3
  | _ => fun _ => []
def Sd43_41_SS (s j : Nat) : List Nat := ((Sd43_41_stT s (j / 64)).getD (j % 64) []).map Sd43_41_wireAt
def Sd43_41_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd43_41_SS s j).map (fun w => (w, projBit Sd43_41_r1sG w, projBit Sd43_41_r2sG w))
theorem Sd43_41_SD_eq (s j : Nat) :
    Sd43_41_SD s j = (Sd43_41_SS s j).map (fun w => (w, projBit Sd43_41_r1sG w, projBit Sd43_41_r2sG w)) := rfl
def Sd43_41_htAt (s i : Nat) : Nat := hk 0 (Sd43_41_SS s i)
def Sd43_41_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd43_41_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd43_41_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd43_41_btT : Nat → Nat → List Nat
  | 2 => Sd43_41_btT_L2
  | 3 => Sd43_41_btT_L3
  | _ => fun _ => []
def Sd43_41_btAt (s b : Nat) : Nat := (Sd43_41_btT s (b / 64)).getD (b % 64) 0
def Sd43_41_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd43_41_htAt s) (Sd43_41_NN s) h1 4 (Sd43_41_btAt s (h1 % Sd43_41_BM s))
def Sd43_41_idx (s : Nat) (zs : List Nat) : Nat := Sd43_41_idxH s (hk 0 zs)
def Sd43_41_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd43_41_CM : Nat → Nat
  | _ => 1
def Sd43_41_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd43_41_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd43_41_cbAt (s b : Nat) : Nat := (Sd43_41_cbT s (b / 64)).getD (b % 64) 0
def Sd43_41_cpAt (s i : Nat) : Nat := (Sd43_41_cpT s (i / 64)).getD (i % 64) 0
def Sd43_41_cvAt (k : Nat) : Nat :=
  let e := (Sd43_41_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd43_41_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd43_41_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd43_41_cpAt s) (fun k => Sd43_41_checkCutByIdx s ws (Sd43_41_cvAt k)) (h1 / Sd43_41_CM s) 12
    (Sd43_41_cbAt s (h1 % Sd43_41_CM s)) (Sd43_41_cbAt s (h1 % Sd43_41_CM s + 1))
def Sd43_41_cutHit (s : Nat) (ws : List Nat) : Bool := Sd43_41_cutHitH s (hk 0 ws) ws
theorem Sd43_41_cutHitH_sound {u ys} (h : Sd43_41_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d43_41 Sd43_41_goalM u ys := by
  unfold Sd43_41_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd43_41_checkCutByIdx u ys (Sd43_41_cvAt k) = true := hk1
  unfold Sd43_41_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd43_41_cutHit_sound {u ys} (h : Sd43_41_cutHit u ys = true) : ¬ RunD dom_d43_41 Sd43_41_goalM u ys := Sd43_41_cutHitH_sound h
def Sd43_41_symsG : List (List (Nat × Nat)) := []
theorem Sd43_41_symsG_ok : Sd43_41_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d43_41 == dom_d43_41) && (applyMoves ms Sd43_41_goalM == Sd43_41_goalM)) = true := by decide +kernel
def Sd43_41_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, 18446462603027742720, 48), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd43_41_xsG : List Nat := [(2305878193585782784 * 18446744073709551616 + 2305878193585782784), (2449958197289549824 * 18446744073709551616 + 2449958197289549824), (2449995580684894208 * 18446744073709551616 + 0)]
def Sd43_41_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd43_41_symsG cz (hk 0 cz)
def Sd43_41_oriC (zs : List Nat) : List Nat := capply dom_d43_41 Sd43_41_goalM (csel (ckeys Sd43_41_xsG Sd43_41_goalM zs) Sd43_41_netG) zs
def Sd43_41_ori (zs : List Nat) : List Nat := Sd43_41_oriP (Sd43_41_oriC zs)
theorem Sd43_41_ori_ok {u ys} (h : RunD dom_d43_41 Sd43_41_goalM u ys) : RunD dom_d43_41 Sd43_41_goalM u (Sd43_41_ori ys) :=
  pickMin_runD 0 (Sd43_41_oriC ys) (capply_runD (csel (ckeys Sd43_41_xsG Sd43_41_goalM ys) Sd43_41_netG) ys h) Sd43_41_symsG (Sd43_41_oriC ys) (hk 0 (Sd43_41_oriC ys)) Sd43_41_symsG_ok (capply_runD (csel (ckeys Sd43_41_xsG Sd43_41_goalM ys) Sd43_41_netG) ys h)
def Sd43_41_Z (s : Nat) := bar dom_d43_41 Sd43_41_goalM Sd43_41_pairsG Sd43_41_r1sG Sd43_41_r2sG Sd43_41_mpG Sd43_41_SD Sd43_41_SS Sd43_41_NN Sd43_41_htAt Sd43_41_idxH Sd43_41_ori 0 Sd43_41_pool6G Sd43_41_cutHitH s
theorem Sd43_41_z0 : ∀ i, 0 ≤ i → i < 0 → Sd43_41_Z 0 i = true := by omega
theorem Sd43_41_z1 : ∀ i, 0 ≤ i → i < 0 → Sd43_41_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_41_z2 : ∀ i, 0 ≤ i → i < 1 → Sd43_41_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd43_41_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_41_z3 : ∀ i, 0 ≤ i → i < 1 → Sd43_41_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd43_41_Z 3) 1 0 = true)
theorem Sd43_41_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd43_41_NN s, Sd43_41_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd43_41_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_41_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_41_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_41_z3 i (Nat.zero_le i) hi
def Sd43_41_RootG (s : Nat) : Bool :=
  scr dom_d43_41 Sd43_41_goalM s Sd43_41_pool6G Sd43_41_xsM || Sd43_41_cutHit s (Sd43_41_ori Sd43_41_xsM) || found Sd43_41_SS Sd43_41_NN Sd43_41_idx s (Sd43_41_ori Sd43_41_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_41_rootChecked : span Sd43_41_RootG 2 2 = true := by decide +kernel
theorem Sd43_41_proper_failG : ∀ zs ∈ Sd43_41_xsM.sublists, zs ≠ Sd43_41_xsM → unorientedCov Sd43_41_pairsG zs = false := by decide +kernel
theorem Sd43_41_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d43_41 Sd43_41_goalM s Sd43_41_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd43_41_rootChecked s hmin (by omega)
  unfold Sd43_41_RootG at hr
  rw [scr_no Sd43_41_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd43_41_cutHit_sound hcut (Sd43_41_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd43_41_SD_eq (by decide +kernel) Sd43_41_ori_ok Sd43_41_cutHitH_sound Sd43_41_checked s hs _ hf.1 (Run.perm hf.2 (Sd43_41_ori_ok h))
theorem Sd43_41_noCircuit : Lower dom_d43_41 roots_d43_41 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd43_41_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd43_41_proper_failG Sd43_41_noRunFull
theorem low_d43_41 : Lower dom_d43_41 roots_d43_41 goalT 4 := Sd43_41_noCircuit

def dom_d35_33 : Nat := (2459565875921944576 * 18446744073709551616 + 2459565875921944576)
set_option maxRecDepth 100000 in
def roots_d35_33 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_33 : Lower dom_d35_33 roots_d35_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449995580684894208 * 18446744073709551616 + 2449995580684894208), 53, 61)] (by decide +kernel) (by decide +kernel) low_d43_41

def dom_d51_49 : Nat := (2459528346497712128 * 18446744073709551616 + 2459528346497712128)
set_option maxRecDepth 100000 in
def roots_d51_49 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_49 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d51_49 : Lower dom_d43_41 roots_d43_41 (applyMoves isoMv_d51_49 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d43_41
theorem low_d51_49 : Lower dom_d51_49 roots_d51_49 goalT 4 :=
  lower_iso isoMv_d51_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_49

def dom_d49_49 : Nat := (12297641732488560640 * 18446744073709551616 + 12297641732488560640)
set_option maxRecDepth 100000 in
def roots_d49_49 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_49 : Lower dom_d49_49 roots_d49_49 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113385990848512 * 18446744073709551616 + 9838113385990848512), 53, 55)] (by decide +kernel) (by decide +kernel) low_d51_49

def dom_d41_41 : Nat := (12249977903424471040 * 18446744073709551616 + 12249977903424471040)
set_option maxRecDepth 100000 in
def roots_d41_41 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d41_41 : Lower dom_d41_41 roots_d41_41 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982322739576832 * 18446744073709551616 + 9799982322739576832), 105, 107)] (by decide +kernel) (by decide +kernel) low_d43_41

def dom_d35_35 : Nat := (9838263503687778304 * 18446744073709551616 + 9838263503687778304)
set_option maxRecDepth 100000 in
def roots_d35_35 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd35_35_pairsG : List (Nat × Nat) := [(39, 55), (39, 103), (43, 107), (47, 63), (47, 111), (51, 55), (59, 63), (59, 123), (99, 103), (99, 107), (115, 119), (115, 123)]
set_option maxRecDepth 100000 in
def Sd35_35_r1sG : List Nat := [39, 39, 43, 47, 47, 51, 59, 59, 99, 99, 115, 115]
set_option maxRecDepth 100000 in
def Sd35_35_r2sG : List Nat := [55, 103, 107, 63, 111, 55, 63, 123, 103, 107, 119, 123]
def Sd35_35_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd35_35_pool6G : List Nat := []
def Sd35_35_xsM : List Nat := roots_d35_35.map (· &&& dom_d35_35)
def Sd35_35_goalM : Nat := goalT &&& dom_d35_35
def Sd35_35_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd35_35_dictT : Nat → List Nat
  | 0 => [(9259542121117908992 * 18446744073709551616 + 9259542121117908992), (9799982322739576832 * 18446744073709551616 + 9799982322739576832), (9838113385990848512 * 18446744073709551616 + 9838113385990848512), (9838263503687778304 * 18446744073709551616 + 0)]
  | _ => []
def Sd35_35_wireAt (i : Nat) : Nat := (Sd35_35_dictT (i / 64)).getD (i % 64) 0
def Sd35_35_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd35_35_stT : Nat → Nat → List (List Nat)
  | 3 => Sd35_35_stT_L3
  | _ => fun _ => []
def Sd35_35_SS (s j : Nat) : List Nat := ((Sd35_35_stT s (j / 64)).getD (j % 64) []).map Sd35_35_wireAt
def Sd35_35_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd35_35_SS s j).map (fun w => (w, projBit Sd35_35_r1sG w, projBit Sd35_35_r2sG w))
theorem Sd35_35_SD_eq (s j : Nat) :
    Sd35_35_SD s j = (Sd35_35_SS s j).map (fun w => (w, projBit Sd35_35_r1sG w, projBit Sd35_35_r2sG w)) := rfl
def Sd35_35_htAt (s i : Nat) : Nat := hk 0 (Sd35_35_SS s i)
def Sd35_35_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd35_35_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd35_35_btT : Nat → Nat → List Nat
  | 3 => Sd35_35_btT_L3
  | _ => fun _ => []
def Sd35_35_btAt (s b : Nat) : Nat := (Sd35_35_btT s (b / 64)).getD (b % 64) 0
def Sd35_35_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd35_35_htAt s) (Sd35_35_NN s) h1 4 (Sd35_35_btAt s (h1 % Sd35_35_BM s))
def Sd35_35_idx (s : Nat) (zs : List Nat) : Nat := Sd35_35_idxH s (hk 0 zs)
def Sd35_35_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd35_35_CM : Nat → Nat
  | _ => 1
def Sd35_35_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd35_35_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd35_35_cbAt (s b : Nat) : Nat := (Sd35_35_cbT s (b / 64)).getD (b % 64) 0
def Sd35_35_cpAt (s i : Nat) : Nat := (Sd35_35_cpT s (i / 64)).getD (i % 64) 0
def Sd35_35_cvAt (k : Nat) : Nat :=
  let e := (Sd35_35_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd35_35_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd35_35_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd35_35_cpAt s) (fun k => Sd35_35_checkCutByIdx s ws (Sd35_35_cvAt k)) (h1 / Sd35_35_CM s) 12
    (Sd35_35_cbAt s (h1 % Sd35_35_CM s)) (Sd35_35_cbAt s (h1 % Sd35_35_CM s + 1))
def Sd35_35_cutHit (s : Nat) (ws : List Nat) : Bool := Sd35_35_cutHitH s (hk 0 ws) ws
theorem Sd35_35_cutHitH_sound {u ys} (h : Sd35_35_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d35_35 Sd35_35_goalM u ys := by
  unfold Sd35_35_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd35_35_checkCutByIdx u ys (Sd35_35_cvAt k) = true := hk1
  unfold Sd35_35_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd35_35_cutHit_sound {u ys} (h : Sd35_35_cutHit u ys = true) : ¬ RunD dom_d35_35 Sd35_35_goalM u ys := Sd35_35_cutHitH_sound h
def Sd35_35_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
theorem Sd35_35_symsG_ok : Sd35_35_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d35_35 == dom_d35_35) && (applyMoves ms Sd35_35_goalM == Sd35_35_goalM)) = true := by decide +kernel
def Sd35_35_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd35_35_xsG : List Nat := []
def Sd35_35_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd35_35_symsG cz (hk 0 cz)
def Sd35_35_oriC (zs : List Nat) : List Nat := capply dom_d35_35 Sd35_35_goalM (csel (ckeys Sd35_35_xsG Sd35_35_goalM zs) Sd35_35_netG) zs
def Sd35_35_ori (zs : List Nat) : List Nat := Sd35_35_oriP (Sd35_35_oriC zs)
theorem Sd35_35_ori_ok {u ys} (h : RunD dom_d35_35 Sd35_35_goalM u ys) : RunD dom_d35_35 Sd35_35_goalM u (Sd35_35_ori ys) :=
  pickMin_runD 0 (Sd35_35_oriC ys) (capply_runD (csel (ckeys Sd35_35_xsG Sd35_35_goalM ys) Sd35_35_netG) ys h) Sd35_35_symsG (Sd35_35_oriC ys) (hk 0 (Sd35_35_oriC ys)) Sd35_35_symsG_ok (capply_runD (csel (ckeys Sd35_35_xsG Sd35_35_goalM ys) Sd35_35_netG) ys h)
def Sd35_35_Z (s : Nat) := bar dom_d35_35 Sd35_35_goalM Sd35_35_pairsG Sd35_35_r1sG Sd35_35_r2sG Sd35_35_mpG Sd35_35_SD Sd35_35_SS Sd35_35_NN Sd35_35_htAt Sd35_35_idxH Sd35_35_ori 0 Sd35_35_pool6G Sd35_35_cutHitH s
theorem Sd35_35_z0 : ∀ i, 0 ≤ i → i < 0 → Sd35_35_Z 0 i = true := by omega
theorem Sd35_35_z1 : ∀ i, 0 ≤ i → i < 0 → Sd35_35_Z 1 i = true := by omega
theorem Sd35_35_z2 : ∀ i, 0 ≤ i → i < 0 → Sd35_35_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_35_z3 : ∀ i, 0 ≤ i → i < 1 → Sd35_35_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd35_35_Z 3) 1 0 = true)
theorem Sd35_35_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd35_35_NN s, Sd35_35_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd35_35_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_35_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_35_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_35_z3 i (Nat.zero_le i) hi
def Sd35_35_RootG (s : Nat) : Bool :=
  scr dom_d35_35 Sd35_35_goalM s Sd35_35_pool6G Sd35_35_xsM || Sd35_35_cutHit s (Sd35_35_ori Sd35_35_xsM) || found Sd35_35_SS Sd35_35_NN Sd35_35_idx s (Sd35_35_ori Sd35_35_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_35_rootChecked : span Sd35_35_RootG 1 3 = true := by decide +kernel
theorem Sd35_35_proper_failG : ∀ zs ∈ Sd35_35_xsM.sublists, zs ≠ Sd35_35_xsM → unorientedCov Sd35_35_pairsG zs = false := by decide +kernel
theorem Sd35_35_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d35_35 Sd35_35_goalM s Sd35_35_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd35_35_rootChecked s hmin (by omega)
  unfold Sd35_35_RootG at hr
  rw [scr_no Sd35_35_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd35_35_cutHit_sound hcut (Sd35_35_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd35_35_SD_eq (by decide +kernel) Sd35_35_ori_ok Sd35_35_cutHitH_sound Sd35_35_checked s hs _ hf.1 (Run.perm hf.2 (Sd35_35_ori_ok h))
theorem Sd35_35_noCircuit : Lower dom_d35_35 roots_d35_35 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd35_35_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd35_35_proper_failG Sd35_35_noRunFull
theorem low_d35_35 : Lower dom_d35_35 roots_d35_35 goalT 4 := Sd35_35_noCircuit

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd33_33_pairsG : List (Nat × Nat) := [(37, 101), (39, 55), (39, 103), (43, 107), (45, 61), (45, 109), (47, 63), (47, 111), (51, 55), (53, 55), (53, 61), (53, 117), (57, 61), (57, 121), (59, 63), (59, 123), (97, 101), (99, 103), (99, 107), (105, 107), (105, 109), (105, 121), (113, 117), (113, 121), (115, 119), (115, 123)]
set_option maxRecDepth 100000 in
def Sd33_33_r1sG : List Nat := [37, 39, 39, 43, 45, 45, 47, 47, 51, 53, 53, 53, 57, 57, 59, 59, 97, 99, 99, 105, 105, 105, 113, 113, 115, 115]
set_option maxRecDepth 100000 in
def Sd33_33_r2sG : List Nat := [101, 55, 103, 107, 61, 109, 63, 111, 55, 55, 61, 117, 61, 121, 63, 123, 101, 103, 107, 107, 109, 121, 117, 121, 119, 123]
def Sd33_33_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd33_33_pool6G : List Nat := []
def Sd33_33_xsM : List Nat := roots_d33_33.map (· &&& dom_d33_33)
def Sd33_33_goalM : Nat := goalT &&& dom_d33_33
def Sd33_33_NN : Nat → Nat
  | 3 => 4
  | 4 => 20
  | 5 => 40
  | 6 => 11
  | 7 => 1
  | _ => 0
def Sd33_33_dictT : Nat → List Nat
  | 0 => [(9838263503687778304 * 18446744073709551616 + 9838263503687778304), (11574427651397386240 * 18446744073709551616 + 0), (12249977903424471040 * 18446744073709551616 + 11529390967928913920), (12297641732488560640 * 18446744073709551616 + 11574251042342174720), (11574427651397386240 * 18446744073709551616 + 11574427651397386240), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12297791850185490432 * 18446744073709551616 + 9838263503687778304), (12297829379609722880 * 18446744073709551616 + 11574251042342174720), (12295014586892943360 * 18446744073709551616 + 12249977903424471040), (12297818341543772160 * 18446744073709551616 + 12297641732488560640), (12297829379609722880 * 18446744073709551616 + 11574427651397386240), (9838263503687778304 * 18446744073709551616 + 9259542121117908992), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (723390690146385920 * 18446744073709551616 + 12297641732488560640), (12297829379609722880 * 18446744073709551616 + 0), (12144141697273561088 * 18446744073709551616 + 12144141697273561088), (12249977903424471040 * 18446744073709551616 + 0), (11529390967928913920 * 18446744073709551616 + 11529390967928913920), (12295014586892943360 * 18446744073709551616 + 11574427651397386240), (12153149033967255552 * 18446744073709551616 + 9838263503687778304), (12294826982721454080 * 18446744073709551616 + 11574251042342174720), (12297829379609722880 * 18446744073709551616 + 11529390967928913920), (12288221700977328128 * 18446744073709551616 + 12288221700977328128), (12297829379609722880 * 18446744073709551616 + 11529215046068469760), (11574251042342174720 * 18446744073709551616 + 11574251042342174720), (12295003591776665600 * 18446744073709551616 + 12295003591776665600), (12249790986447749120 * 18446744073709551616 + 12249790986447749120), 12297829379609722880, 723401728212336640, (11574427651397386240 * 18446744073709551616 + 12297829379609722880), (12153149033967255552 * 18446744073709551616 + 0), (723390690146385920 * 18446744073709551616 + 723390690146385920), (12297829379609722880 * 18446744073709551616 + 12249790986447749120), (723401728212336640 * 18446744073709551616 + 0), (12297818341543772160 * 18446744073709551616 + 11574427651397386240), (720586935495557120 * 18446744073709551616 + 720586935495557120), (723401728212336640 * 18446744073709551616 + 723401728212336640), (187647121162240 * 18446744073709551616 + 187647121162240), (47851476185251840 * 18446744073709551616 + 47851476185251840), (723578337267548160 * 18446744073709551616 + 723578337267548160), (11574251042342174720 * 18446744073709551616 + 0), (768438411680808960 * 18446744073709551616 + 768438411680808960), (12249790986447749120 * 18446744073709551616 + 0), (48038393161973760 * 18446744073709551616 + 48038393161973760), (723401728212336640 * 18446744073709551616 + 12297829379609722880), (2459565875921944576 * 18446744073709551616 + 2459565875921944576), (12297641732488560640 * 18446744073709551616 + 0), (12153149033967255552 * 18446744073709551616 + 12153149033967255552)]
  | _ => []
def Sd33_33_wireAt (i : Nat) : Nat := (Sd33_33_dictT (i / 64)).getD (i % 64) 0
def Sd33_33_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [4, 5, 6, 7], [0, 8, 9, 10], [11, 1, 5, 3]]
  | _ => []
def Sd33_33_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 12, 10], [13, 0, 4, 5, 14], [0, 4, 8, 9, 14], [4, 15, 16, 12, 14], [0, 17, 18, 12, 14], [4, 19, 8, 12, 14], [0, 1, 8, 12, 10], [0, 1, 5, 3, 14], [11, 4, 5, 3, 14], [0, 1, 5, 3, 10], [0, 4, 2, 3, 14], [0, 4, 5, 3, 14], [0, 4, 5, 20, 14], [0, 1, 5, 18, 12], [11, 1, 5, 12, 10], [0, 4, 16, 12, 21], [1, 19, 5, 12, 10], [4, 16, 22, 12, 14], [0, 4, 5, 12, 23], [0, 24, 5, 25, 14]]
  | _ => []
def Sd33_33_stT_L5 : Nat → List (List Nat)
  | 0 => [[1, 4, 19, 5, 12, 14], [0, 24, 4, 26, 5, 14], [27, 0, 4, 5, 12, 14], [28, 0, 4, 5, 12, 14], [0, 1, 5, 12, 10], [0, 4, 29, 5, 12, 14], [0, 4, 2, 5, 12, 14], [0, 4, 30, 5, 12, 14], [31, 0, 4, 5, 12, 14], [0, 4, 5, 12, 14, 32], [33, 0, 4, 5, 12, 14], [0, 4, 5, 12, 34, 14], [0, 4, 5, 18, 12, 14], [35, 0, 4, 5, 12, 14], [27, 36, 0, 5, 12], [37, 38, 0, 4, 14], [4, 5, 22, 12, 14], [0, 1, 5, 12, 14, 10], [39, 0, 4, 5, 12, 14], [38, 36, 0, 12, 14], [0, 40, 4, 5, 12, 14], [0, 4, 5, 3, 14], [0, 1, 4, 5, 12, 14], [11, 4, 5, 12, 14, 10], [41, 0, 4, 5, 12, 14], [0, 17, 4, 16, 12, 14], [0, 4, 42, 5, 12, 14], [0, 1, 4, 8, 12, 14], [27, 0, 4, 5, 12], [4, 26, 5, 22, 12, 14], [43, 0, 4, 5, 12, 14], [37, 36, 0, 5, 14], [4, 5, 12, 6, 14], [0, 4, 5, 12, 14, 10], [44, 0, 4, 5, 12, 14], [36, 45, 5, 12, 14], [0, 1, 4, 16, 5, 12], [4, 19, 5, 12, 14], [0, 4, 5, 3, 14, 10], [4, 5, 46, 12, 6, 14]]
  | _ => []
def Sd33_33_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 16, 5, 12, 14], [0, 4, 47, 5, 12, 14], [0, 4, 5, 12, 14], [0, 4, 5, 12, 14, 10], [0, 1, 4, 5, 12, 14], [45, 4, 5, 12, 14], [27, 0, 4, 5, 12], [0, 4, 26, 5, 12, 14], [27, 0, 4, 5, 12, 14], [0, 4, 5, 46, 12, 14], [37, 0, 4, 5, 14]]
  | _ => []
def Sd33_33_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 12, 14]]
  | _ => []
def Sd33_33_stT : Nat → Nat → List (List Nat)
  | 3 => Sd33_33_stT_L3
  | 4 => Sd33_33_stT_L4
  | 5 => Sd33_33_stT_L5
  | 6 => Sd33_33_stT_L6
  | 7 => Sd33_33_stT_L7
  | _ => fun _ => []
def Sd33_33_SS (s j : Nat) : List Nat := ((Sd33_33_stT s (j / 64)).getD (j % 64) []).map Sd33_33_wireAt
def Sd33_33_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd33_33_SS s j).map (fun w => (w, projBit Sd33_33_r1sG w, projBit Sd33_33_r2sG w))
theorem Sd33_33_SD_eq (s j : Nat) :
    Sd33_33_SD s j = (Sd33_33_SS s j).map (fun w => (w, projBit Sd33_33_r1sG w, projBit Sd33_33_r2sG w)) := rfl
def Sd33_33_htAt (s i : Nat) : Nat := hk 0 (Sd33_33_SS s i)
def Sd33_33_BM : Nat → Nat
  | 3 => 7
  | 4 => 31
  | 5 => 61
  | 6 => 17
  | 7 => 2
  | _ => 1
def Sd33_33_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 1, 3]
  | _ => []
def Sd33_33_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 9, 11, 14, 14, 15, 16, 19]
  | _ => []
def Sd33_33_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 1, 2, 4, 4, 5, 5, 5, 5, 5, 6, 6, 9, 10, 11, 11, 12, 13, 13, 14, 15, 15, 15, 15, 16, 16, 17, 18, 18, 19, 20, 20, 20, 20, 20, 24, 25, 26, 26, 26, 27, 28, 29, 30, 30, 31, 31, 32, 32, 33, 33, 33, 35, 38, 38, 39, 39]
  | _ => []
def Sd33_33_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 1, 1, 2, 3, 3, 4, 6, 7, 8, 8, 10, 11]
  | _ => []
def Sd33_33_btT_L7 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd33_33_btT : Nat → Nat → List Nat
  | 3 => Sd33_33_btT_L3
  | 4 => Sd33_33_btT_L4
  | 5 => Sd33_33_btT_L5
  | 6 => Sd33_33_btT_L6
  | 7 => Sd33_33_btT_L7
  | _ => fun _ => []
def Sd33_33_btAt (s b : Nat) : Nat := (Sd33_33_btT s (b / 64)).getD (b % 64) 0
def Sd33_33_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd33_33_htAt s) (Sd33_33_NN s) h1 4 (Sd33_33_btAt s (h1 % Sd33_33_BM s))
def Sd33_33_idx (s : Nat) (zs : List Nat) : Nat := Sd33_33_idxH s (hk 0 zs)
def Sd33_33_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (4, 0), (790785, 0), (1, 0), (528641, 0), (528642, 0), (3, 0), (5, 0), (266498, 0), (540928, 0)]
  | _ => []
def Sd33_33_CM : Nat → Nat
  | 4 => 13
  | 5 => 30
  | 6 => 5
  | _ => 1
def Sd33_33_cpT_L4 : Nat → List Nat
  | 0 => [3715009478656, 983965564929, 5790363615232, 17310935810050, 2804806451202, 408873271296, 705195540482, 15293028499462, 698385956865, 6258180292613, 10559126372354, 11771658174467, 7754301702149, 10499740467204, 18437495848962, 2856651194371, 15353556107265, 19373750026240, 835971448833, 3287907106820, 4131522674692, 16723005210625, 18321316839424, 4096971767808, 17669524094978]
  | _ => []
def Sd33_33_cpT_L5 : Nat → List Nat
  | 0 => [751282421764, 6407128481792, 7245444874247, 553088712704, 664922095616, 2509157564416, 4285625991175, 5340330196994, 6443263393792, 3797379055618, 2691865378820, 3400539832320, 4020301398016, 8395291688960, 1861207064585, 2263992762369, 4728868438016, 72393424898, 7246635597825, 771626893316, 648711503876, 2921714352129, 6108189097988, 104347140098, 1237844557828, 496513253380, 1491759005696, 412771221508, 496053190663, 4124090236932, 6243318890497, 1084818980865, 3281322901514, 4419881336832, 6238330486784, 3635570933768, 565797715972, 2683842854912, 2860663308292, 5565416931329, 7203354312708, 183257530369, 2084527538177, 2885226921986, 3516569485316, 460085329920, 1457675501572, 2432790691841, 7365107449857, 8197285019652, 1226916757504, 1704812806152, 4572440166402, 6794297212932, 8012531957760, 2988994068484, 842844995584, 3725295812608]
  | _ => []
def Sd33_33_cpT_L6 : Nat → List Nat
  | 0 => [1099545444353, 21099417174020, 2760512241664, 37459913474049, 17933964738564, 16103057326080, 20403238993920, 22351775203332]
  | _ => []
def Sd33_33_cpT : Nat → Nat → List Nat
  | 4 => Sd33_33_cpT_L4
  | 5 => Sd33_33_cpT_L5
  | 6 => Sd33_33_cpT_L6
  | _ => fun _ => []
def Sd33_33_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 4, 5, 5, 8, 11, 12, 15, 17, 18, 22, 23, 25]
  | _ => []
def Sd33_33_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 3, 9, 10, 14, 14, 17, 19, 20, 23, 25, 27, 31, 32, 32, 35, 36, 37, 37, 38, 41, 45, 48, 50, 53, 54, 54, 55, 56, 58]
  | _ => []
def Sd33_33_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 2, 4, 5, 8]
  | _ => []
def Sd33_33_cbT : Nat → Nat → List Nat
  | 4 => Sd33_33_cbT_L4
  | 5 => Sd33_33_cbT_L5
  | 6 => Sd33_33_cbT_L6
  | _ => fun _ => []
def Sd33_33_cbAt (s b : Nat) : Nat := (Sd33_33_cbT s (b / 64)).getD (b % 64) 0
def Sd33_33_cpAt (s i : Nat) : Nat := (Sd33_33_cpT s (i / 64)).getD (i % 64) 0
def Sd33_33_cvAt (k : Nat) : Nat :=
  let e := (Sd33_33_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd33_33_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d35_33 roots_d35_33 5 s ws hint
  | 1 => checkCutEntry dom_d49_49 roots_d49_49 5 s ws hint
  | 2 => checkCutEntry dom_d41_41 roots_d41_41 5 s ws hint
  | 3 => checkCutEntry dom_d43_41 roots_d43_41 4 s ws hint
  | 4 => checkCutEntry dom_d35_35 roots_d35_35 4 s ws hint
  | 5 => checkCutEntry dom_d51_49 roots_d51_49 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d51_49 _ hc
  · contradiction
theorem Sd33_33_cutHit_sound {u ys} (h : Sd33_33_cutHit u ys = true) : ¬ RunD dom_d33_33 Sd33_33_goalM u ys := Sd33_33_cutHitH_sound h
def Sd33_33_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_z3 : ∀ i, 0 ≤ i → i < 4 → Sd33_33_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd33_33_Z 3) 4 0 = true)
theorem Sd33_33_z4_0 : span (Sd33_33_Z 4) 4 0 = true := by decide +kernel
theorem Sd33_33_z4_1 : span (Sd33_33_Z 4) 4 4 = true := by decide +kernel
theorem Sd33_33_z4_2 : span (Sd33_33_Z 4) 4 8 = true := by decide +kernel
theorem Sd33_33_z4_3 : span (Sd33_33_Z 4) 4 12 = true := by decide +kernel
theorem Sd33_33_z4_4 : span (Sd33_33_Z 4) 4 16 = true := by decide +kernel
theorem Sd33_33_z4 : ∀ i, 0 ≤ i → i < 20 → Sd33_33_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd33_33_z4_0 i (by omega) (by omega) else span_ok Sd33_33_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd33_33_z4_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd33_33_z4_3 i (by omega) (by omega) else span_ok Sd33_33_z4_4 i (by omega) (by omega))))
theorem Sd33_33_z5_0 : span (Sd33_33_Z 5) 4 0 = true := by decide +kernel
theorem Sd33_33_z5_1 : span (Sd33_33_Z 5) 4 4 = true := by decide +kernel
theorem Sd33_33_z5_2 : span (Sd33_33_Z 5) 4 8 = true := by decide +kernel
theorem Sd33_33_z5_3 : span (Sd33_33_Z 5) 4 12 = true := by decide +kernel
theorem Sd33_33_z5_4 : span (Sd33_33_Z 5) 4 16 = true := by decide +kernel
theorem Sd33_33_z5_5 : span (Sd33_33_Z 5) 4 20 = true := by decide +kernel
theorem Sd33_33_z5_6 : span (Sd33_33_Z 5) 4 24 = true := by decide +kernel
theorem Sd33_33_z5_7 : span (Sd33_33_Z 5) 4 28 = true := by decide +kernel
theorem Sd33_33_z5_8 : span (Sd33_33_Z 5) 4 32 = true := by decide +kernel
theorem Sd33_33_z5_9 : span (Sd33_33_Z 5) 4 36 = true := by decide +kernel
theorem Sd33_33_z5 : ∀ i, 0 ≤ i → i < 40 → Sd33_33_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 20 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok Sd33_33_z5_0 i (by omega) (by omega) else span_ok Sd33_33_z5_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok Sd33_33_z5_2 i (by omega) (by omega) else (if h3 : i < 16 then span_ok Sd33_33_z5_3 i (by omega) (by omega) else span_ok Sd33_33_z5_4 i (by omega) (by omega)))) else (if h1 : i < 28 then (if h2 : i < 24 then span_ok Sd33_33_z5_5 i (by omega) (by omega) else span_ok Sd33_33_z5_6 i (by omega) (by omega)) else (if h2 : i < 32 then span_ok Sd33_33_z5_7 i (by omega) (by omega) else (if h3 : i < 36 then span_ok Sd33_33_z5_8 i (by omega) (by omega) else span_ok Sd33_33_z5_9 i (by omega) (by omega)))))
theorem Sd33_33_z6_0 : span (Sd33_33_Z 6) 4 0 = true := by decide +kernel
theorem Sd33_33_z6_1 : span (Sd33_33_Z 6) 4 4 = true := by decide +kernel
theorem Sd33_33_z6_2 : span (Sd33_33_Z 6) 3 8 = true := by decide +kernel
theorem Sd33_33_z6 : ∀ i, 0 ≤ i → i < 11 → Sd33_33_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd33_33_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd33_33_z6_1 i (by omega) (by omega) else span_ok Sd33_33_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_z7 : ∀ i, 0 ≤ i → i < 1 → Sd33_33_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd33_33_Z 7) 1 0 = true)
theorem Sd33_33_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd33_33_NN s, Sd33_33_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd33_33_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_33_z7 i (Nat.zero_le i) hi
def Sd33_33_RootG (s : Nat) : Bool :=
  scr dom_d33_33 Sd33_33_goalM s Sd33_33_pool6G Sd33_33_xsM || Sd33_33_cutHit s (Sd33_33_ori Sd33_33_xsM) || found Sd33_33_SS Sd33_33_NN Sd33_33_idx s (Sd33_33_ori Sd33_33_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_rootChecked : span Sd33_33_RootG 4 4 = true := by decide +kernel
theorem Sd33_33_proper_failG : ∀ zs ∈ Sd33_33_xsM.sublists, zs ≠ Sd33_33_xsM → unorientedCov Sd33_33_pairsG zs = false := by decide +kernel
theorem Sd33_33_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d33_33 Sd33_33_goalM s Sd33_33_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd33_33_rootChecked s hmin (by omega)
  unfold Sd33_33_RootG at hr
  rw [scr_no Sd33_33_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd33_33_cutHit_sound hcut (Sd33_33_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd33_33_SD_eq (by decide +kernel) Sd33_33_ori_ok Sd33_33_cutHitH_sound Sd33_33_checked s hs _ hf.1 (Run.perm hf.2 (Sd33_33_ori_ok h))
theorem Sd33_33_noCircuit : Lower dom_d33_33 roots_d33_33 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd33_33_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd33_33_proper_failG Sd33_33_noRunFull
theorem low_d33_33 : Lower dom_d33_33 roots_d33_33 goalT 8 := Sd33_33_noCircuit

def dom_d15_13 : Nat := (2305878194122661888 * 18446744073709551616 + 2305878194122661888)
set_option maxRecDepth 100000 in
def roots_d15_13 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_13 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4042322160 * 18446744073709551616 + 4042322160), 28), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d15_13 : Lower dom_d43_41 roots_d43_41 (applyMoves isoMv_d15_13 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d43_41
theorem low_d15_13 : Lower dom_d15_13 roots_d15_13 goalT 4 :=
  lower_iso isoMv_d15_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_13

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2305878194122661888 * 18446744073709551616 + 2305878194122661888), 53, 61)] (by decide +kernel) (by decide +kernel) low_d15_13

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

def dom_d7_7 : Nat := (9259542123273814144 * 18446744073709551616 + 9259542123273814144)
set_option maxRecDepth 100000 in
def roots_d7_7 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_7 : Lower dom_d7_7 roots_d7_7 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 87, 95)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d23_21 : Nat := (2314850209007403008 * 18446744073709551616 + 2314850209007403008)
set_option maxRecDepth 100000 in
def roots_d23_21 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_21 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d23_21 : Lower dom_d43_41 roots_d43_41 (applyMoves isoMv_d23_21 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d43_41
theorem low_d23_21 : Lower dom_d23_21 roots_d23_21 goalT 4 :=
  lower_iso isoMv_d23_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_21

def dom_d21_21 : Nat := (11574251045037015040 * 18446744073709551616 + 11574251045037015040)
set_option maxRecDepth 100000 in
def roots_d21_21 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_21 : Lower dom_d21_21 roots_d21_21 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259400836029612032 * 18446744073709551616 + 9259400836029612032), 53, 55)] (by decide +kernel) (by decide +kernel) low_d23_21

def dom_d5_5 : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
set_option maxRecDepth 100000 in
def roots_d5_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_5_pairsG : List (Nat × Nat) := [(23, 55), (29, 61), (29, 93), (31, 63), (31, 95), (37, 101), (39, 55), (39, 103), (45, 61), (45, 109), (47, 63), (47, 111), (53, 55), (53, 61), (53, 117), (69, 101), (71, 103), (77, 93), (77, 109), (79, 95), (79, 111), (85, 93), (85, 117), (87, 95), (87, 119)]
set_option maxRecDepth 100000 in
def Sd5_5_r1sG : List Nat := [23, 29, 29, 31, 31, 37, 39, 39, 45, 45, 47, 47, 53, 53, 53, 69, 71, 77, 77, 79, 79, 85, 85, 87, 87]
set_option maxRecDepth 100000 in
def Sd5_5_r2sG : List Nat := [55, 61, 93, 63, 95, 101, 55, 103, 61, 109, 63, 111, 55, 61, 117, 101, 103, 93, 109, 95, 111, 93, 117, 95, 119]
def Sd5_5_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd5_5_pool6G : List Nat := []
def Sd5_5_xsM : List Nat := roots_d5_5.map (· &&& dom_d5_5)
def Sd5_5_goalM : Nat := goalT &&& dom_d5_5
def Sd5_5_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd5_5_dictT : Nat → List Nat
  | 0 => [(9259542123273814144 * 18446744073709551616 + 9259542123273814144), (11529390970613309440 * 18446744073709551616 + 11529390970613309440), (11574251045037015040 * 18446744073709551616 + 11574251042342174720), (11574427651397386240 * 18446744073709551616 + 0), (11574427651397386240 * 18446744073709551616 + 11574427651397386240), (11574427654092267680 * 18446744073709551616 + 0), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (11574427654092267680 * 18446744073709551616 + 11574427651397386240), (11529390970613309440 * 18446744073709551616 + 11529390967928913920), (2694881440 * 18446744073709551616 + 2694881440), 11574427654092267680]
  | _ => []
def Sd5_5_wireAt (i : Nat) : Nat := (Sd5_5_dictT (i / 64)).getD (i % 64) 0
def Sd5_5_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd5_5_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 4, 5], [0, 1, 6, 3, 7], [0, 8, 6, 4, 5]]
  | _ => []
def Sd5_5_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 6, 5], [0, 1, 6, 3, 4, 5], [10, 0, 1, 6, 4, 5], [9, 0, 1, 6, 4, 5], [0, 1, 6, 4, 5, 7], [10, 0, 1, 6, 4]]
  | _ => []
def Sd5_5_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 6, 4, 5]]
  | _ => []
def Sd5_5_stT : Nat → Nat → List (List Nat)
  | 3 => Sd5_5_stT_L3
  | 4 => Sd5_5_stT_L4
  | 5 => Sd5_5_stT_L5
  | 6 => Sd5_5_stT_L6
  | _ => fun _ => []
def Sd5_5_SS (s j : Nat) : List Nat := ((Sd5_5_stT s (j / 64)).getD (j % 64) []).map Sd5_5_wireAt
def Sd5_5_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd5_5_SS s j).map (fun w => (w, projBit Sd5_5_r1sG w, projBit Sd5_5_r2sG w))
theorem Sd5_5_SD_eq (s j : Nat) :
    Sd5_5_SD s j = (Sd5_5_SS s j).map (fun w => (w, projBit Sd5_5_r1sG w, projBit Sd5_5_r2sG w)) := rfl
def Sd5_5_htAt (s i : Nat) : Nat := hk 0 (Sd5_5_SS s i)
def Sd5_5_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd5_5_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_5_btT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2]
  | _ => []
def Sd5_5_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 2, 3, 4, 5, 5]
  | _ => []
def Sd5_5_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd5_5_btT : Nat → Nat → List Nat
  | 3 => Sd5_5_btT_L3
  | 4 => Sd5_5_btT_L4
  | 5 => Sd5_5_btT_L5
  | 6 => Sd5_5_btT_L6
  | _ => fun _ => []
def Sd5_5_btAt (s b : Nat) : Nat := (Sd5_5_btT s (b / 64)).getD (b % 64) 0
def Sd5_5_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_5_htAt s) (Sd5_5_NN s) h1 4 (Sd5_5_btAt s (h1 % Sd5_5_BM s))
def Sd5_5_idx (s : Nat) (zs : List Nat) : Nat := Sd5_5_idxH s (hk 0 zs)
def Sd5_5_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (1, 0), (3, 0), (0, 0)]
  | _ => []
def Sd5_5_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd5_5_cpT_L4 : Nat → List Nat
  | 0 => [30787863642114, 47204976361475, 65130476011523, 2518895296512, 22593304330241, 17078526083073, 70225940578307]
  | _ => []
def Sd5_5_cpT_L5 : Nat → List Nat
  | 0 => [2243869605888, 10751563530243, 16250277920770, 9046101327874, 15404248662019, 2662894206976, 12284040314882, 3512021090306, 4435463897091, 11801244073987, 7519499452417, 499052904448, 2779622211584, 10054475186178, 16173721059330, 8799814352899, 9581853933568, 9715847659523, 13113833029632, 3748687904770, 5912120066051, 12128779042819, 14147658776579, 10117858459651, 5567750275075, 6483783581697, 8896714964995, 4986626637824, 6397349658624, 7667527909379]
  | _ => []
def Sd5_5_cpT : Nat → Nat → List Nat
  | 4 => Sd5_5_cpT_L4
  | 5 => Sd5_5_cpT_L5
  | _ => fun _ => []
def Sd5_5_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 4, 5, 7]
  | _ => []
def Sd5_5_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 5, 7, 8, 10, 11, 15, 19, 20, 23, 24, 24, 26, 26, 27, 30]
  | _ => []
def Sd5_5_cbT : Nat → Nat → List Nat
  | 4 => Sd5_5_cbT_L4
  | 5 => Sd5_5_cbT_L5
  | _ => fun _ => []
def Sd5_5_cbAt (s b : Nat) : Nat := (Sd5_5_cbT s (b / 64)).getD (b % 64) 0
def Sd5_5_cpAt (s i : Nat) : Nat := (Sd5_5_cpT s (i / 64)).getD (i % 64) 0
def Sd5_5_cvAt (k : Nat) : Nat :=
  let e := (Sd5_5_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd5_5_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_5 roots_d7_5 5 s ws hint
  | 1 => checkCutEntry dom_d7_7 roots_d7_7 5 s ws hint
  | 2 => checkCutEntry dom_d15_13 roots_d15_13 4 s ws hint
  | 3 => checkCutEntry dom_d21_21 roots_d21_21 5 s ws hint
  | _ => false
def Sd5_5_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd5_5_cpAt s) (fun k => Sd5_5_checkCutByIdx s ws (Sd5_5_cvAt k)) (h1 / Sd5_5_CM s) 12
    (Sd5_5_cbAt s (h1 % Sd5_5_CM s)) (Sd5_5_cbAt s (h1 % Sd5_5_CM s + 1))
def Sd5_5_cutHit (s : Nat) (ws : List Nat) : Bool := Sd5_5_cutHitH s (hk 0 ws) ws
theorem Sd5_5_cutHitH_sound {u ys} (h : Sd5_5_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d5_5 Sd5_5_goalM u ys := by
  unfold Sd5_5_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd5_5_checkCutByIdx u ys (Sd5_5_cvAt k) = true := hk1
  unfold Sd5_5_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_21 _ hc
  · contradiction
theorem Sd5_5_cutHit_sound {u ys} (h : Sd5_5_cutHit u ys = true) : ¬ RunD dom_d5_5 Sd5_5_goalM u ys := Sd5_5_cutHitH_sound h
def Sd5_5_symsG : List (List (Nat × Nat)) := []
theorem Sd5_5_symsG_ok : Sd5_5_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_5 == dom_d5_5) && (applyMoves ms Sd5_5_goalM == Sd5_5_goalM)) = true := by decide +kernel
def Sd5_5_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd5_5_xsG : List Nat := []
def Sd5_5_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_5_symsG cz (hk 0 cz)
def Sd5_5_oriC (zs : List Nat) : List Nat := capply dom_d5_5 Sd5_5_goalM (csel (ckeys Sd5_5_xsG Sd5_5_goalM zs) Sd5_5_netG) zs
def Sd5_5_ori (zs : List Nat) : List Nat := Sd5_5_oriP (Sd5_5_oriC zs)
theorem Sd5_5_ori_ok {u ys} (h : RunD dom_d5_5 Sd5_5_goalM u ys) : RunD dom_d5_5 Sd5_5_goalM u (Sd5_5_ori ys) :=
  pickMin_runD 0 (Sd5_5_oriC ys) (capply_runD (csel (ckeys Sd5_5_xsG Sd5_5_goalM ys) Sd5_5_netG) ys h) Sd5_5_symsG (Sd5_5_oriC ys) (hk 0 (Sd5_5_oriC ys)) Sd5_5_symsG_ok (capply_runD (csel (ckeys Sd5_5_xsG Sd5_5_goalM ys) Sd5_5_netG) ys h)
def Sd5_5_Z (s : Nat) := bar dom_d5_5 Sd5_5_goalM Sd5_5_pairsG Sd5_5_r1sG Sd5_5_r2sG Sd5_5_mpG Sd5_5_SD Sd5_5_SS Sd5_5_NN Sd5_5_htAt Sd5_5_idxH Sd5_5_ori 0 Sd5_5_pool6G Sd5_5_cutHitH s
theorem Sd5_5_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_5_Z 0 i = true := by omega
theorem Sd5_5_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_5_Z 1 i = true := by omega
theorem Sd5_5_z2 : ∀ i, 0 ≤ i → i < 0 → Sd5_5_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_5_z3 : ∀ i, 0 ≤ i → i < 1 → Sd5_5_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd5_5_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_5_z4 : ∀ i, 0 ≤ i → i < 3 → Sd5_5_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd5_5_Z 4) 3 0 = true)
theorem Sd5_5_z5_0 : span (Sd5_5_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_5_z5_1 : span (Sd5_5_Z 5) 2 4 = true := by decide +kernel
theorem Sd5_5_z5 : ∀ i, 0 ≤ i → i < 6 → Sd5_5_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_5_z5_0 i (by omega) (by omega) else span_ok Sd5_5_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_5_z6 : ∀ i, 0 ≤ i → i < 1 → Sd5_5_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd5_5_Z 6) 1 0 = true)
theorem Sd5_5_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd5_5_NN s, Sd5_5_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd5_5_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_5_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_5_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_5_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_5_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_5_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_5_z6 i (Nat.zero_le i) hi
def Sd5_5_RootG (s : Nat) : Bool :=
  scr dom_d5_5 Sd5_5_goalM s Sd5_5_pool6G Sd5_5_xsM || Sd5_5_cutHit s (Sd5_5_ori Sd5_5_xsM) || found Sd5_5_SS Sd5_5_NN Sd5_5_idx s (Sd5_5_ori Sd5_5_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_5_rootChecked : span Sd5_5_RootG 3 4 = true := by decide +kernel
theorem Sd5_5_proper_failG : ∀ zs ∈ Sd5_5_xsM.sublists, zs ≠ Sd5_5_xsM → unorientedCov Sd5_5_pairsG zs = false := by decide +kernel
theorem Sd5_5_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d5_5 Sd5_5_goalM s Sd5_5_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd5_5_rootChecked s hmin (by omega)
  unfold Sd5_5_RootG at hr
  rw [scr_no Sd5_5_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd5_5_cutHit_sound hcut (Sd5_5_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd5_5_SD_eq (by decide +kernel) Sd5_5_ori_ok Sd5_5_cutHitH_sound Sd5_5_checked s hs _ hf.1 (Run.perm hf.2 (Sd5_5_ori_ok h))
theorem Sd5_5_noCircuit : Lower dom_d5_5 roots_d5_5 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd5_5_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd5_5_proper_failG Sd5_5_noRunFull
theorem low_d5_5 : Lower dom_d5_5 roots_d5_5 goalT 7 := Sd5_5_noCircuit

def dom_d9_9 : Nat := (12249977906276641280 * 18446744073709551616 + 12249977906276641280)
set_option maxRecDepth 100000 in
def roots_d9_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d9_9 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446462603027742720, 48), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d9_9 : Lower dom_d5_5 roots_d5_5 (applyMoves isoMv_d9_9 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d5_5
theorem low_d9_9 : Lower dom_d9_9 roots_d9_9 goalT 7 :=
  lower_iso isoMv_d9_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d9_9

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 51, 55)] (by decide +kernel) (by decide +kernel) low_d7_7

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 2314885530818453536), 57, 61)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d67_67 : Nat := (9838263505978427528 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_67 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d67_67 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446744069414584320, 32)]
theorem lowT_d67_67 : Lower dom_d35_35 roots_d35_35 (applyMoves isoMv_d67_67 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d35_35
theorem low_d67_67 : Lower dom_d67_67 roots_d67_67 goalT 4 :=
  lower_iso isoMv_d67_67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d67_67

def dom_d11_11 : Nat := (9799982325021313024 * 18446744073709551616 + 9799982325021313024)
set_option maxRecDepth 100000 in
def roots_d11_11 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_11 : Lower dom_d11_11 roots_d11_11 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 59, 63)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(23, 55), (25, 89), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (37, 101), (39, 55), (39, 103), (43, 107), (45, 61), (45, 109), (47, 63), (47, 111), (51, 55), (53, 55), (53, 61), (53, 117), (57, 61), (57, 121), (59, 63), (59, 123), (69, 101), (71, 103), (73, 89), (75, 91), (75, 107), (77, 93), (77, 109), (79, 95), (79, 111), (81, 89), (83, 91), (85, 93), (85, 117), (87, 95), (87, 119), (97, 101), (99, 103), (99, 107), (105, 107), (105, 109), (105, 121), (113, 117), (113, 121), (115, 119), (115, 123)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [23, 25, 27, 29, 29, 31, 31, 37, 39, 39, 43, 45, 45, 47, 47, 51, 53, 53, 53, 57, 57, 59, 59, 69, 71, 73, 75, 75, 77, 77, 79, 79, 81, 83, 85, 85, 87, 87, 97, 99, 99, 105, 105, 105, 113, 113, 115, 115]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [55, 89, 91, 61, 93, 63, 95, 101, 55, 103, 107, 61, 109, 63, 111, 55, 55, 61, 117, 61, 121, 63, 123, 101, 103, 89, 91, 107, 93, 109, 95, 111, 89, 91, 93, 117, 95, 119, 101, 103, 107, 107, 109, 121, 117, 121, 119, 123]
def Sd1_1_mpG : Nat := 2 ^ 48 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 4 => 2
  | 5 => 26
  | 6 => 108
  | 7 => 131
  | 8 => 21
  | 9 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(9838263505978427528 * 18446744073709551616 + 9838263505978427528), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (12249977906276641280 * 18446744073709551616 + 0), (12295003594639319200 * 18446744073709551616 + 12249790989299875840), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12249790989299875840 * 18446744073709551616 + 0), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12297791853048793224 * 18446744073709551616 + 9838263505978427528), (12297829379609722880 * 18446744073709551616 + 12297641732488560640), (11574427654092267680 * 18446744073709551616 + 11574251045037015040), (12297829382473034410 * 18446744073709551616 + 0), (12153149036796881064 * 18446744073709551616 + 12144106515728992392), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12288221703838402696 * 18446744073709551616 + 12288221703838402696), (11574427654092267680 * 18446744073709551616 + 0), (47851476196393130 * 18446744073709551616 + 47851476196393130), (12297641735351828480 * 18446744073709551616 + 0), (48038393161973760 * 18446744073709551616 + 12297829379609722880), 12297829382473034410, (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (12249940522881288192 * 18446744073709551616 + 12249940522881288192), (12297829382473034410 * 18446744073709551616 + 11529215048752824320), (187647121205930 * 18446744073709551616 + 12297829382473034410), (187647121205930 * 18446744073709551616 + 12297641735351828480), (12297829382473034410 * 18446744073709551616 + 12297641735351828480), (614891466976168072 * 18446744073709551616 + 614891466976168072), (45212605339443360 * 18446744073709551616 + 11574427654092267680), (11574427654092267680 * 18446744073709551616 + 11529215048752824320), (187647121205930 * 18446744073709551616 + 2459715994191571626), (47851476196393130 * 18446744073709551616 + 48038393173158570), (12249977906276641280 * 18446744073709551616 + 12249790989299875840), (150117696964744 * 18446744073709551616 + 9838263505978427528), (12297829382473034410 * 18446744073709551616 + 12249790989299875840), (11574251045037015040 * 18446744073709551616 + 0), (12153113714985830536 * 18446744073709551616 + 9838263505978427528), (48038393173158570 * 18446744073709551616 + 0), 9838263505978427528, (9838263505978427528 * 18446744073709551616 + 12297829382473034410), (768614333720210090 * 18446744073709551616 + 768614333720210090), (12153149036796881064 * 18446744073709551616 + 9838263505978427528), (2459565876494606882 * 18446744073709551616 + 2459565876494606882), (45036683478958240 * 18446744073709551616 + 11574427654092267680), (38430714538526856 * 18446744073709551616 + 38430714538526856), (48038393173158570 * 18446744073709551616 + 48038393173158570), (12288221703838402696 * 18446744073709551616 + 9838263505978427528), (12249977906276641280 * 18446744073709551616 + 186916976765440), (9838263505978427528 * 18446744073709551616 + 12288259087233755784), (9838113388281462784 * 18446744073709551616 + 12297829382473034410), (47850746051952640 * 18446744073709551616 + 12297641735351828480), (186916976765440 * 18446744073709551616 + 12249977906276641280), (578721382704613384 * 18446744073709551616 + 9838263505978427528), (723401728380766730 * 18446744073709551616 + 12297829382473034410), (11529215048752824320 * 18446744073709551616 + 0), (12295003594639319200 * 18446744073709551616 + 11574427654092267680), (187647121205930 * 18446744073709551616 + 187647121205930), (12144141700101089416 * 18446744073709551616 + 12144141700101089416), (723390690314813440 * 18446744073709551616 + 12297641735351828480), (723401728380766730 * 18446744073709551616 + 723401728380766730), (723578337436019370 * 18446744073709551616 + 12297829382473034410), (720586935663331840 * 18446744073709551616 + 12249977906276641280), (12297828652328593920 * 18446744073709551616 + 12297641735351828480), (12249790989299875840 * 18446744073709551616 + 12297829382473034410)]
  | 1 => [(12297791853048793224 * 18446744073709551616 + 12297791853048793224), (45212605339443360 * 18446744073709551616 + 45212605339443360), (48038393173158570 * 18446744073709551616 + 12297829382473034410), (9223372039002259456 * 18446744073709551616 + 9223372039002259456), (12249978636421081770 * 18446744073709551616 + 187647121205930), (11529215048752824320 * 18446744073709551616 + 11529215048752824320), (11529390970613309440 * 18446744073709551616 + 11529215048752824320), 12297641735351828480, (12297641735351828480 * 18446744073709551616 + 12297829382473034410), (768438411859724970 * 18446744073709551616 + 12297829382473034410), (176609055252640 * 18446744073709551616 + 11574427654092267680), (9838263505978427528 * 18446744073709551616 + 9838113388281462784), (9838263505978427528 * 18446744073709551616 + 0), (12297829382473034410 * 18446744073709551616 + 9838263505978427528), (11529390970613309440 * 18446744073709551616 + 11529390970613309440), (47851476196393130 * 18446744073709551616 + 12297829382473034410), (12297791853048793224 * 18446744073709551616 + 0), 11574427654092267680, 12249977906276641280, (12297829382473034410 * 18446744073709551616 + 187647121205930), (9259542123273814144 * 18446744073709551616 + 9259542123273814144), (11529390970613309440 * 18446744073709551616 + 0), (12297641735351828480 * 18446744073709551616 + 9838113388281462784), (12297829382473034410 * 18446744073709551616 + 9838113388281462784), (9799982325021313024 * 18446744073709551616 + 9799982325021313024)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [5, 6, 7, 8, 9]]
  | _ => []
def Sd1_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 10, 6, 7, 4, 11], [5, 12, 7, 13, 4, 11], [10, 14, 7, 15, 4, 11], [0, 1, 16, 14, 2, 4], [17, 0, 5, 18, 9], [0, 5, 2, 7, 18, 9], [19, 0, 5, 7, 13, 11], [0, 5, 6, 7, 9, 11], [20, 21, 5, 22, 4], [0, 5, 2, 13, 4, 23], [24, 0, 5, 7, 18, 9], [5, 14, 7, 15, 9, 11], [0, 10, 14, 2, 4, 11], [5, 7, 18, 8, 9], [25, 0, 5, 7, 4], [5, 6, 7, 8, 4, 26], [27, 5, 7, 13, 4, 11], [0, 5, 2, 3, 13, 4], [0, 5, 14, 2, 9, 11], [28, 0, 7, 13, 4, 11], [0, 1, 7, 3, 4, 11], [0, 5, 6, 7, 18, 9], [0, 29, 5, 2, 13, 4], [0, 10, 2, 7, 18, 4], [24, 0, 5, 7, 9], [25, 0, 5, 7, 18, 4]]
  | _ => []
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[30, 0, 5, 7, 13, 4, 11], [1, 5, 7, 18, 8, 4, 11], [31, 0, 5, 32, 13, 4, 11], [0, 1, 5, 6, 7, 4, 11], [33, 24, 5, 7, 13, 4, 11], [20, 5, 7, 15, 13, 4], [21, 5, 22, 4, 11], [17, 0, 5, 18, 4, 26], [0, 5, 6, 7, 13, 4, 34], [35, 5, 36, 7, 13, 4, 11], [37, 0, 5, 7, 13, 4, 11], [38, 39, 5, 7, 13, 4], [40, 0, 5, 7, 13, 4, 11], [24, 5, 7, 13, 8, 4, 11], [20, 5, 41, 7, 13, 4], [24, 0, 5, 7, 4, 26], [20, 17, 42, 5, 13, 4], [43, 0, 5, 7, 13, 4, 11], [0, 1, 16, 2, 7, 13, 4], [0, 1, 5, 14, 2, 4, 11], [44, 45, 5, 7, 13, 4, 11], [20, 0, 5, 7, 13, 9], [5, 7, 46, 18, 13, 4, 11], [0, 5, 47, 7, 13, 4, 11], [20, 48, 5, 7, 13, 4], [45, 5, 7, 15, 13, 4, 11], [0, 5, 14, 2, 13, 4, 34], [49, 0, 5, 7, 13, 4, 11], [0, 1, 16, 7, 18, 4, 11], [50, 0, 5, 7, 13, 4, 11], [0, 10, 14, 7, 4, 11], [20, 0, 5, 22, 13, 4], [0, 5, 2, 13, 4, 34], [51, 0, 5, 7, 13, 4, 11], [20, 5, 7, 13, 8, 4], [52, 53, 5, 7, 13, 4, 11], [0, 54, 5, 7, 13, 4, 11], [0, 6, 7, 55, 13, 4, 11], [20, 56, 17, 0, 5, 4], [56, 5, 7, 15, 4, 11], [5, 57, 7, 18, 13, 4, 11], [58, 0, 5, 7, 13, 4, 11], [20, 56, 59, 0, 7, 4], [56, 5, 41, 7, 4, 11], [0, 5, 7, 18, 9, 11], [0, 5, 2, 32, 13, 4, 11], [31, 0, 5, 7, 13, 4, 11], [1, 16, 41, 7, 13, 4, 11], [31, 0, 5, 13, 4, 11], [60, 0, 5, 7, 13, 4, 11], [5, 6, 7, 46, 13, 4, 11], [5, 7, 15, 18, 13, 4, 11], [61, 0, 5, 7, 13, 4, 11], [53, 5, 41, 7, 13, 4, 11], [35, 5, 7, 13, 8, 4, 11], [0, 1, 16, 14, 7, 4, 11], [56, 17, 59, 0, 4, 11], [0, 5, 6, 7, 62, 4, 11], [5, 41, 7, 18, 13, 4, 11], [0, 5, 63, 7, 13, 4, 11], [0, 10, 2, 7, 13, 4, 11], [56, 5, 7, 8, 4, 11], [20, 21, 5, 7, 64, 4], [20, 0, 5, 32, 13, 4]]
  | 1 => [[20, 59, 42, 7, 13, 4], [56, 5, 57, 7, 4, 11], [0, 5, 2, 7, 13, 9, 11], [0, 16, 5, 14, 2, 13, 4], [0, 5, 14, 2, 62, 4, 11], [0, 5, 6, 7, 4, 11, 26], [0, 5, 6, 7, 18, 4, 26], [65, 0, 5, 7, 13, 4, 11], [20, 56, 42, 5, 7, 4], [20, 0, 10, 7, 13, 4], [5, 14, 7, 15, 4, 11, 26], [66, 0, 5, 7, 13, 4, 11], [0, 5, 14, 7, 9, 11], [67, 0, 5, 7, 13, 4, 11], [35, 5, 41, 7, 13, 4, 11], [5, 6, 7, 15, 13, 4, 11], [0, 5, 7, 18, 9], [0, 5, 7, 68, 13, 4, 11], [0, 5, 14, 2, 4, 11, 26], [0, 5, 7, 18, 13, 4, 34], [56, 17, 42, 5, 4, 11], [17, 0, 10, 13, 4, 11], [0, 69, 5, 2, 13, 4, 11], [24, 0, 5, 7, 18, 4, 26], [0, 5, 2, 7, 18, 4, 26], [0, 70, 5, 7, 13, 4, 11], [71, 0, 5, 7, 72, 4], [5, 57, 2, 13, 4, 11], [0, 29, 5, 7, 13, 4, 11], [24, 0, 5, 7, 13, 4, 11], [20, 17, 59, 0, 13, 4], [5, 14, 2, 15, 13, 4, 11], [17, 0, 5, 13, 9, 11], [5, 36, 7, 18, 13, 4, 11], [73, 0, 5, 7, 13, 4, 11], [74, 0, 5, 7, 13, 4, 11], [5, 2, 15, 13, 4, 11], [0, 10, 7, 18, 4, 11], [20, 5, 57, 7, 13, 4], [20, 75, 5, 7, 13, 4], [71, 0, 5, 14, 7, 4, 11], [0, 5, 7, 3, 13, 4, 11], [5, 6, 7, 13, 8, 4, 11], [5, 7, 18, 8, 4, 26]]
  | _ => []
def Sd1_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[56, 0, 5, 7, 18, 4, 11], [76, 5, 7, 13, 4, 11, 77], [0, 5, 7, 18, 13, 8, 4, 11], [16, 5, 41, 7, 13, 4, 11], [20, 0, 1, 5, 7, 13, 4, 11], [5, 7, 13, 8, 4, 11], [20, 0, 5, 2, 7, 13, 4, 11], [71, 20, 0, 5, 7, 13, 4], [56, 0, 78, 5, 7, 4, 11], [24, 0, 5, 7, 18, 13, 4, 11], [0, 5, 14, 2, 13, 4, 11], [0, 16, 5, 2, 7, 13, 4], [79, 0, 5, 2, 7, 13, 4, 11], [56, 17, 0, 5, 13, 4, 11], [0, 78, 5, 7, 18, 13, 4, 11], [38, 20, 0, 5, 7, 13, 4], [20, 0, 16, 5, 7, 13, 4], [0, 5, 6, 14, 7, 13, 4, 11], [0, 5, 7, 13, 9, 11], [56, 0, 5, 2, 7, 13, 4, 11], [20, 17, 0, 5, 13, 4], [20, 59, 0, 7, 13, 4], [5, 7, 18, 13, 8, 4, 11], [45, 0, 5, 7, 13, 4, 11], [56, 0, 16, 5, 7, 4, 11], [20, 56, 0, 5, 7, 13, 4, 11], [76, 5, 7, 13, 4, 77], [5, 14, 7, 15, 13, 4, 11], [20, 0, 1, 5, 7, 13, 4], [20, 0, 5, 2, 7, 13, 4], [0, 16, 5, 7, 18, 13, 4, 11], [0, 69, 5, 7, 13, 4, 11], [56, 17, 0, 5, 4, 11], [56, 59, 0, 7, 4, 11], [20, 42, 0, 5, 7, 13, 4], [20, 76, 0, 5, 7, 13, 4], [5, 7, 15, 13, 4, 11], [79, 0, 5, 7, 13, 4, 11], [17, 0, 5, 18, 13, 4, 11], [20, 21, 0, 5, 7, 13, 4], [59, 0, 7, 18, 13, 4, 11], [20, 56, 0, 5, 7, 4, 11], [0, 5, 7, 13, 80, 4, 11], [0, 5, 2, 7, 18, 13, 4, 11], [20, 0, 5, 7, 13, 72, 4, 11], [0, 5, 32, 13, 4, 11], [20, 0, 5, 7, 18, 13, 4, 11], [0, 1, 5, 14, 7, 4, 11], [20, 56, 0, 5, 7, 13, 4], [0, 5, 14, 7, 13, 4, 11, 34], [20, 0, 78, 5, 7, 13, 4, 11], [0, 5, 7, 13, 4, 11, 34], [0, 35, 5, 7, 18, 13, 4, 11], [17, 0, 16, 5, 13, 4, 11], [81, 0, 5, 7, 13, 4, 11], [56, 42, 5, 7, 4, 11], [17, 59, 0, 13, 4, 11], [5, 57, 7, 13, 4, 11], [82, 0, 5, 7, 13, 4, 11], [0, 5, 32, 7, 13, 4, 11], [42, 5, 7, 18, 13, 4, 11], [20, 0, 16, 5, 7, 13, 4, 11], [56, 0, 5, 14, 7, 4, 11], [0, 5, 22, 13, 4, 11]]
  | 1 => [[20, 0, 5, 7, 18, 13, 4], [0, 5, 7, 13, 4, 11, 83], [59, 0, 2, 7, 13, 4, 11], [20, 17, 0, 5, 13, 4, 11], [0, 5, 14, 7, 18, 13, 4, 11], [20, 0, 5, 7, 13, 64, 4], [20, 59, 0, 7, 13, 4, 11], [20, 0, 78, 5, 7, 13, 4], [0, 35, 16, 5, 7, 13, 4, 11], [0, 5, 2, 7, 13, 62, 4, 11], [24, 0, 5, 7, 13, 4, 11], [20, 84, 0, 5, 7, 13, 4, 11], [0, 85, 5, 7, 13, 4, 11], [0, 5, 7, 86, 13, 4, 11], [42, 16, 5, 7, 13, 4, 11], [20, 0, 39, 5, 7, 13, 4], [20, 21, 0, 5, 7, 13, 4, 11], [0, 5, 7, 18, 4, 11, 26], [21, 5, 7, 64, 4, 11], [71, 0, 5, 7, 13, 4, 11], [17, 42, 5, 13, 4, 11], [0, 16, 5, 14, 7, 13, 4, 11], [59, 42, 7, 13, 4, 11], [20, 0, 5, 7, 13, 4, 77], [0, 5, 6, 7, 13, 4, 11], [17, 0, 5, 13, 4, 11, 26], [42, 5, 2, 7, 13, 4, 11], [59, 0, 14, 7, 13, 4, 11], [20, 42, 5, 7, 13, 4, 11], [56, 0, 5, 7, 4, 11, 77], [20, 84, 0, 5, 7, 13, 4], [0, 5, 2, 7, 13, 4, 11, 26], [0, 5, 7, 13, 4, 11, 87], [45, 0, 5, 14, 7, 13, 4, 11], [0, 5, 7, 18, 13, 4, 11, 77], [20, 0, 5, 14, 7, 13, 4, 11], [0, 5, 7, 18, 4, 26], [0, 69, 5, 14, 7, 13, 4, 11], [0, 5, 6, 7, 18, 13, 4, 11], [0, 78, 5, 2, 13, 4, 11], [53, 0, 5, 7, 13, 4, 11], [0, 85, 16, 5, 7, 13, 4, 11], [20, 42, 5, 7, 13, 4], [56, 0, 5, 2, 7, 4, 11], [0, 35, 5, 7, 13, 4, 11], [5, 41, 7, 13, 4, 11], [42, 5, 14, 7, 13, 4, 11], [20, 88, 0, 5, 7, 13, 4, 11], [20, 0, 5, 7, 13, 4, 26], [20, 0, 5, 14, 7, 13, 4], [0, 85, 5, 2, 7, 13, 4, 11], [81, 20, 0, 5, 7, 13, 4], [82, 20, 0, 5, 7, 13, 4], [0, 1, 5, 7, 18, 4, 11], [0, 10, 7, 13, 4, 11], [0, 5, 6, 2, 7, 13, 4, 11], [0, 5, 14, 7, 4, 11, 26], [0, 16, 5, 2, 7, 13, 4, 11], [20, 56, 0, 5, 7, 4], [75, 5, 7, 13, 4, 11], [20, 88, 0, 5, 7, 13, 4], [56, 0, 5, 7, 4, 11, 83], [20, 0, 5, 7, 13, 72, 4], [17, 0, 1, 5, 13, 4, 11]]
  | 2 => [[53, 0, 16, 5, 7, 13, 4, 11], [0, 1, 16, 7, 13, 4, 11], [0, 1, 5, 2, 7, 13, 4, 11]]
  | _ => []
def Sd1_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 5, 7, 18, 13, 4, 11], [0, 1, 5, 7, 13, 4, 11], [42, 5, 7, 13, 4, 11], [56, 0, 5, 7, 13, 4, 11], [0, 78, 5, 7, 13, 4, 11], [0, 16, 5, 7, 13, 4, 11], [17, 0, 5, 13, 4, 11], [59, 0, 7, 13, 4, 11], [56, 0, 5, 7, 4, 11], [0, 5, 2, 7, 13, 4, 11], [76, 0, 5, 7, 13, 4, 11], [0, 5, 7, 13, 4, 11, 26], [0, 5, 7, 13, 4, 11, 77], [20, 0, 5, 7, 13, 4], [84, 0, 5, 7, 13, 4, 11], [0, 5, 7, 13, 64, 4, 11], [88, 0, 5, 7, 13, 4, 11], [0, 5, 14, 7, 13, 4, 11], [20, 0, 5, 7, 13, 4, 11], [42, 0, 5, 7, 13, 4, 11], [21, 0, 5, 7, 13, 4, 11]]
  | _ => []
def Sd1_1_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 5, 7, 13, 4, 11]]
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
  | 4 => 4
  | 5 => 40
  | 6 => 163
  | 7 => 197
  | 8 => 32
  | 9 => 2
  | _ => 1
def Sd1_1_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 1]
  | _ => []
def Sd1_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 2, 4, 4, 5, 5, 5, 7, 7, 8, 8, 8, 9, 12, 13, 13, 13, 14, 14, 16, 16, 16, 16, 16, 17, 19, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23]
  | _ => []
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 3, 4, 4, 5, 5, 7, 7, 7, 7, 7, 8, 9, 9, 9, 10, 11, 12, 13, 15, 17, 17, 18, 20, 21, 22, 23, 23, 23, 25, 26, 26, 26, 27, 27, 28, 28, 32, 32, 32, 34, 34, 34, 34, 36, 37, 37, 38, 39, 39, 39, 40, 40, 40, 40, 40, 40, 40, 40, 41]
  | 1 => [41, 41, 42, 42, 44, 44, 44, 44, 44, 46, 47, 48, 49, 52, 52, 52, 52, 52, 53, 53, 53, 55, 55, 57, 58, 58, 59, 61, 61, 62, 63, 63, 64, 64, 64, 64, 64, 64, 64, 65, 66, 66, 67, 67, 68, 69, 71, 71, 72, 73, 74, 74, 74, 76, 76, 77, 77, 77, 78, 79, 80, 80, 82, 82]
  | 2 => [82, 82, 82, 83, 85, 86, 88, 88, 90, 90, 92, 92, 94, 94, 95, 95, 95, 96, 96, 96, 97, 98, 99, 100, 101, 101, 101, 101, 101, 101, 102, 103, 105, 106, 108]
  | _ => []
def Sd1_1_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 3, 6, 7, 8, 8, 8, 10, 10, 10, 11, 11, 12, 13, 15, 16, 17, 18, 18, 18, 18, 19, 20, 21, 21, 25, 26, 26, 26, 28, 29, 30, 33, 33, 34, 34, 35, 36, 38, 39, 39, 41, 41, 41, 42, 42, 43, 44, 44, 45, 46, 47, 47, 48, 50, 50, 50, 50, 51, 51, 51, 51, 51]
  | 1 => [52, 54, 54, 54, 55, 55, 56, 56, 56, 56, 57, 57, 59, 62, 63, 64, 65, 66, 67, 67, 68, 70, 71, 72, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 78, 78, 78, 81, 82, 82, 83, 83, 84, 84, 85, 86, 87, 87, 88, 88, 89, 89, 91, 91, 92, 92, 93, 94, 94, 95, 97, 98, 98]
  | 2 => [98, 100, 100, 101, 101, 102, 102, 102, 102, 102, 104, 104, 105, 105, 105, 105, 105, 105, 106, 106, 106, 107, 108, 109, 110, 110, 111, 111, 112, 114, 114, 114, 114, 115, 115, 116, 116, 116, 116, 116, 116, 116, 116, 117, 117, 117, 119, 119, 119, 119, 120, 120, 121, 121, 123, 123, 125, 126, 126, 127, 129, 129, 129, 129]
  | 3 => [129, 129, 129, 130, 131]
  | _ => []
def Sd1_1_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 3, 5, 7, 7, 9, 11, 11, 11, 11, 11, 11, 13, 14, 15, 16, 16, 17, 18, 18, 18, 18, 18]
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
  | 0 => [(7, 0), (1129366016, 0), (790795, 0), (1701919621889, 0), (3, 0), (1156723032832, 0), (1701919621890, 0), (6, 0), (1684437467904, 0), (1112572418, 0), (11, 0), (540932, 0), (1347453441, 0), (4, 0), (1085698, 0), (1654402351872, 0), (1360040450, 0), (1671900726016, 0), (1347191296, 0), (540929, 0), (1152411292416, 0), (1, 0), (1701919081217, 0), (860353516288, 0), (0, 0), (5, 0), (1107825154, 0), (1207725753088, 0), (1347437056, 0), (1156693672704, 0), (8, 0), (1346912769, 0), (9, 0), (1346912768, 0), (1108349441, 0), (1393594882, 0), (1666988901121, 0), (1343279616, 0), (1135218279168, 0), (107995013888, 0), (1376834048, 0), (2, 0), (1360056832, 0), (608764418, 0), (786696, 0), (1065219, 0), (1090785793, 0), (1376522752, 0), (810287616, 0), (1347469824, 0), (1360040449, 0), (1112572417, 0), (1654720856832, 0), (1102080, 0), (528642, 0), (41218, 0), (73986, 0), (1081602, 0), (58794496, 0), (1393562112, 0), (1078985216, 0), (1081601, 0), (8413696, 0), (541590018, 0)]
  | 1 => [(1052929, 0), (1081600, 0), (1359483393, 0), (1078985217, 0), (1065216, 0), (1347437058, 0), (1108115968, 0), (266497, 0), (24833, 0), (1107837440, 0), (83960320, 0), (73984, 0), (8448, 0), (541590017, 0), (1161880064, 0), (590082, 0), (1162347009, 0), (786688, 0), (8450, 0), (266498, 0), (8449, 0), (1162609152, 0), (1078985218, 0), (41216, 0), (1343263234, 0), (1129087488, 0), (1343263233, 0), (73985, 0), (1065217, 0), (327937, 0), (42017280, 0), (24834, 0), (1347453442, 0), (620831232, 0), (1393594881, 0), (57600, 0), (25223680, 0), (1158431232, 0), (803072, 0), (1162641920, 0), (352395776, 0), (10, 0), (540930, 0), (1108361728, 0), (839664128, 0), (41217, 0), (1124876800, 0), (889733632, 0), (1158447616, 0), (93094400, 0), (1065218, 0), (93372928, 0), (790784, 0), (8446464, 0), (1112031745, 0), (25207296, 0), (262400, 0), (1091322368, 0), (819456, 0), (1097984, 0), (889266688, 0), (590081, 0), (1376784897, 0), (1158156802, 0)]
  | 2 => [(93340160, 0), (1158418944, 0), (594178, 0), (8430080, 0), (93356544, 0), (88154624, 0), (1048834, 0), (524544, 0), (25240064, 0), (1158169088, 0), (42000896, 0), (8462848, 0), (540928, 0), (24832, 0), (1048832, 0), (262402, 0), (1052928, 0), (528641, 0), (524546, 0), (1048833, 0), (262401, 0), (1085697, 0), (524545, 0), (1052930, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 4 => 6
  | 5 => 92
  | 6 => 537
  | 7 => 475
  | 8 => 13
  | _ => 1
def Sd1_1_cpT_L4 : Nat → List Nat
  | 0 => [24390143508483, 41188494671874, 46729812377608, 36125517676550, 10855606648832, 17317013618689, 30155434557444, 31014852034565, 39615184175111, 46152387002375, 23388640051202]
  | _ => []
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [571864711171, 1334816014343, 2450602328074, 171475140622, 327910817810, 2827336417287, 17651466247, 848399237152, 2166508879904, 2421004304430, 62964498442, 1593228328998, 1790570201101, 43128651784, 88178556940, 1519117271046, 2889875390471, 86472720392, 278753968136, 389729288214, 1128070643748, 1150438277157, 131410034696, 1167766585380, 2097142497293, 2729190359061, 366247346186, 2053447155719, 2317478789127, 2800310353929, 1087083708451, 1437512302599, 2525608673291, 308663484432, 432163717123, 2464637059082, 673109835805, 1552398221353, 316889300993, 859266875425, 2962872795185, 3057606393863, 90778107917, 2359913218055, 2915982573568, 805520408583, 1660988751879, 2647471947808, 1184413253633, 68605116427, 908077236234, 2903910121479, 546981412890, 712823144455, 789201879071, 1058412560397, 1094223069185, 2309051187203, 2374746898445, 1696645513252, 2787581689867, 364653248524, 869355683847, 1896277737497]
  | 1 => [2821470617627, 530646433799, 1383835828235, 1492598849543, 262203768848, 1851874279465, 2056598257711, 1464211079168, 2252282134535, 2673866375193, 1550305722408, 1763944169479, 2040604393495, 2449556963351, 1516562481159, 2574020640821, 2972258140168, 1311313428487, 2511646097415, 359533314068, 1235302547463, 1750554247211, 2489644351540, 18840879112, 1900410634247, 52738129929, 3037562339335, 1372598370315, 361891037205, 1951648514093, 2743203397686, 1533516185600, 2199948886066, 1057476116490, 2054639124500, 2984194605057, 1506391031847, 2009728024597, 2487551066127, 1015948967947, 1742184972294, 2504736374809, 731399389203, 1749140701226, 2137677824008, 586510368775, 2791541571605, 1099910545418, 2388845461511, 519495614487, 1750517743623, 2020258545710, 2141463773191, 45208502280, 597346615302, 759055187975, 2606482653184, 101021319175, 1212267298854, 1885607165953, 2488208326656, 85006090247, 688256647168, 280325062663]
  | 2 => [1786390511623, 2638081294344, 825584517127, 347233517587, 533011234840, 541340663833, 1118716755979, 3005884203015, 997687820289, 1570603991047, 3018907123750, 919086628871, 2673931452419, 2402880192519, 533530345492, 375776935944, 657717395484, 1297914003463, 1995148165127, 2155498504199, 1256811855876, 1955648831492, 2596037263378, 628590510107, 808171929604, 2117443059760, 1063241121821, 2171488632881, 1691468496903, 2933619556377, 312820891665, 1663328387072, 2688966918152, 2906124255238, 1889648181292, 2101960048647, 2120945369133, 2167493361667, 1061872205839, 2449117020196, 184946065423, 2346898227251, 3005825286150, 530891014147, 641460076557, 682808901662, 736540229661, 2882744614939, 152769855500, 2980859543577, 642913927192, 883447234594, 1900329697284, 2335651987463]
  | _ => []
def Sd1_1_cpT_L6_g0 : Nat → List Nat
  | 0 => [77052444705, 466357780571, 23097835544, 238225391658, 238313209863, 291632906300, 137236185116, 433800937577, 478812307477, 31683379200, 356036444220, 60017541127, 185802817543, 221983539207, 286726684764, 104091615257, 269359317017, 114962595904, 124668608519, 314593574916, 424208302084, 434159878213, 208519102480, 503567482922, 505970032718, 172597772295, 238303117347, 361901588487, 54662725669, 289883947040, 398517862510, 509886791687, 77987643396, 125948723204, 168055013481, 192975273998, 154267484270, 199234158667, 444645507079, 493891223589, 69763661912, 278624075783, 522600710245, 435511361577, 293537316871, 366086651946, 407555211277, 217566674957, 386359296004, 517836046465, 125799890951, 158528438276, 163235037275, 181329526797, 240005152810, 477807575071, 248792612913, 273585668225, 476061368327, 83119112199, 262370885651, 295229849618, 69831884825, 105734602752]
  | 1 => [288580370439, 291730751552, 382984912986, 412562817072, 41469476942, 96319111257, 320964657287, 73369255949, 178259755009, 216019697787, 254136221800, 310359359518, 451491070002, 122490781700, 376092884999, 86151987293, 127414697991, 407792386048, 166381748313, 291295854724, 345943179299, 58100154429, 361770909743, 92089024609, 276768292864, 15991439427, 489931538445, 460974784633, 16235298820, 28026011655, 163445276679, 248617959551, 161826340868, 43713298505, 47875686441, 503267721220, 133313855591, 228302782471, 10670833729, 120372723719, 129725693959, 505689604143, 146299355218, 158139088903, 415402033159, 170760601642, 384810024973, 192984973428, 64404717593, 188701147161, 233688531029, 245013479431, 115221069865, 318218633229, 88432509024, 202613784632, 16960520199, 47733473287, 503666114567, 127315607656, 225633304700, 304932192286, 314347225130, 460893388831]
  | 2 => [2433613831, 120362631177, 154207715353, 275989069848, 335045984260, 7998406705, 447698108420, 134773932036, 210711806001, 349316907079, 64394625110, 20451885074, 40708407373, 157009313863, 242930679815, 259336896519, 448640712708, 305631068178, 46435467344, 304922099808, 468663336973, 311436836871, 401044602956, 37950914564, 331582406660, 79731621888, 282028015623, 506452639751, 38235406376, 518899171346, 61447405586, 215051862023, 278649372802, 172101664819, 312250859541, 523891703914, 61510451207, 430705606704, 196451631151, 108354273381, 130016608263, 443606302779, 489192882230, 295576862825, 445164552196, 122950647862, 126936547365, 160910344217, 348431581184, 238720843832, 322415362055, 444955164685, 7078477855, 195442704424, 172034687062, 381843144810, 387319529520, 17637965893, 105854140423, 64586842154, 302908964955, 371153043488, 383236440105, 412562161760]
  | 3 => [70730383414, 196932206711, 259565617159, 235906072618, 105805905934, 389892734995, 352616710169, 74057973792, 354246197289, 428226248723, 160319406093, 309096611882, 476420964359, 481636843575, 68213080071, 224093995008, 158248403051, 485438324806, 182315712607, 329710764053, 186843191, 43271258130, 210750406689, 228311040107, 474127007815, 104234942564, 435939639306, 438868836442, 165518508057, 338453987426, 453015306282, 506129743897, 258287796234, 345473679458, 351733022752, 328908800136, 155876261895, 157615652885, 436438630441, 512195231748, 191607537696, 507759034403, 318400430214, 348441280519, 353634680836, 499731595296, 437060960397, 124974530607, 331168153641, 46144487464, 288235192444, 86835855367, 206662598663, 47700967461, 98723561473, 116207124520, 216755732487, 251659616265, 338061426716, 176519512178, 468699840545, 433804673156, 147383255061, 160091340825]
  | 4 => [171766054945, 268513312779, 270862123136, 5187239977, 14068219970, 282181828655, 498121441340, 389209391225, 285297344567, 50049122311, 264807776263, 340662288425, 75574214660, 92285435958, 122598457362, 393743630350, 399201009754, 149492465735, 468689748051, 4084072467, 106371416105, 517396561984, 9232646158, 461641613345, 467707166770, 21241004057, 160081248319, 279774429225, 321539801186, 42176610304, 340980006919, 475120009276, 143315632169, 431633793164, 23241097223, 310061170744, 431264759900, 338495209569, 328315305985, 358994542605, 394393223306, 367599747093, 112426418278, 345260621842, 62910038020, 243071909957, 220513501235, 272347299900, 117950578716, 227533193267, 88325554201, 516579852295, 37935775751, 201391013920, 245335130119, 164545495107, 512874774577, 10148773952, 77197869063, 341098954793, 386444361792, 389818548233, 17168465984, 47017754628]
  | 5 => [313841287175, 405072969740, 128912195588, 349839294499, 359286964237, 104570617916, 222495244320, 504767774720, 497164681328, 1787166777, 390747258893, 315047215235, 435180404783, 13789102121, 167360069645, 178137137165, 396172984458, 434857508871, 14698676237, 480212615192, 358150897664, 92623273991, 189174775829, 234125983852, 345501663239, 265989390357, 371603341449, 294752419844, 72300232746, 146867290119, 197759598707, 467570262107, 109115473961, 346011205663, 349248159859, 417141227539, 495472410702, 310139158529, 524011110425, 32338935815, 88701337632, 243399196693, 367839281192, 130430861325, 203599314995, 222349951093, 254171152444, 99774431260, 469646049280, 512103088229, 47118221393, 164081434631, 430630699069, 60378906649, 147631308867, 242042011678, 487336378398, 19222757380, 447023808651, 494698627121, 145038377033, 388158783500, 38116589581, 13263306784]
  | 6 => [27571847193, 507605745668, 325301633116, 369622974471, 38998114308, 189024043015, 261605097473, 302839562290, 361732702229, 413980229677, 484106633229, 515666870296, 85821489241, 377923567629, 241562222596, 278145531911, 48888545321, 122069844009, 205637091388, 258078146564, 393899999256, 508534194183, 51240370204, 519009599579, 225281835100, 94905106526, 158280712199, 40094334983, 164688953351, 231898808329, 446164566065, 518583943193, 502356639851, 451390799893, 503975772167, 510485790727, 20142161941, 208920641592, 221650157605, 274158911574, 42222420047, 175930802262, 21534081093, 417201127428, 6557270078, 52167835731, 277466054729, 290156314664, 484940644359, 33215676489, 65608417298, 416458276960, 156366340207, 199376568345, 389466357761, 518573850712, 122816233575, 273336827917, 2150957063, 260949016583, 267882725383, 106552295431, 263384858625, 303185330201]
  | 7 => [333498351676, 148788609056, 179101630492, 520791392260, 447125651463, 253229793281, 501476491271, 2207842362, 142370275335, 310180773888, 76580913159, 300356730884, 96684867678, 209527111698, 298373808132, 296967667769, 225070809106, 359982039094, 382506106887, 215560814670, 4453236785, 6488522813, 7395541055, 119078060036, 368033923120, 443031093312, 191489245298, 401763794972, 454578405423, 247174332423, 68355293191, 468590133259, 260232118349, 386262892627, 150271950890, 175032041564, 144089546773, 377226264629, 474722467896, 30284316738, 251682488327, 3987603514, 209664147463, 194140307457, 352974012434, 23934468137, 433108680763, 70268354581, 450416803893, 365414187008, 234094657561, 349196845178, 409996427271, 134068371469, 506447527940, 478502584327, 202574528519, 217043042308, 296715550851, 76937953321, 152694554628, 224899694641, 364000641049, 520868921351]
  | _ => []
def Sd1_1_cpT_L6_g1 : Nat → List Nat
  | 0 => [237306249328, 364971753550, 502496559132, 242067701791, 245057454108, 245855617150, 510181310482, 62928125959, 95891947541, 389936447495, 76969869325, 263857504256, 301790724149, 376895438895, 62559092743, 178089754645, 307368886384, 480542785577, 74954440793, 403074318346, 152874450965, 289484177472, 349857775664, 38559219716, 354621849607, 62918033422, 243317932109, 147750781035, 162360590444, 236530434158, 257284571143, 269333954567, 347906113543, 453129142276, 474940702790, 479059968128, 204018286709, 19550830624, 49863852081, 133255856141, 347982790663, 446530650119, 232423227500, 376559632397, 458128359428, 106375413852, 213621997659, 394330374205, 428692144267, 478640013325, 129233846279, 21653815321, 87966547969, 26598899725, 152480448545, 301323714608, 31998541884, 320080576589, 44678643783, 165189713927, 51698335815, 155094417415, 13290504246, 121929793540]
  | 1 => [313793314820, 203317772295, 272526016561, 48921051143, 102051938392, 213983690823, 271617425471, 35646865448, 170558095374, 209155653753, 332476317697, 373432844343, 443845246983, 35908223006, 247473700864, 398447411221, 66403762183, 88225939457, 343228481549, 401904107562, 68475093017, 74833920018, 105098248232, 276508311612, 20501102611, 23483514946, 122111590428, 191505694720, 416524075029, 32257933372, 37108973568, 42037411861, 398871953433, 429184974896, 322942009351, 423307051140, 517035786289, 432033169408, 507681767465, 260364501120, 289249296470, 402012897305, 506380222471, 367323054094, 509632512024, 184803459093, 373581938744, 430945730578, 289313652740, 403524485174, 196329341046, 283888386069, 420106272772, 420427006012, 139008212992, 173073498171, 266030284828, 307651411984, 332731908215, 343641358465, 236242796556, 286741692423, 70173524021, 306764316685]
  | 2 => [310051340295, 319122702354, 63501828147, 158380785671, 352767770637, 134304301089, 290339553393, 436146995225, 77725827085, 128462880793, 27764457543, 504653152263, 35121266695, 230042304519, 419346120711, 25194332200, 121232687111, 195029106758, 241819779079, 248061296652, 174074298393, 19677577244, 13124632583, 240034644068, 414601773086, 13381074965, 313956958232, 359944421394, 486821855239, 96856047673, 301947551751, 334511669367, 409477185564, 496944939012, 72202190852, 77330055192, 85770240033, 464708501640, 220910518364, 110145372184, 224788086791, 335578660895, 85900263448, 289882439791, 49543512071, 105182593045, 199849869316, 508095955058, 56063950931, 305401626631, 385675362442, 46111326229, 53782315012, 307161333893, 385504051207, 452967596099, 298570874944, 511746310200, 102714114146, 160688635966, 351601295483, 139017912374, 141082165255, 241814405220]
  | 3 => [89350078471, 183318478931, 213631500321, 361105719433, 62714544213, 246306701384, 248742805508, 303511830565, 377730629653, 444477866098, 187261976691, 267902713860, 388878106624, 466488262792, 469861990407, 18997903401, 475793784856, 162247999544, 392340897799, 32305053709, 77358891009, 92945317888, 152643239949, 278466396201, 202364551205, 104016117859, 148354301993, 146252431425, 362324951065, 481608466445, 270870708264, 436293664801, 493260701737, 517651955770, 94562746458, 136792506417, 260554555432, 315801600014, 164765040750, 221222076451, 364331335708, 11785338913, 127685165104, 130312896523, 512567410695, 153609437293, 163068903474, 236639354887, 170088595506, 408079892487, 258283798559, 82218385500, 303847505933, 110253310044, 224190398489, 263640252458, 24271847437, 69793677344, 168916353028, 332373950478, 426537582605, 303989522488, 358243631111, 197474582619]
  | 4 => [295792279552, 284083224705, 464717873184, 9756999680, 96623919111, 440494915588, 467876380690, 78414676059, 150008889407, 175502000158, 356322115591, 372194934832, 164981964821, 287192317952, 39711932476, 523826298887, 96982859792, 2998599739, 94562943037, 280239407153, 102586581089, 131493134343, 487448903708, 38781583436, 336990044173, 154002653205, 252887236609, 20916535309, 377509183520, 310246834186, 184188403749, 237149290621, 513120075830, 89422692359, 196919230524, 272803364885, 42522509340, 352282673165, 37590204473, 77648560218, 252694560808, 295571619858, 86187245662, 187297497092, 247588061205, 345098551320, 452398481412, 169333096460, 197095522317, 286558126194, 437446705201, 522735648859, 11298275376, 146154717234, 202994352132, 230526156854, 265601679367, 373550678065, 244186087509, 269760921625, 204622921744, 337646714901, 85958262805, 137813164136]
  | 5 => [236130861180, 51230408786, 369196662831, 44830621766, 269300072469, 135654342693, 230302089229, 438551445511, 271000993799, 434265456732, 505013272621, 127644008455, 187045314581, 204160499752, 507057602567, 83268141069, 116656766977, 229507989504, 357609832495, 383093899294, 105948053592, 249808027714, 377543524359, 441304088617, 83450920967, 245982756868, 256827719746, 411483832327, 276848312324, 67230302215, 89819381801, 174454210574, 301216235569, 431723446339, 419961110665, 489226305543, 141808500757, 485270290502, 190966267911, 156641460257, 233202581529, 263515602981, 71638843392, 172993609841, 259472424967, 301696417883, 471059005552, 332021760040, 78554595341, 226808627312, 305777606656, 46384873479, 205940260904, 142356971582, 161386004592, 181171257348, 390797656077, 156765978628, 173651656705, 279517069333, 290811150340, 383264423997, 521185918989, 269328121863]
  | 6 => [138577969206, 44901072900, 300560154657, 117683650620, 341953019923, 367554068540, 377666732086, 169275621383, 204943523844, 504453005336, 34572795979, 50546802752, 80798351364, 486177767461, 80732946450, 132003332201, 151862968428, 91754528775, 358211125297, 271289221223, 377856196713, 520813805592, 176161816580, 82235162628, 118818471943, 1646919736, 207723954183, 339433685039, 58459357191, 184526700565, 220445933673, 287997689987, 377656639542, 8942977028, 42512220185, 168448557080, 319877021721, 325800493063, 469183692867, 511217172517, 54207447111, 141707968513, 314786971712, 456651374596, 118930210914, 127069388864, 242020188161, 9703522311, 194237890567, 413443096601, 509572677723, 213615181946, 292329816077, 444007055393, 136695709736, 398991032369, 87246766175, 326267437105, 154740654129, 242999754752, 243976962103, 290899623983, 131317039181, 304124395548]
  | 7 => [195300425845, 318706745351, 17141399620, 44102057988, 206445215864, 197288919154, 372551254064, 34347876426, 293335400472, 419974283403, 202299015192, 485296701494, 27509063744, 333100744775, 115936002119, 55931764820, 138457710596, 136038580228, 292605853744, 159857770500, 274068602934, 419977101316, 473680511004, 228141760581, 320604995597, 346211549191, 376566054916, 411036942377, 418760884271, 498722209891, 14556004359, 145596612714, 443267743751, 292679385135, 366438776848, 66283307012, 283790606368, 306691112985, 279841931377, 82545016851, 328586297348, 94678220898, 149249130537, 278499950599, 498725683224, 21279539270, 89783468039, 425283813377, 479686885404, 222531944461, 408689901568, 504615862297, 71789248519, 308287700996, 30521950248, 278812295175, 133335023653, 406635282473, 463059419143, 439597072448, 483951116341, 989724723, 201841180712, 458347446368]
  | _ => []
def Sd1_1_cpT_L6_g2 : Nat → List Nat
  | 0 => [460272762884, 104323547219, 243740311559, 250619559957, 475117780996, 32840220679, 228004003901, 206525562917, 121522946048, 200357380103, 277002321952, 123487518727, 185549193228, 275031719976, 279384817775, 280977014788, 472963153927, 190029103104, 286759387178, 223434833967, 299666505735, 18720227346, 67257499735, 69634752519, 320860520560, 350444257317, 419753558057, 428034949129, 521978773537, 3110535228, 406564044824, 471315447865, 493417791537, 237286719495, 241683857517, 377959546887, 418950414376, 140440698905, 145342726148, 155980464142, 213370273840, 347600846849, 102901547029, 257536098336, 496882024455, 31258378312, 404960444423, 434169905216]
  | _ => []
def Sd1_1_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L6_g0 (c % 8)
  | 1 => Sd1_1_cpT_L6_g1 (c % 8)
  | 2 => Sd1_1_cpT_L6_g2 (c % 8)
  | _ => []
def Sd1_1_cpT_L7_g0 : Nat → List Nat
  | 0 => [135586054168, 97095188615, 232227340432, 379254472757, 522927734791, 471728521229, 493930152076, 272253779981, 453724995675, 497181589508, 123884011533, 274211799065, 377915768839, 466226184260, 507007467596, 154075201656, 372057374741, 416509984781, 151402315789, 254216503309, 133731188777, 268863340569, 415890472967, 128756220050, 166788595826, 180820115537, 19651756138, 121101942791, 560206905464, 3885039641, 199725285485, 354365014040, 522883760215, 490690969676, 149587230761, 532641153092, 123549778019, 345942196306, 492564774919, 222209573004, 17112301709, 137813491712, 391064322143, 391539392628, 421787795578, 1677000813, 133897781312, 263657160745, 280924913813, 589298729047, 45510098951, 476349792269, 529931305110, 557105938508, 72837759098, 573011787924, 59652243558, 291605118989, 426737270788, 437948645511, 573080797328, 573764403207, 166040764441, 432489431040]
  | 1 => [481333280821, 375495065692, 23394648204, 94088396825, 240431923265, 60997107733, 461877346325, 150228500484, 264969715807, 422535889018, 226462531591, 258428370969, 421483446313, 380083503185, 524215124024, 266698031111, 90201522267, 123880013845, 263922516044, 140784894054, 416719503385, 549226807395, 563063029900, 426464247815, 525931053190, 66845147211, 394924130403, 494749810712, 24056430698, 564215611467, 486052921369, 8587640919, 19120979989, 43843649612, 348267151495, 483399303312, 350346870866, 193964474503, 329096626320, 413411246196, 476123758645, 150750429249, 262241779744, 271122890893, 281753944214, 327745798253, 345411420244, 584642002965, 46339129351, 192682655843, 510358519930, 139866734617, 274998886430, 422026018823, 484223352845, 494357774435, 244092895378, 378394378322, 224252264530, 546454306837, 98353872917, 424506097787, 171851120647, 433516576800]
  | 2 => [293398118535, 352428884090, 428530270352, 473381535884, 545685831822, 575557402677, 228345118861, 18999607300, 47533457415, 154667778123, 319078858892, 528619798584, 95881396289, 233353314334, 476919824405, 523684347995, 217677234208, 537573851143, 68863721485, 154689470488, 264981118997, 97988902912, 110725300278, 140973703209, 425254191227, 76266536981, 133057806438, 395162681466, 103001161827, 501384609876, 402525192248, 470264053801, 11185029141, 418512502924, 459348246604, 450046918697, 476952789073, 4384423949, 55018127367, 337475469396, 546721497101, 261817237504, 99149283341, 150725787764, 234281435140, 381308567559, 249044664442, 422855049241, 569198575757, 98712092814, 114573312056, 64332169297, 235970560021, 25335627844, 48132128867, 500877557825, 187627667532, 435596230697, 576386433105, 315459633274, 562261000205, 513076822139, 81993203799, 49800413260]
  | 3 => [109566230609, 234990927893, 203559403533, 515748397147, 224263667737, 349847355396, 412554362880, 559581495296, 104072740925, 137173663748, 323511582811, 115129974838, 155206877325, 243214778409, 128248381461, 110194524305, 110631321654, 235900371019, 479517081741, 337253826581, 365900595275, 55847157785, 89298108500, 202190684262, 325214404749, 572897362004, 423679361045, 184905957401, 152713166852, 349457481732, 382137597965, 528481124428, 533588803605, 56010276871, 453128290403, 474371391637, 372194607246, 387846963207, 419446063159, 472982356025, 214406529028, 1406926947, 408612372484, 531279118361, 405852782605, 63100289077, 424648048781, 558746173465, 229531648021, 438609576078, 94468505668, 251762966651, 267571036251, 577860206596, 587936694297, 74161520653, 518730678279, 587686084684, 464547414023, 591578267747, 286189224008, 323603136525, 4782555161, 64892043271]
  | 4 => [112509190246, 151126081623, 244052721784, 248817844265, 253996433492, 342222831629, 469771026445, 118933291084, 224131350644, 318177935483, 319758925848, 410371555353, 310658007061, 438799630412, 102258573457, 390618611847, 427746197508, 525750763664, 284496953420, 146091671559, 271931998249, 193101889601, 43817762857, 259738304531, 398604238923, 57640157286, 544746504205, 4787011652, 327044104196, 510996905991, 556468535303, 566088892469, 39953039367, 316060663812, 570227228726, 383930597452, 63929319505, 515732996236, 144604528739, 152800264205, 467980320809, 61444587607, 235810062404, 462769881163, 29251797068, 68262494215, 520355774485, 344601133080, 390565265415, 478441242759, 78777024656, 225804156981, 280924520513, 312428920845, 145352622179, 299079499789, 529877499929, 188148285539, 124522266648, 428327370897, 562203525195, 146920701956, 177169104921, 293264228468]
  | 5 => [523762466837, 6575554647, 406756589688, 230177570837, 462636318822, 397354991623, 429104955433, 528781934633, 68759257228, 426512547861, 333769867271, 382888247443, 459072995369, 568304205899, 438346776617, 573478928535, 267806507049, 418087043171, 120329666585, 240830054441, 262456606781, 164313825284, 233175253091, 115528826893, 182921920516, 354914140228, 226633187409, 203582734452, 217127387271, 352259539088, 473005948935, 499286671413, 91547959360, 234065887379, 484502012003, 49280057460, 19610665025, 411571716183, 443764637709, 346290389033, 379378925644, 117790146616, 275518652481, 314097598489, 563461161001, 403678953513, 481032667191, 485182603268, 538811105312, 283542356103, 418674507920, 565701640245, 397935444103, 434018320405, 12350128147, 26000228377, 86025633857, 160543932558, 362157113409, 520504934425, 567527604228, 148713701492, 342241771660, 492157337665]
  | 6 => [440821284936, 497824235527, 157790634059, 193080786999, 433240866837, 2907635725, 528793337897, 34216804365, 400073293831, 408656740492, 34865741923, 263641235469, 138523508801, 252349251597, 405437153402, 75634769924, 370479923309, 43073404949, 74894803085, 221187407879, 500115701841, 591344500884, 8606253197, 125942497423, 154860650598, 217852280845, 412782755865, 294983303284, 355929686023, 359718912024, 491061837831, 393827778652, 379609808983, 205277102110, 481151090764, 38276366435, 49746411595, 206979989568, 469440331801, 122194821176, 437247541252, 459110416405, 504508448882, 566530670673, 333906509828, 407949017101, 444408070243, 2431713287, 117259370587, 553709863028, 488428535815, 135500071059, 165942984824, 436928654, 476574908457, 528973234258, 534959554581, 564867760203, 47138472004, 316815900679, 481044070407, 378454278157, 544508936260, 524268994567]
  | 7 => [569596706911, 15068430397, 103796047959, 132737794048, 242683281510, 428780683373, 564671283335, 71603257420, 533381971992, 267455168519, 346078511213, 420416847913, 528587096206, 568973721676, 34177351756, 227821027476, 348377317517, 362953179200, 509980311701, 545973338112, 360893513749, 589026623553, 130347171983, 246057926669, 30304305244, 568141021306, 490540695658, 125411721237, 569690816519, 354836152470, 408155455611, 231196196939, 590698643463, 134961102916, 508913123442, 348417556484, 109323419739, 178780372999, 319511461895, 434288066628, 25916801166, 326942064661, 503977672725, 4252565647, 143582035981, 212450279499, 379815460889, 137732620410, 191618678871, 202588815466, 352935411733, 159425888332, 533377908818, 288697417741, 560635248712, 314150486020, 396739280900, 528442458196, 528879255634, 544503103495, 382818517106, 445232906253, 523056054423, 323976364108]
  | _ => []
def Sd1_1_cpT_L7_g1 : Nat → List Nat
  | 0 => [566397370375, 58396114997, 89269600260, 491146838023, 320051609625, 406535078010, 541277356131, 407283302482, 307659866188, 365437714457, 500569866247, 245934194804, 510809342102, 80109240327, 225091780750, 340953464900, 94866636914, 239348547704, 487179616263, 47784394854, 245886615565, 105620242445, 484970070020, 117475770389, 374074835020, 453916098662, 14281736196, 161308868615, 108574015501, 119331422290, 191048450080, 168730099753, 144472997895, 435392217179, 192486834299, 242950996009, 300329074763, 435969065001, 496041721877, 511565561863, 397747290119, 490552098837, 516187029561, 570859323515, 257715535897, 392847687710, 455443283989, 483139977223, 485932793931, 539874820103, 260882563214, 195601235993, 427883298837, 552699297864, 181392506989, 520506507348, 46329364579, 80891412556, 314271924368, 314373111849, 449505263648, 59225145425, 61162061899, 282180321284]
  | 1 => [304795222029, 333756825716, 417312473092, 512093454360, 564339605511, 4263968789, 346193920068, 552347762763, 116856389673, 355586539541, 422370017284, 84663599129, 287326928937, 500578451469, 120171724807, 140450922619, 201330983028, 115565002816, 262592135317, 467565412365, 127528992821, 25497829383, 370658705484, 382829920277, 446462164999, 26421231657, 581614239798, 77715734549, 574479532131, 210647580747, 491982880772, 347133771783, 426375315497, 439487496233, 443544567829, 18335465493, 56344903755, 162137899021, 308481425528, 327327416442, 407294705689, 391220559879, 247864360981, 373519876231, 508652028048, 12449546247, 105547235349, 195363274834, 82945835015, 176003153985, 293662359606, 482264678404, 540703850521, 19804061700, 246542172164, 248451563561, 90990706701, 304521936968, 39085473867, 245859155989, 272329146452, 36914331655, 84014792711, 37847498805]
  | 2 => [155778547787, 269447266360, 565168635908, 550785384550, 72442970228, 470427172871, 156313387012, 263421165718, 291731603497, 410476871814, 498634260620, 128358023249, 456511258628, 591643410436, 5972426895, 198319538183, 318353506388, 496687644693, 218799931512, 286796152851, 258994536480, 64497254520, 138857939060, 164165779579, 535075225740, 132527095849, 161879228491, 23421452301, 90923794457, 290045231161, 544989642868, 10399514645, 10437722119, 165636997161, 354756132877, 128253886563, 443063205956, 450477359246, 483772399739, 310420504580, 147760152675, 356943724646, 581625643033, 16758800409, 163930898552, 275810877532, 388965466133, 496626434139, 467527991372, 560774709323, 190900535317, 330045718651, 57725616152, 536223744135, 38676529233, 338707021889, 413430251545, 542496849988, 446660083857, 54277308446, 306774999139, 211245268999, 273092771895, 400732979322]
  | 3 => [455970193415, 5037293572, 40929525902, 414881546374, 566961635404, 278860202003, 381045571605, 105815343239, 240947495056, 335831302148, 387974627381, 409946095763, 410382893190, 40534016041, 129860960275, 175666167840, 322693300231, 38831194125, 389866258516, 5624102933, 45592870936, 45042237515, 294449905721, 143363604582, 385722613904, 21957574677, 288786940038, 129012400250, 289514455101, 384189399190, 568927060088, 503645732889, 504769806477, 140788105237, 177101078593, 248964186112, 46422360089, 230929727628, 290957754467, 165648400425, 168355299385, 328717697028, 539431469080, 835059846, 11040391288, 404654981196, 83136610449, 228186783751, 70965330004, 82174869528, 364643614727, 564313718798, 30682841107, 487961919575, 523882922126, 587761188871, 158442782795, 445857136647, 388803657809, 321627029545, 323522330649, 402010144915, 469865857146, 163683958797]
  | 4 => [298816110596, 445843243015, 456369307703, 252999041099, 316932685831, 347253964804, 137761914982, 403451281531, 550985728000, 132290969613, 464052355148, 566912483349, 255409651753, 281578504253, 332147589261, 390541803671, 537568935950, 144013000711, 249238257755, 252162343054, 43252318215, 114175115339, 305947410572, 325411602439, 325908430889, 57892929577, 133029560324, 247899160597, 496369795171, 567410692, 564440268899, 135554990200, 452625629290, 83824279573, 288798343193, 1730478203, 80198959157, 131730702459, 234698637336, 30039736388, 220753297415, 452185882645, 506364035079, 295410139271, 408948310037, 430542291088, 577569423413, 380184363130, 15014428679, 233012789273, 97893417025, 225881686138, 380524036137, 547043737604, 159598706712, 340821672011, 86697312343, 54504521804, 153832784019, 261151391864, 237065273485, 446672273421, 166612566160, 24493621323]
  | 5 => [86821961827, 460773982263, 10143662135, 33401143357, 113031118855, 420524523660, 455838531693, 588679086136, 252522397720, 325315330170, 97703493697, 150738763783, 538397966482, 426056613929, 531198246916, 20994457744, 168021590069, 259814326313, 326240632839, 394946478231, 472584159355, 541973610510, 300465782886, 109607649284, 169688694816, 256634781703, 62297604137, 137495904260, 254878875796, 255315673129, 390011027520, 537038160021, 274384420871, 334679375927, 516937547780, 57362153564, 181218967651, 81027989585, 117592948835, 300727205944, 50144149603, 364729073705, 516833149037, 83293306936, 348974022776, 553416130613, 578398453841, 98415935513, 133719719977, 268851871895, 415879004174, 315346714665, 373774221319, 503334305934, 10976690316, 46727495735, 349031628942, 384928710697, 79507816523, 553296724000, 192743604292, 196347822156, 379993260053, 294933889049]
  | 6 => [509665476699, 127927123982, 228835459188, 382902665339, 569775358051, 249401180247, 145922785355, 217208389708, 228599988347, 140117540877, 311329488900, 258834104361, 447902580845, 14548336695, 169918791825, 209576394759, 326334546055, 386659582047, 448465272974, 491735678983, 552054489163, 168850620497, 264337227863, 368815702151, 503947853968, 542802641042, 9612886125, 81436016644, 489681780777, 308879556751, 573948297318, 171298979905, 281410076820, 440391630867, 516796121120, 537867190422, 246942924948, 374620749899, 382075076672, 529102209173, 16364339225, 575133909101, 143748890628, 290776023047, 425908174855, 49426202716, 298054778979, 328033632379, 87660167288, 244424507512, 416708034706, 426660069517]
  | _ => []
def Sd1_1_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L7_g0 (c % 8)
  | 1 => Sd1_1_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_1_cpT_L8 : Nat → List Nat
  | 0 => [2011859583000, 4549852856344, 12898362785813, 16491173511192, 16809796370456, 784761356329, 4767504072728, 17829379768361, 20876966297624, 604427583509, 7293513236504, 7308061114409, 5564147171352, 2085377474584, 10884335796248, 1651745816600, 4016689512472, 4939386585112, 8773051088920, 12228512645141, 21267695730709, 314460274709, 623821127721, 20030628364312]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 4 => Sd1_1_cpT_L4
  | 5 => Sd1_1_cpT_L5
  | 6 => Sd1_1_cpT_L6
  | 7 => Sd1_1_cpT_L7
  | 8 => Sd1_1_cpT_L8
  | _ => fun _ => []
def Sd1_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 9, 10, 11]
  | _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 3, 6, 7, 9, 10, 13, 16, 17, 22, 22, 26, 26, 30, 33, 36, 38, 38, 42, 45, 48, 49, 52, 53, 53, 58, 59, 61, 61, 65, 68, 71, 74, 76, 78, 81, 83, 83, 87, 88, 88, 89, 89, 91, 92, 93, 95, 97, 100, 103, 104, 106, 109, 111, 113, 116, 117, 120, 120, 121, 125]
  | 1 => [127, 130, 131, 136, 139, 141, 141, 142, 143, 148, 151, 151, 154, 155, 156, 158, 161, 161, 162, 162, 166, 168, 171, 175, 175, 176, 178, 178, 182]
  | _ => []
def Sd1_1_cbT_L6_g0 : Nat → List Nat
  | 0 => [0, 2, 6, 9, 10, 11, 13, 15, 17, 22, 25, 28, 32, 36, 40, 41, 43, 44, 45, 46, 46, 47, 50, 56, 59, 59, 62, 64, 67, 68, 71, 77, 79, 81, 82, 85, 87, 89, 89, 91, 92, 96, 96, 97, 98, 100, 101, 102, 106, 109, 111, 112, 116, 118, 120, 123, 128, 132, 133, 135, 138, 139, 140, 145]
  | 1 => [146, 149, 151, 153, 155, 156, 158, 158, 159, 161, 164, 166, 166, 167, 171, 171, 173, 175, 177, 180, 182, 185, 187, 190, 191, 192, 195, 196, 197, 198, 198, 199, 202, 203, 203, 206, 208, 208, 209, 210, 211, 212, 215, 217, 219, 220, 221, 224, 227, 228, 232, 233, 234, 235, 235, 235, 238, 239, 240, 240, 241, 243, 245, 247]
  | 2 => [247, 247, 250, 251, 253, 254, 254, 259, 263, 264, 265, 268, 273, 275, 278, 281, 285, 288, 290, 290, 290, 293, 293, 294, 294, 297, 298, 300, 302, 304, 306, 308, 311, 313, 318, 321, 321, 322, 325, 326, 328, 329, 331, 331, 333, 336, 338, 340, 340, 341, 341, 341, 342, 345, 347, 347, 348, 352, 357, 359, 361, 363, 366, 367]
  | 3 => [370, 373, 377, 380, 380, 380, 382, 383, 386, 386, 386, 388, 395, 396, 398, 400, 406, 408, 409, 411, 416, 417, 420, 424, 426, 428, 433, 433, 436, 440, 442, 442, 445, 449, 452, 453, 455, 457, 458, 460, 463, 464, 464, 467, 467, 468, 468, 471, 474, 477, 478, 480, 482, 484, 484, 487, 488, 489, 491, 491, 492, 493, 495, 497]
  | 4 => [498, 498, 501, 502, 503, 504, 506, 507, 507, 512, 515, 519, 522, 523, 526, 530, 531, 532, 535, 536, 537, 539, 545, 547, 548, 549, 554, 557, 559, 559, 561, 562, 563, 565, 567, 568, 568, 570, 572, 574, 577, 579, 581, 583, 583, 589, 592, 594, 596, 600, 605, 607, 610, 613, 615, 619, 621, 624, 626, 628, 629, 630, 636, 638]
  | 5 => [639, 641, 642, 645, 648, 650, 650, 652, 655, 655, 659, 660, 661, 662, 662, 663, 665, 669, 670, 674, 674, 678, 679, 680, 682, 684, 684, 684, 688, 690, 691, 692, 696, 698, 698, 701, 702, 704, 708, 714, 714, 715, 719, 720, 721, 723, 723, 723, 723, 728, 729, 731, 734, 738, 742, 745, 749, 752, 754, 755, 757, 760, 765, 767]
  | 6 => [769, 771, 775, 779, 780, 782, 782, 784, 785, 785, 786, 788, 788, 788, 789, 791, 793, 795, 797, 798, 801, 804, 806, 810, 815, 820, 824, 824, 826, 827, 827, 828, 830, 833, 835, 837, 837, 840, 843, 845, 847, 851, 852, 852, 852, 856, 860, 861, 864, 866, 868, 870, 870, 871, 874, 875, 879, 880, 883, 883, 884, 885, 889, 895]
  | 7 => [896, 897, 899, 903, 906, 910, 913, 915, 918, 919, 921, 924, 929, 930, 931, 932, 936, 940, 940, 943, 943, 945, 947, 950, 952, 954, 955, 955, 958, 960, 962, 965, 965, 967, 969, 970, 972, 974, 975, 977, 979, 983, 983, 983, 987, 990, 990, 993, 993, 995, 997, 998, 999, 1001, 1001, 1005, 1006, 1007, 1009, 1012, 1014, 1016, 1018, 1019]
  | _ => []
def Sd1_1_cbT_L6_g1 : Nat → List Nat
  | 0 => [1021, 1025, 1027, 1029, 1030, 1031, 1032, 1035, 1036, 1041, 1043, 1043, 1044, 1044, 1044, 1045, 1047, 1049, 1052, 1053, 1057, 1061, 1065, 1066, 1069, 1072]
  | _ => []
def Sd1_1_cbT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cbT_L6_g0 (c % 8)
  | 1 => Sd1_1_cbT_L6_g1 (c % 8)
  | _ => []
def Sd1_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 5, 7, 10, 10, 15, 18, 20, 23, 26, 29, 33, 34, 36, 38, 39, 40, 45, 49, 50, 54, 56, 62, 65, 66, 69, 69, 71, 74, 77, 79, 79, 80, 82, 83, 83, 84, 87, 89, 91, 92, 93, 94, 95, 100, 101, 105, 109, 112, 114, 115, 115, 120, 120, 120, 122, 124, 126, 128, 134, 135, 140, 141]
  | 1 => [142, 144, 144, 146, 149, 153, 154, 156, 158, 160, 160, 163, 165, 167, 167, 169, 170, 174, 177, 178, 179, 180, 181, 183, 184, 187, 189, 190, 190, 191, 194, 196, 197, 200, 203, 203, 204, 206, 207, 209, 211, 213, 218, 219, 220, 221, 225, 226, 228, 232, 233, 233, 236, 237, 237, 239, 240, 242, 247, 249, 250, 251, 252, 254]
  | 2 => [263, 265, 267, 268, 270, 274, 275, 277, 278, 278, 279, 279, 279, 281, 281, 283, 286, 288, 291, 292, 294, 297, 300, 302, 303, 305, 305, 306, 308, 308, 309, 310, 311, 313, 314, 317, 321, 323, 324, 324, 325, 328, 328, 330, 332, 332, 333, 334, 334, 336, 337, 338, 340, 341, 343, 344, 346, 347, 352, 355, 356, 357, 359, 361]
  | 3 => [365, 369, 372, 373, 374, 377, 377, 378, 381, 384, 384, 386, 388, 389, 389, 390, 391, 394, 396, 399, 401, 401, 401, 406, 411, 415, 416, 417, 419, 420, 423, 428, 429, 431, 434, 435, 437, 439, 440, 442, 445, 445, 445, 447, 449, 450, 455, 456, 457, 458, 462, 463, 463, 468, 470, 472, 474, 475, 477, 479, 481, 481, 483, 484]
  | 4 => [488, 491, 493, 495, 499, 501, 501, 503, 508, 511, 513, 516, 518, 518, 519, 519, 520, 523, 525, 528, 531, 533, 535, 535, 536, 538, 540, 543, 543, 544, 546, 552, 556, 562, 562, 563, 565, 566, 568, 573, 581, 584, 587, 590, 593, 596, 597, 597, 601, 601, 602, 603, 605, 607, 611, 617, 618, 618, 619, 621, 624, 624, 629, 632]
  | 5 => [634, 637, 637, 639, 641, 643, 644, 646, 646, 646, 651, 654, 658, 660, 661, 665, 667, 667, 669, 671, 671, 675, 678, 678, 679, 680, 683, 684, 688, 690, 691, 692, 694, 695, 695, 698, 699, 701, 703, 704, 705, 708, 709, 711, 717, 721, 723, 723, 724, 725, 727, 729, 731, 735, 737, 739, 740, 740, 740, 743, 744, 747, 747, 748]
  | 6 => [750, 750, 751, 752, 754, 756, 760, 760, 762, 763, 767, 767, 771, 774, 775, 777, 777, 777, 780, 785, 788, 793, 796, 796, 797, 799, 801, 803, 805, 807, 811, 815, 816, 818, 822, 824, 825, 828, 828, 829, 829, 830, 831, 834, 834, 834, 840, 842, 845, 847, 854, 855, 858, 864, 866, 867, 869, 872, 875, 877, 879, 883, 883, 886]
  | 7 => [886, 890, 892, 894, 895, 895, 895, 897, 901, 902, 905, 907, 909, 910, 917, 922, 925, 927, 932, 936, 938, 941, 943, 944, 944, 944, 948, 948]
  | _ => []
def Sd1_1_cbT_L8 : Nat → List Nat
  | 0 => [0, 1, 1, 5, 6, 8, 9, 12, 13, 15, 18, 21, 23, 24]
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
  | 0 => checkCutEntry dom_d33_33 roots_d33_33 8 s ws hint
  | 1 => checkCutEntry dom_d5_5 roots_d5_5 7 s ws hint
  | 2 => checkCutEntry dom_d9_9 roots_d9_9 7 s ws hint
  | 3 => checkCutEntry dom_d3_3 roots_d3_3 6 s ws hint
  | 4 => checkCutEntry dom_d3_1 roots_d3_1 6 s ws hint
  | 5 => checkCutEntry dom_d15_13 roots_d15_13 4 s ws hint
  | 6 => checkCutEntry dom_d23_21 roots_d23_21 4 s ws hint
  | 7 => checkCutEntry dom_d67_67 roots_d67_67 4 s ws hint
  | 8 => checkCutEntry dom_d7_7 roots_d7_7 5 s ws hint
  | 9 => checkCutEntry dom_d11_11 roots_d11_11 5 s ws hint
  | 10 => checkCutEntry dom_d15_15 roots_d15_15 4 s ws hint
  | 11 => checkCutEntry dom_d49_49 roots_d49_49 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_67 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_49 _ hc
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
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 2 → Sd1_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 4) 2 0 = true)
theorem Sd1_1_z5_0 : span (Sd1_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_1_z5_1 : span (Sd1_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_1_z5_2 : span (Sd1_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_1_z5_3 : span (Sd1_1_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_1_z5_4 : span (Sd1_1_Z 5) 4 16 = true := by decide +kernel
theorem Sd1_1_z5_5 : span (Sd1_1_Z 5) 4 20 = true := by decide +kernel
theorem Sd1_1_z5_6 : span (Sd1_1_Z 5) 2 24 = true := by decide +kernel
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 26 → Sd1_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_1_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_1_z5_1 i (by omega) (by omega) else span_ok Sd1_1_z5_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd1_1_z5_3 i (by omega) (by omega) else span_ok Sd1_1_z5_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd1_1_z5_5 i (by omega) (by omega) else span_ok Sd1_1_z5_6 i (by omega) (by omega))))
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
theorem Sd1_1_z6_26 : span (Sd1_1_Z 6) 4 104 = true := by decide +kernel
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 108 → Sd1_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 52 then (if h1 : i < 24 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok Sd1_1_z6_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok Sd1_1_z6_1 i (by omega) (by omega) else span_ok Sd1_1_z6_2 i (by omega) (by omega))) else (if h3 : i < 16 then span_ok Sd1_1_z6_3 i (by omega) (by omega) else (if h4 : i < 20 then span_ok Sd1_1_z6_4 i (by omega) (by omega) else span_ok Sd1_1_z6_5 i (by omega) (by omega)))) else (if h2 : i < 36 then (if h3 : i < 28 then span_ok Sd1_1_z6_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok Sd1_1_z6_7 i (by omega) (by omega) else span_ok Sd1_1_z6_8 i (by omega) (by omega))) else (if h3 : i < 44 then (if h4 : i < 40 then span_ok Sd1_1_z6_9 i (by omega) (by omega) else span_ok Sd1_1_z6_10 i (by omega) (by omega)) else (if h4 : i < 48 then span_ok Sd1_1_z6_11 i (by omega) (by omega) else span_ok Sd1_1_z6_12 i (by omega) (by omega))))) else (if h1 : i < 80 then (if h2 : i < 64 then (if h3 : i < 56 then span_ok Sd1_1_z6_13 i (by omega) (by omega) else (if h4 : i < 60 then span_ok Sd1_1_z6_14 i (by omega) (by omega) else span_ok Sd1_1_z6_15 i (by omega) (by omega))) else (if h3 : i < 72 then (if h4 : i < 68 then span_ok Sd1_1_z6_16 i (by omega) (by omega) else span_ok Sd1_1_z6_17 i (by omega) (by omega)) else (if h4 : i < 76 then span_ok Sd1_1_z6_18 i (by omega) (by omega) else span_ok Sd1_1_z6_19 i (by omega) (by omega)))) else (if h2 : i < 92 then (if h3 : i < 84 then span_ok Sd1_1_z6_20 i (by omega) (by omega) else (if h4 : i < 88 then span_ok Sd1_1_z6_21 i (by omega) (by omega) else span_ok Sd1_1_z6_22 i (by omega) (by omega))) else (if h3 : i < 100 then (if h4 : i < 96 then span_ok Sd1_1_z6_23 i (by omega) (by omega) else span_ok Sd1_1_z6_24 i (by omega) (by omega)) else (if h4 : i < 104 then span_ok Sd1_1_z6_25 i (by omega) (by omega) else span_ok Sd1_1_z6_26 i (by omega) (by omega))))))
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
theorem Sd1_1_z7_28 : span (Sd1_1_Z 7) 4 112 = true := by decide +kernel
theorem Sd1_1_z7_29 : span (Sd1_1_Z 7) 4 116 = true := by decide +kernel
theorem Sd1_1_z7_30 : span (Sd1_1_Z 7) 4 120 = true := by decide +kernel
theorem Sd1_1_z7_31 : span (Sd1_1_Z 7) 4 124 = true := by decide +kernel
theorem Sd1_1_z7_32 : span (Sd1_1_Z 7) 3 128 = true := by decide +kernel
theorem Sd1_1_z7 : ∀ i, 0 ≤ i → i < 131 → Sd1_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 64 then (if h1 : i < 32 then (if h2 : i < 16 then (if h3 : i < 8 then (if h4 : i < 4 then span_ok Sd1_1_z7_0 i (by omega) (by omega) else span_ok Sd1_1_z7_1 i (by omega) (by omega)) else (if h4 : i < 12 then span_ok Sd1_1_z7_2 i (by omega) (by omega) else span_ok Sd1_1_z7_3 i (by omega) (by omega))) else (if h3 : i < 24 then (if h4 : i < 20 then span_ok Sd1_1_z7_4 i (by omega) (by omega) else span_ok Sd1_1_z7_5 i (by omega) (by omega)) else (if h4 : i < 28 then span_ok Sd1_1_z7_6 i (by omega) (by omega) else span_ok Sd1_1_z7_7 i (by omega) (by omega)))) else (if h2 : i < 48 then (if h3 : i < 40 then (if h4 : i < 36 then span_ok Sd1_1_z7_8 i (by omega) (by omega) else span_ok Sd1_1_z7_9 i (by omega) (by omega)) else (if h4 : i < 44 then span_ok Sd1_1_z7_10 i (by omega) (by omega) else span_ok Sd1_1_z7_11 i (by omega) (by omega))) else (if h3 : i < 56 then (if h4 : i < 52 then span_ok Sd1_1_z7_12 i (by omega) (by omega) else span_ok Sd1_1_z7_13 i (by omega) (by omega)) else (if h4 : i < 60 then span_ok Sd1_1_z7_14 i (by omega) (by omega) else span_ok Sd1_1_z7_15 i (by omega) (by omega))))) else (if h1 : i < 96 then (if h2 : i < 80 then (if h3 : i < 72 then (if h4 : i < 68 then span_ok Sd1_1_z7_16 i (by omega) (by omega) else span_ok Sd1_1_z7_17 i (by omega) (by omega)) else (if h4 : i < 76 then span_ok Sd1_1_z7_18 i (by omega) (by omega) else span_ok Sd1_1_z7_19 i (by omega) (by omega))) else (if h3 : i < 88 then (if h4 : i < 84 then span_ok Sd1_1_z7_20 i (by omega) (by omega) else span_ok Sd1_1_z7_21 i (by omega) (by omega)) else (if h4 : i < 92 then span_ok Sd1_1_z7_22 i (by omega) (by omega) else span_ok Sd1_1_z7_23 i (by omega) (by omega)))) else (if h2 : i < 112 then (if h3 : i < 104 then (if h4 : i < 100 then span_ok Sd1_1_z7_24 i (by omega) (by omega) else span_ok Sd1_1_z7_25 i (by omega) (by omega)) else (if h4 : i < 108 then span_ok Sd1_1_z7_26 i (by omega) (by omega) else span_ok Sd1_1_z7_27 i (by omega) (by omega))) else (if h3 : i < 120 then (if h4 : i < 116 then span_ok Sd1_1_z7_28 i (by omega) (by omega) else span_ok Sd1_1_z7_29 i (by omega) (by omega)) else (if h4 : i < 124 then span_ok Sd1_1_z7_30 i (by omega) (by omega) else (if h5 : i < 128 then span_ok Sd1_1_z7_31 i (by omega) (by omega) else span_ok Sd1_1_z7_32 i (by omega) (by omega)))))))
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
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 60, 61)] (by decide +kernel) (by decide +kernel) low_d1_1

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112410__k11_aux

theorem PEqualNP.Outside.V_meta_112410__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340121017896158891489331240839225016320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340121017896158891489331240839225016320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112410__k11_aux.upper, PEqualNP.Outside.V_meta_112410__k11_aux.lower⟩
