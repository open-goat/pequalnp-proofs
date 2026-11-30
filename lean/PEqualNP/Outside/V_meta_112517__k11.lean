import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112517__k11_aux

def tabT : ℕ := 0xfffcfaf0ff000000 * 2 ^ 64 + 0xf0c0000000000000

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

def dom_d71_67 : Nat := (578721382704613384 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d71_67 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd71_67_pairsG : List (Nat × Nat) := [(75, 91), (75, 107), (83, 91), (83, 115), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd71_67_r1sG : List Nat := [75, 75, 83, 83, 99, 99]
set_option maxRecDepth 100000 in
def Sd71_67_r2sG : List Nat := [91, 107, 91, 115, 107, 115]
def Sd71_67_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd71_67_pool6G : List Nat := []
def Sd71_67_xsM : List Nat := roots_d71_67.map (· &&& dom_d71_67)
def Sd71_67_goalM : Nat := goalT &&& dom_d71_67
def Sd71_67_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd71_67_dictT : Nat → List Nat
  | 0 => [(576469548530665472 * 18446744073709551616 + 0), (578712552251850752 * 18446744073709551616 + 0), (578721382569869312 * 18446744073709551616 + 0)]
  | _ => []
def Sd71_67_wireAt (i : Nat) : Nat := (Sd71_67_dictT (i / 64)).getD (i % 64) 0
def Sd71_67_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd71_67_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd71_67_stT : Nat → Nat → List (List Nat)
  | 2 => Sd71_67_stT_L2
  | 3 => Sd71_67_stT_L3
  | _ => fun _ => []
def Sd71_67_SS (s j : Nat) : List Nat := ((Sd71_67_stT s (j / 64)).getD (j % 64) []).map Sd71_67_wireAt
def Sd71_67_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd71_67_SS s j).map (fun w => (w, projBit Sd71_67_r1sG w, projBit Sd71_67_r2sG w))
theorem Sd71_67_SD_eq (s j : Nat) :
    Sd71_67_SD s j = (Sd71_67_SS s j).map (fun w => (w, projBit Sd71_67_r1sG w, projBit Sd71_67_r2sG w)) := rfl
def Sd71_67_htAt (s i : Nat) : Nat := hk 0 (Sd71_67_SS s i)
def Sd71_67_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd71_67_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd71_67_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd71_67_btT : Nat → Nat → List Nat
  | 2 => Sd71_67_btT_L2
  | 3 => Sd71_67_btT_L3
  | _ => fun _ => []
def Sd71_67_btAt (s b : Nat) : Nat := (Sd71_67_btT s (b / 64)).getD (b % 64) 0
def Sd71_67_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd71_67_htAt s) (Sd71_67_NN s) h1 4 (Sd71_67_btAt s (h1 % Sd71_67_BM s))
def Sd71_67_idx (s : Nat) (zs : List Nat) : Nat := Sd71_67_idxH s (hk 0 zs)
def Sd71_67_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd71_67_CM : Nat → Nat
  | _ => 1
def Sd71_67_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd71_67_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd71_67_cbAt (s b : Nat) : Nat := (Sd71_67_cbT s (b / 64)).getD (b % 64) 0
def Sd71_67_cpAt (s i : Nat) : Nat := (Sd71_67_cpT s (i / 64)).getD (i % 64) 0
def Sd71_67_cvAt (k : Nat) : Nat :=
  let e := (Sd71_67_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd71_67_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd71_67_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd71_67_cpAt s) (fun k => Sd71_67_checkCutByIdx s ws (Sd71_67_cvAt k)) (h1 / Sd71_67_CM s) 12
    (Sd71_67_cbAt s (h1 % Sd71_67_CM s)) (Sd71_67_cbAt s (h1 % Sd71_67_CM s + 1))
def Sd71_67_cutHit (s : Nat) (ws : List Nat) : Bool := Sd71_67_cutHitH s (hk 0 ws) ws
theorem Sd71_67_cutHitH_sound {u ys} (h : Sd71_67_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d71_67 Sd71_67_goalM u ys := by
  unfold Sd71_67_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd71_67_checkCutByIdx u ys (Sd71_67_cvAt k) = true := hk1
  unfold Sd71_67_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd71_67_cutHit_sound {u ys} (h : Sd71_67_cutHit u ys = true) : ¬ RunD dom_d71_67 Sd71_67_goalM u ys := Sd71_67_cutHitH_sound h
def Sd71_67_symsG : List (List (Nat × Nat)) := []
theorem Sd71_67_symsG_ok : Sd71_67_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d71_67 == dom_d71_67) && (applyMoves ms Sd71_67_goalM == Sd71_67_goalM)) = true := by decide +kernel
def Sd71_67_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd71_67_xsG : List Nat := [(576469548530665472 * 18446744073709551616 + 0), (578712552251850752 * 18446744073709551616 + 0), (578721382569869312 * 18446744073709551616 + 0)]
def Sd71_67_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd71_67_symsG cz (hk 0 cz)
def Sd71_67_oriC (zs : List Nat) : List Nat := capply dom_d71_67 Sd71_67_goalM (csel (ckeys Sd71_67_xsG Sd71_67_goalM zs) Sd71_67_netG) zs
def Sd71_67_ori (zs : List Nat) : List Nat := Sd71_67_oriP (Sd71_67_oriC zs)
theorem Sd71_67_ori_ok {u ys} (h : RunD dom_d71_67 Sd71_67_goalM u ys) : RunD dom_d71_67 Sd71_67_goalM u (Sd71_67_ori ys) :=
  pickMin_runD 0 (Sd71_67_oriC ys) (capply_runD (csel (ckeys Sd71_67_xsG Sd71_67_goalM ys) Sd71_67_netG) ys h) Sd71_67_symsG (Sd71_67_oriC ys) (hk 0 (Sd71_67_oriC ys)) Sd71_67_symsG_ok (capply_runD (csel (ckeys Sd71_67_xsG Sd71_67_goalM ys) Sd71_67_netG) ys h)
def Sd71_67_Z (s : Nat) := bar dom_d71_67 Sd71_67_goalM Sd71_67_pairsG Sd71_67_r1sG Sd71_67_r2sG Sd71_67_mpG Sd71_67_SD Sd71_67_SS Sd71_67_NN Sd71_67_htAt Sd71_67_idxH Sd71_67_ori 0 Sd71_67_pool6G Sd71_67_cutHitH s
theorem Sd71_67_z0 : ∀ i, 0 ≤ i → i < 0 → Sd71_67_Z 0 i = true := by omega
theorem Sd71_67_z1 : ∀ i, 0 ≤ i → i < 0 → Sd71_67_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_67_z2 : ∀ i, 0 ≤ i → i < 1 → Sd71_67_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd71_67_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_67_z3 : ∀ i, 0 ≤ i → i < 1 → Sd71_67_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd71_67_Z 3) 1 0 = true)
theorem Sd71_67_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd71_67_NN s, Sd71_67_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd71_67_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_67_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_67_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_67_z3 i (Nat.zero_le i) hi
def Sd71_67_RootG (s : Nat) : Bool :=
  scr dom_d71_67 Sd71_67_goalM s Sd71_67_pool6G Sd71_67_xsM || Sd71_67_cutHit s (Sd71_67_ori Sd71_67_xsM) || found Sd71_67_SS Sd71_67_NN Sd71_67_idx s (Sd71_67_ori Sd71_67_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_67_rootChecked : span Sd71_67_RootG 2 2 = true := by decide +kernel
theorem Sd71_67_proper_failG : ∀ zs ∈ Sd71_67_xsM.sublists, zs ≠ Sd71_67_xsM → unorientedCov Sd71_67_pairsG zs = false := by decide +kernel
theorem Sd71_67_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d71_67 Sd71_67_goalM s Sd71_67_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd71_67_rootChecked s hmin (by omega)
  unfold Sd71_67_RootG at hr
  rw [scr_no Sd71_67_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd71_67_cutHit_sound hcut (Sd71_67_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd71_67_SD_eq (by decide +kernel) Sd71_67_ori_ok Sd71_67_cutHitH_sound Sd71_67_checked s hs _ hf.1 (Run.perm hf.2 (Sd71_67_ori_ok h))
theorem Sd71_67_noCircuit : Lower dom_d71_67 roots_d71_67 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd71_67_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd71_67_proper_failG Sd71_67_noRunFull
theorem low_d71_67 : Lower dom_d71_67 roots_d71_67 goalT 4 := Sd71_67_noCircuit

def dom_d7_3 : Nat := (578721382704613384 * 18446744073709551616 + 578721382704613384)
set_option maxRecDepth 100000 in
def roots_d7_3 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_3 : Lower dom_d7_3 roots_d7_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578721382704613384 * 18446744073709551616 + 0), 27, 91)] (by decide +kernel) (by decide +kernel) low_d71_67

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

def dom_d11_11 : Nat := (9799982325021313024 * 18446744073709551616 + 9799982325021313024)
set_option maxRecDepth 100000 in
def roots_d11_11 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_11 : Lower dom_d11_11 roots_d11_11 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 59, 63)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d43_35 : Nat := (38281180948201472 * 18446744073709551616 + 38281180948201472)
set_option maxRecDepth 100000 in
def roots_d43_35 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d43_35 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446744069414584320, 32)]
theorem lowT_d43_35 : Lower dom_d71_67 roots_d71_67 (applyMoves isoMv_d43_35 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_67
theorem low_d43_35 : Lower dom_d43_35 roots_d43_35 goalT 4 :=
  lower_iso isoMv_d43_35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d43_35

def dom_d35_35 : Nat := (9838263503687778304 * 18446744073709551616 + 9838263503687778304)
set_option maxRecDepth 100000 in
def roots_d35_35 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_35 : Lower dom_d35_35 roots_d35_35 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982322739576832 * 18446744073709551616 + 9799982322739576832), 99, 107)] (by decide +kernel) (by decide +kernel) low_d43_35

def dom_d67_67 : Nat := (9838263505978427528 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_67 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_67 : Lower dom_d67_67 roots_d67_67 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 0), 99, 103)] (by decide +kernel) (by decide +kernel) low_d71_67

def dom_d19_19 : Nat := (9838113388281462784 * 18446744073709551616 + 9838113388281462784)
set_option maxRecDepth 100000 in
def roots_d19_19 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd19_19_pairsG : List (Nat × Nat) := [(23, 55), (27, 91), (31, 63), (31, 95), (51, 55), (51, 115), (59, 63), (59, 123), (83, 91), (83, 115), (87, 95), (87, 119)]
set_option maxRecDepth 100000 in
def Sd19_19_r1sG : List Nat := [23, 27, 31, 31, 51, 51, 59, 59, 83, 83, 87, 87]
set_option maxRecDepth 100000 in
def Sd19_19_r2sG : List Nat := [55, 91, 63, 95, 55, 115, 63, 123, 91, 115, 95, 119]
def Sd19_19_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd19_19_pool6G : List Nat := []
def Sd19_19_xsM : List Nat := roots_d19_19.map (· &&& dom_d19_19)
def Sd19_19_goalM : Nat := goalT &&& dom_d19_19
def Sd19_19_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd19_19_dictT : Nat → List Nat
  | 0 => [(9259400836029612032 * 18446744073709551616 + 9259400836029612032), (9799832791439900672 * 18446744073709551616 + 9799832791439900672), (9838113385990848512 * 18446744073709551616 + 9838113385990848512), (9838113388281462784 * 18446744073709551616 + 0)]
  | _ => []
def Sd19_19_wireAt (i : Nat) : Nat := (Sd19_19_dictT (i / 64)).getD (i % 64) 0
def Sd19_19_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd19_19_stT : Nat → Nat → List (List Nat)
  | 3 => Sd19_19_stT_L3
  | _ => fun _ => []
def Sd19_19_SS (s j : Nat) : List Nat := ((Sd19_19_stT s (j / 64)).getD (j % 64) []).map Sd19_19_wireAt
def Sd19_19_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd19_19_SS s j).map (fun w => (w, projBit Sd19_19_r1sG w, projBit Sd19_19_r2sG w))
theorem Sd19_19_SD_eq (s j : Nat) :
    Sd19_19_SD s j = (Sd19_19_SS s j).map (fun w => (w, projBit Sd19_19_r1sG w, projBit Sd19_19_r2sG w)) := rfl
def Sd19_19_htAt (s i : Nat) : Nat := hk 0 (Sd19_19_SS s i)
def Sd19_19_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd19_19_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd19_19_btT : Nat → Nat → List Nat
  | 3 => Sd19_19_btT_L3
  | _ => fun _ => []
def Sd19_19_btAt (s b : Nat) : Nat := (Sd19_19_btT s (b / 64)).getD (b % 64) 0
def Sd19_19_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd19_19_htAt s) (Sd19_19_NN s) h1 4 (Sd19_19_btAt s (h1 % Sd19_19_BM s))
def Sd19_19_idx (s : Nat) (zs : List Nat) : Nat := Sd19_19_idxH s (hk 0 zs)
def Sd19_19_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd19_19_CM : Nat → Nat
  | _ => 1
def Sd19_19_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_19_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_19_cbAt (s b : Nat) : Nat := (Sd19_19_cbT s (b / 64)).getD (b % 64) 0
def Sd19_19_cpAt (s i : Nat) : Nat := (Sd19_19_cpT s (i / 64)).getD (i % 64) 0
def Sd19_19_cvAt (k : Nat) : Nat :=
  let e := (Sd19_19_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd19_19_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd19_19_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd19_19_cpAt s) (fun k => Sd19_19_checkCutByIdx s ws (Sd19_19_cvAt k)) (h1 / Sd19_19_CM s) 12
    (Sd19_19_cbAt s (h1 % Sd19_19_CM s)) (Sd19_19_cbAt s (h1 % Sd19_19_CM s + 1))
def Sd19_19_cutHit (s : Nat) (ws : List Nat) : Bool := Sd19_19_cutHitH s (hk 0 ws) ws
theorem Sd19_19_cutHitH_sound {u ys} (h : Sd19_19_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d19_19 Sd19_19_goalM u ys := by
  unfold Sd19_19_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd19_19_checkCutByIdx u ys (Sd19_19_cvAt k) = true := hk1
  unfold Sd19_19_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd19_19_cutHit_sound {u ys} (h : Sd19_19_cutHit u ys = true) : ¬ RunD dom_d19_19 Sd19_19_goalM u ys := Sd19_19_cutHitH_sound h
def Sd19_19_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446744069414584320, 32)]]
theorem Sd19_19_symsG_ok : Sd19_19_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d19_19 == dom_d19_19) && (applyMoves ms Sd19_19_goalM == Sd19_19_goalM)) = true := by decide +kernel
def Sd19_19_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd19_19_xsG : List Nat := []
def Sd19_19_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd19_19_symsG cz (hk 0 cz)
def Sd19_19_oriC (zs : List Nat) : List Nat := capply dom_d19_19 Sd19_19_goalM (csel (ckeys Sd19_19_xsG Sd19_19_goalM zs) Sd19_19_netG) zs
def Sd19_19_ori (zs : List Nat) : List Nat := Sd19_19_oriP (Sd19_19_oriC zs)
theorem Sd19_19_ori_ok {u ys} (h : RunD dom_d19_19 Sd19_19_goalM u ys) : RunD dom_d19_19 Sd19_19_goalM u (Sd19_19_ori ys) :=
  pickMin_runD 0 (Sd19_19_oriC ys) (capply_runD (csel (ckeys Sd19_19_xsG Sd19_19_goalM ys) Sd19_19_netG) ys h) Sd19_19_symsG (Sd19_19_oriC ys) (hk 0 (Sd19_19_oriC ys)) Sd19_19_symsG_ok (capply_runD (csel (ckeys Sd19_19_xsG Sd19_19_goalM ys) Sd19_19_netG) ys h)
def Sd19_19_Z (s : Nat) := bar dom_d19_19 Sd19_19_goalM Sd19_19_pairsG Sd19_19_r1sG Sd19_19_r2sG Sd19_19_mpG Sd19_19_SD Sd19_19_SS Sd19_19_NN Sd19_19_htAt Sd19_19_idxH Sd19_19_ori 0 Sd19_19_pool6G Sd19_19_cutHitH s
theorem Sd19_19_z0 : ∀ i, 0 ≤ i → i < 0 → Sd19_19_Z 0 i = true := by omega
theorem Sd19_19_z1 : ∀ i, 0 ≤ i → i < 0 → Sd19_19_Z 1 i = true := by omega
theorem Sd19_19_z2 : ∀ i, 0 ≤ i → i < 0 → Sd19_19_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_19_z3 : ∀ i, 0 ≤ i → i < 1 → Sd19_19_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd19_19_Z 3) 1 0 = true)
theorem Sd19_19_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd19_19_NN s, Sd19_19_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd19_19_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_19_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_19_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_19_z3 i (Nat.zero_le i) hi
def Sd19_19_RootG (s : Nat) : Bool :=
  scr dom_d19_19 Sd19_19_goalM s Sd19_19_pool6G Sd19_19_xsM || Sd19_19_cutHit s (Sd19_19_ori Sd19_19_xsM) || found Sd19_19_SS Sd19_19_NN Sd19_19_idx s (Sd19_19_ori Sd19_19_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_19_rootChecked : span Sd19_19_RootG 1 3 = true := by decide +kernel
theorem Sd19_19_proper_failG : ∀ zs ∈ Sd19_19_xsM.sublists, zs ≠ Sd19_19_xsM → unorientedCov Sd19_19_pairsG zs = false := by decide +kernel
theorem Sd19_19_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d19_19 Sd19_19_goalM s Sd19_19_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd19_19_rootChecked s hmin (by omega)
  unfold Sd19_19_RootG at hr
  rw [scr_no Sd19_19_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd19_19_cutHit_sound hcut (Sd19_19_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd19_19_SD_eq (by decide +kernel) Sd19_19_ori_ok Sd19_19_cutHitH_sound Sd19_19_checked s hs _ hf.1 (Run.perm hf.2 (Sd19_19_ori_ok h))
theorem Sd19_19_noCircuit : Lower dom_d19_19 roots_d19_19 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd19_19_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd19_19_proper_failG Sd19_19_noRunFull
theorem low_d19_19 : Lower dom_d19_19 roots_d19_19 goalT 4 := Sd19_19_noCircuit

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_3_pairsG : List (Nat × Nat) := [(23, 55), (27, 91), (31, 63), (31, 95), (39, 55), (39, 103), (43, 107), (47, 63), (47, 111), (51, 55), (51, 115), (59, 63), (59, 123), (71, 103), (75, 91), (75, 107), (79, 95), (79, 111), (83, 91), (83, 115), (87, 95), (87, 119), (99, 103), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd3_3_r1sG : List Nat := [23, 27, 31, 31, 39, 39, 43, 47, 47, 51, 51, 59, 59, 71, 75, 75, 79, 79, 83, 83, 87, 87, 99, 99, 99]
set_option maxRecDepth 100000 in
def Sd3_3_r2sG : List Nat := [55, 91, 63, 95, 55, 103, 107, 63, 111, 55, 115, 63, 123, 103, 91, 107, 95, 111, 91, 115, 95, 119, 103, 107, 115]
def Sd3_3_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd3_3_pool6G : List Nat := []
def Sd3_3_xsM : List Nat := roots_d3_3.map (· &&& dom_d3_3)
def Sd3_3_goalM : Nat := goalT &&& dom_d3_3
def Sd3_3_NN : Nat → Nat
  | 4 => 1
  | 5 => 13
  | 6 => 8
  | 7 => 1
  | _ => 0
def Sd3_3_dictT : Nat → List Nat
  | 0 => [(9259542123273814144 * 18446744073709551616 + 9259542123273814144), (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (9838113385990848512 * 18446744073709551616 + 9838113385990848512), (9838113388281462784 * 18446744073709551616 + 0), (9838263503687778304 * 18446744073709551616 + 0), (150117696964744 * 18446744073709551616 + 150117696964744), (9259542121117908992 * 18446744073709551616 + 9259542121117908992), (9838263503687778304 * 18446744073709551616 + 9838263503687778304), (9838263505978427528 * 18446744073709551616 + 0), (2290649224 * 18446744073709551616 + 9838263505978427528), (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (38281180957114504 * 18446744073709551616 + 38281180957114504), 9838263505978427528, (9838113385990848512 * 18446744073709551616 + 0), (150117696964744 * 18446744073709551616 + 9838263505978427528), (2290649224 * 18446744073709551616 + 2290649224), (9838254675525664896 * 18446744073709551616 + 9259542123273814144)]
  | _ => []
def Sd3_3_wireAt (i : Nat) : Nat := (Sd3_3_dictT (i / 64)).getD (i % 64) 0
def Sd3_3_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_3_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 6, 1, 7, 8], [9, 0, 1, 10, 7, 8], [5, 0, 1, 7, 8], [5, 6, 1, 10, 7, 8], [0, 1, 2, 10, 4, 8], [0, 1, 2, 3, 7, 8], [5, 11, 0, 7, 8], [12, 5, 0, 1, 7], [0, 1, 13, 10, 7, 8], [14, 0, 1, 10, 7, 8], [12, 15, 0, 1, 10], [12, 11, 0, 10, 7], [1, 3, 10, 16, 7, 8]]
  | _ => []
def Sd3_3_stT_L6 : Nat → List (List Nat)
  | 0 => [[5, 0, 1, 10, 7, 8], [0, 1, 10, 7, 8], [0, 1, 10, 4, 7, 8], [11, 0, 10, 7, 8], [0, 1, 3, 10, 7, 8], [6, 1, 10, 7, 8], [12, 0, 1, 10, 7], [5, 0, 1, 7, 8]]
  | _ => []
def Sd3_3_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 1, 10, 7, 8]]
  | _ => []
def Sd3_3_stT : Nat → Nat → List (List Nat)
  | 4 => Sd3_3_stT_L4
  | 5 => Sd3_3_stT_L5
  | 6 => Sd3_3_stT_L6
  | 7 => Sd3_3_stT_L7
  | _ => fun _ => []
def Sd3_3_SS (s j : Nat) : List Nat := ((Sd3_3_stT s (j / 64)).getD (j % 64) []).map Sd3_3_wireAt
def Sd3_3_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_3_SS s j).map (fun w => (w, projBit Sd3_3_r1sG w, projBit Sd3_3_r2sG w))
theorem Sd3_3_SD_eq (s j : Nat) :
    Sd3_3_SD s j = (Sd3_3_SS s j).map (fun w => (w, projBit Sd3_3_r1sG w, projBit Sd3_3_r2sG w)) := rfl
def Sd3_3_htAt (s i : Nat) : Nat := hk 0 (Sd3_3_SS s i)
def Sd3_3_BM : Nat → Nat
  | 4 => 2
  | 5 => 20
  | 6 => 13
  | 7 => 2
  | _ => 1
def Sd3_3_btT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_3_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 3, 3, 6, 7, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 13, 13]
  | _ => []
def Sd3_3_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 3, 3, 3, 3, 4, 5, 6, 7, 8]
  | _ => []
def Sd3_3_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_3_btT : Nat → Nat → List Nat
  | 4 => Sd3_3_btT_L4
  | 5 => Sd3_3_btT_L5
  | 6 => Sd3_3_btT_L6
  | 7 => Sd3_3_btT_L7
  | _ => fun _ => []
def Sd3_3_btAt (s b : Nat) : Nat := (Sd3_3_btT s (b / 64)).getD (b % 64) 0
def Sd3_3_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_3_htAt s) (Sd3_3_NN s) h1 4 (Sd3_3_btAt s (h1 % Sd3_3_BM s))
def Sd3_3_idx (s : Nat) (zs : List Nat) : Nat := Sd3_3_idxH s (hk 0 zs)
def Sd3_3_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (528644, 0), (0, 0), (4, 0), (8, 0), (5, 0), (1, 0), (7, 0), (524546, 0), (803075, 0), (2, 0), (803072, 0), (6, 0), (819456, 0), (786688, 0)]
  | _ => []
def Sd3_3_CM : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 37
  | 6 => 7
  | _ => 1
def Sd3_3_cpT_L3 : Nat → List Nat
  | 0 => [46695508803584, 61816280121344]
  | _ => []
def Sd3_3_cpT_L4 : Nat → List Nat
  | 0 => [5178368851968, 15602468061187, 18810299678720, 24384473268229, 30933030273031, 985658687488, 15228471934978, 2358874669057, 30065553833990, 18075679129604, 7483061043202]
  | _ => []
def Sd3_3_cpT_L5 : Nat → List Nat
  | 0 => [54116941832, 630073982981, 1638270697481, 413305798658, 580767318016, 1439788892171, 2270972739591, 974155874306, 1213469360130, 2504564670464, 82836783113, 3805825335298, 3892926218240, 1413679480839, 2355062505479, 686073839616, 1205172371458, 2334944657417, 3039515246594, 3804303196160, 1335098736640, 2426897563651, 2438721110018, 3668622049294, 1369394184195, 1566587813900, 1627893727242, 2611118669826, 4027537948674, 2258887442442, 3094349873162, 6492787900423, 1171566362626, 3431609139208, 40128741378, 5659297447943, 6932186529792, 371881148423, 1822958747651, 5293237141514, 384178520067, 734428921856, 3892074840064, 566946168836, 1553077895174, 3865064374276, 3926370287619, 240139894791, 2534310215687, 1057948303363, 1476806836231, 1527829823488, 1878432284682, 4034118746114, 165128765448, 1936211705856, 3862399483911, 2621068083206, 2670357708804, 2707700842502, 271817244672, 622419705864, 1020738207748, 3484147712002]
  | 1 => [2814563319813, 1310129455114, 2218255319040, 1223155384323, 2418387517453, 3800577212421, 2469481873410, 3760577183744]
  | _ => []
def Sd3_3_cpT_L6 : Nat → List Nat
  | 0 => [3069770137600, 6192565190658, 9928856567818, 7238226477059, 212109164550, 13801627320322, 20116505362434, 6924970229770, 8075672092672, 18416209559554, 21288414937090, 6370196848646]
  | _ => []
def Sd3_3_cpT : Nat → Nat → List Nat
  | 3 => Sd3_3_cpT_L3
  | 4 => Sd3_3_cpT_L4
  | 5 => Sd3_3_cpT_L5
  | 6 => Sd3_3_cpT_L6
  | _ => fun _ => []
def Sd3_3_cbT_L3 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd3_3_cbT_L4 : Nat → List Nat
  | 0 => [0, 5, 7, 7, 9, 10, 11]
  | _ => []
def Sd3_3_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 7, 10, 10, 13, 15, 15, 20, 24, 28, 29, 32, 34, 37, 39, 40, 40, 40, 43, 47, 49, 54, 54, 57, 59, 60, 63, 64, 64, 65, 66, 67, 68, 70, 72]
  | _ => []
def Sd3_3_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 3, 3, 4, 7, 11, 12]
  | _ => []
def Sd3_3_cbT : Nat → Nat → List Nat
  | 3 => Sd3_3_cbT_L3
  | 4 => Sd3_3_cbT_L4
  | 5 => Sd3_3_cbT_L5
  | 6 => Sd3_3_cbT_L6
  | _ => fun _ => []
def Sd3_3_cbAt (s b : Nat) : Nat := (Sd3_3_cbT s (b / 64)).getD (b % 64) 0
def Sd3_3_cpAt (s i : Nat) : Nat := (Sd3_3_cpT s (i / 64)).getD (i % 64) 0
def Sd3_3_cvAt (k : Nat) : Nat :=
  let e := (Sd3_3_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_3_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_3 roots_d7_3 5 s ws hint
  | 1 => checkCutEntry dom_d7_7 roots_d7_7 5 s ws hint
  | 2 => checkCutEntry dom_d11_11 roots_d11_11 5 s ws hint
  | 3 => checkCutEntry dom_d35_35 roots_d35_35 5 s ws hint
  | 4 => checkCutEntry dom_d67_67 roots_d67_67 5 s ws hint
  | 5 => checkCutEntry dom_d19_19 roots_d19_19 4 s ws hint
  | 6 => checkCutEntry dom_d15_15 roots_d15_15 4 s ws hint
  | 7 => checkCutEntry dom_d43_35 roots_d43_35 4 s ws hint
  | 8 => checkCutEntry dom_d71_67 roots_d71_67 4 s ws hint
  | _ => false
def Sd3_3_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd3_3_cpAt s) (fun k => Sd3_3_checkCutByIdx s ws (Sd3_3_cvAt k)) (h1 / Sd3_3_CM s) 12
    (Sd3_3_cbAt s (h1 % Sd3_3_CM s)) (Sd3_3_cbAt s (h1 % Sd3_3_CM s + 1))
def Sd3_3_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_3_cutHitH s (hk 0 ws) ws
theorem Sd3_3_cutHitH_sound {u ys} (h : Sd3_3_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_3 Sd3_3_goalM u ys := by
  unfold Sd3_3_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd3_3_checkCutByIdx u ys (Sd3_3_cvAt k) = true := hk1
  unfold Sd3_3_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_67 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d71_67 _ hc
  · contradiction
theorem Sd3_3_cutHit_sound {u ys} (h : Sd3_3_cutHit u ys = true) : ¬ RunD dom_d3_3 Sd3_3_goalM u ys := Sd3_3_cutHitH_sound h
def Sd3_3_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446744069414584320, 32)]]
theorem Sd3_3_symsG_ok : Sd3_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_3 == dom_d3_3) && (applyMoves ms Sd3_3_goalM == Sd3_3_goalM)) = true := by decide +kernel
def Sd3_3_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd3_3_xsG : List Nat := []
def Sd3_3_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_3_symsG cz (hk 0 cz)
def Sd3_3_oriC (zs : List Nat) : List Nat := capply dom_d3_3 Sd3_3_goalM (csel (ckeys Sd3_3_xsG Sd3_3_goalM zs) Sd3_3_netG) zs
def Sd3_3_ori (zs : List Nat) : List Nat := Sd3_3_oriP (Sd3_3_oriC zs)
theorem Sd3_3_ori_ok {u ys} (h : RunD dom_d3_3 Sd3_3_goalM u ys) : RunD dom_d3_3 Sd3_3_goalM u (Sd3_3_ori ys) :=
  pickMin_runD 0 (Sd3_3_oriC ys) (capply_runD (csel (ckeys Sd3_3_xsG Sd3_3_goalM ys) Sd3_3_netG) ys h) Sd3_3_symsG (Sd3_3_oriC ys) (hk 0 (Sd3_3_oriC ys)) Sd3_3_symsG_ok (capply_runD (csel (ckeys Sd3_3_xsG Sd3_3_goalM ys) Sd3_3_netG) ys h)
def Sd3_3_Z (s : Nat) := bar dom_d3_3 Sd3_3_goalM Sd3_3_pairsG Sd3_3_r1sG Sd3_3_r2sG Sd3_3_mpG Sd3_3_SD Sd3_3_SS Sd3_3_NN Sd3_3_htAt Sd3_3_idxH Sd3_3_ori 0 Sd3_3_pool6G Sd3_3_cutHitH s
theorem Sd3_3_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 0 i = true := by omega
theorem Sd3_3_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 1 i = true := by omega
theorem Sd3_3_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 2 i = true := by omega
theorem Sd3_3_z3 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_z4 : ∀ i, 0 ≤ i → i < 1 → Sd3_3_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd3_3_Z 4) 1 0 = true)
theorem Sd3_3_z5_0 : span (Sd3_3_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_3_z5_1 : span (Sd3_3_Z 5) 4 4 = true := by decide +kernel
theorem Sd3_3_z5_2 : span (Sd3_3_Z 5) 4 8 = true := by decide +kernel
theorem Sd3_3_z5_3 : span (Sd3_3_Z 5) 1 12 = true := by decide +kernel
theorem Sd3_3_z5 : ∀ i, 0 ≤ i → i < 13 → Sd3_3_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd3_3_z5_0 i (by omega) (by omega) else span_ok Sd3_3_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd3_3_z5_2 i (by omega) (by omega) else span_ok Sd3_3_z5_3 i (by omega) (by omega)))
theorem Sd3_3_z6_0 : span (Sd3_3_Z 6) 4 0 = true := by decide +kernel
theorem Sd3_3_z6_1 : span (Sd3_3_Z 6) 4 4 = true := by decide +kernel
theorem Sd3_3_z6 : ∀ i, 0 ≤ i → i < 8 → Sd3_3_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_3_z6_0 i (by omega) (by omega) else span_ok Sd3_3_z6_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_z7 : ∀ i, 0 ≤ i → i < 1 → Sd3_3_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd3_3_Z 7) 1 0 = true)
theorem Sd3_3_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd3_3_NN s, Sd3_3_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_3_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z7 i (Nat.zero_le i) hi
def Sd3_3_RootG (s : Nat) : Bool :=
  scr dom_d3_3 Sd3_3_goalM s Sd3_3_pool6G Sd3_3_xsM || Sd3_3_cutHit s (Sd3_3_ori Sd3_3_xsM) || found Sd3_3_SS Sd3_3_NN Sd3_3_idx s (Sd3_3_ori Sd3_3_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_rootChecked : span Sd3_3_RootG 4 4 = true := by decide +kernel
theorem Sd3_3_proper_failG : ∀ zs ∈ Sd3_3_xsM.sublists, zs ≠ Sd3_3_xsM → unorientedCov Sd3_3_pairsG zs = false := by decide +kernel
theorem Sd3_3_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d3_3 Sd3_3_goalM s Sd3_3_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_3_rootChecked s hmin (by omega)
  unfold Sd3_3_RootG at hr
  rw [scr_no Sd3_3_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_3_cutHit_sound hcut (Sd3_3_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_3_SD_eq (by decide +kernel) Sd3_3_ori_ok Sd3_3_cutHitH_sound Sd3_3_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_3_ori_ok h))
theorem Sd3_3_noCircuit : Lower dom_d3_3 roots_d3_3 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd3_3_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_3_proper_failG Sd3_3_noRunFull
theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 8 := Sd3_3_noCircuit

def dom_d15_13 : Nat := (2305878194122661888 * 18446744073709551616 + 2305878194122661888)
set_option maxRecDepth 100000 in
def roots_d15_13 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_13 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (18374966859414961920, 56), ((4278255360 * 18446744073709551616 + 4278255360), 24), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d15_13 : Lower dom_d71_67 roots_d71_67 (applyMoves isoMv_d15_13 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_67
theorem low_d15_13 : Lower dom_d15_13 roots_d15_13 goalT 4 :=
  lower_iso isoMv_d15_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_13

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2305878194122661888 * 18446744073709551616 + 2305878194122661888), 53, 61)] (by decide +kernel) (by decide +kernel) low_d15_13

def dom_d23_21 : Nat := (2314850209007403008 * 18446744073709551616 + 2314850209007403008)
set_option maxRecDepth 100000 in
def roots_d23_21 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_21 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (18446462603027742720, 48), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d23_21 : Lower dom_d71_67 roots_d71_67 (applyMoves isoMv_d23_21 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_67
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

def dom_d19_17 : Nat := (2459528347070365696 * 18446744073709551616 + 2459528347070365696)
set_option maxRecDepth 100000 in
def roots_d19_17 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_17 : Lower dom_d19_17 roots_d19_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314850209007403008 * 18446744073709551616 + 2314850209007403008), 57, 61)] (by decide +kernel) (by decide +kernel) low_d23_21

def dom_d57_49 : Nat := (47850746040811520 * 18446744073709551616 + 47850746040811520)
set_option maxRecDepth 100000 in
def roots_d57_49 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

def isoMv_d57_49 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), (18446744069414584320, 32)]
theorem lowT_d57_49 : Lower dom_d71_67 roots_d71_67 (applyMoves isoMv_d57_49 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_67
theorem low_d57_49 : Lower dom_d57_49 roots_d57_49 goalT 4 :=
  lower_iso isoMv_d57_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d57_49

def dom_d25_17 : Nat := (47850746051952640 * 18446744073709551616 + 47850746051952640)
set_option maxRecDepth 100000 in
def roots_d25_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_17 : Lower dom_d25_17 roots_d25_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((47850746040811520 * 18446744073709551616 + 47850746040811520), 23, 55)] (by decide +kernel) (by decide +kernel) low_d57_49

def dom_d51_49 : Nat := (2459528346497712128 * 18446744073709551616 + 2459528346497712128)
set_option maxRecDepth 100000 in
def roots_d51_49 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_49 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), (18446744069414584320, 32)]
theorem lowT_d51_49 : Lower dom_d71_67 roots_d71_67 (applyMoves isoMv_d51_49 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_67
theorem low_d51_49 : Lower dom_d51_49 roots_d51_49 goalT 4 :=
  lower_iso isoMv_d51_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_49

def dom_d49_49 : Nat := (12297641732488560640 * 18446744073709551616 + 12297641732488560640)
set_option maxRecDepth 100000 in
def roots_d49_49 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_49 : Lower dom_d49_49 roots_d49_49 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113385990848512 * 18446744073709551616 + 9838113385990848512), 53, 55)] (by decide +kernel) (by decide +kernel) low_d51_49

def dom_d17_17 : Nat := (12297641735351828480 * 18446744073709551616 + 12297641735351828480)
set_option maxRecDepth 100000 in
def roots_d17_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_17_pairsG : List (Nat × Nat) := [(23, 55), (25, 89), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (51, 55), (51, 115), (53, 55), (53, 61), (53, 117), (57, 61), (57, 121), (59, 63), (59, 123), (81, 89), (83, 91), (83, 115), (85, 93), (85, 117), (87, 95), (87, 119), (113, 115), (113, 117), (113, 121)]
set_option maxRecDepth 100000 in
def Sd17_17_r1sG : List Nat := [23, 25, 27, 29, 29, 31, 31, 51, 51, 53, 53, 53, 57, 57, 59, 59, 81, 83, 83, 85, 85, 87, 87, 113, 113, 113]
set_option maxRecDepth 100000 in
def Sd17_17_r2sG : List Nat := [55, 89, 91, 61, 93, 63, 95, 55, 115, 55, 61, 117, 61, 121, 63, 123, 89, 91, 115, 93, 117, 95, 119, 115, 117, 121]
def Sd17_17_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd17_17_pool6G : List Nat := []
def Sd17_17_xsM : List Nat := roots_d17_17.map (· &&& dom_d17_17)
def Sd17_17_goalM : Nat := goalT &&& dom_d17_17
def Sd17_17_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd17_17_dictT : Nat → List Nat
  | 0 => [12297641735351828480, (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (12297641735351828480 * 18446744073709551616 + 0)]
  | _ => []
def Sd17_17_wireAt (i : Nat) : Nat := (Sd17_17_dictT (i / 64)).getD (i % 64) 0
def Sd17_17_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd17_17_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd17_17_stT : Nat → Nat → List (List Nat)
  | 5 => Sd17_17_stT_L5
  | 6 => Sd17_17_stT_L6
  | _ => fun _ => []
def Sd17_17_SS (s j : Nat) : List Nat := ((Sd17_17_stT s (j / 64)).getD (j % 64) []).map Sd17_17_wireAt
def Sd17_17_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_17_SS s j).map (fun w => (w, projBit Sd17_17_r1sG w, projBit Sd17_17_r2sG w))
theorem Sd17_17_SD_eq (s j : Nat) :
    Sd17_17_SD s j = (Sd17_17_SS s j).map (fun w => (w, projBit Sd17_17_r1sG w, projBit Sd17_17_r2sG w)) := rfl
def Sd17_17_htAt (s i : Nat) : Nat := hk 0 (Sd17_17_SS s i)
def Sd17_17_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd17_17_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1]
  | _ => []
def Sd17_17_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_17_btT : Nat → Nat → List Nat
  | 5 => Sd17_17_btT_L5
  | 6 => Sd17_17_btT_L6
  | _ => fun _ => []
def Sd17_17_btAt (s b : Nat) : Nat := (Sd17_17_btT s (b / 64)).getD (b % 64) 0
def Sd17_17_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_17_htAt s) (Sd17_17_NN s) h1 4 (Sd17_17_btAt s (h1 % Sd17_17_BM s))
def Sd17_17_idx (s : Nat) (zs : List Nat) : Nat := Sd17_17_idxH s (hk 0 zs)
def Sd17_17_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (3, 0), (1, 0)]
  | _ => []
def Sd17_17_CM : Nat → Nat
  | 4 => 1
  | 5 => 17
  | _ => 1
def Sd17_17_cpT_L4 : Nat → List Nat
  | 0 => [26285088374784]
  | _ => []
def Sd17_17_cpT_L5 : Nat → List Nat
  | 0 => [3580400041985, 9108357251075, 4425380659200, 14285345325059, 139043012608, 11326158602243, 7066543587330, 7447567859715, 9108192886787, 3119209185280, 6635646550017, 11584053706754, 13351789789184, 1981933092864, 1928524595202, 10911775326211, 2000578084865, 12518233014272, 13964221743104, 5110126215168, 16459515428865, 9233811177474, 1087416172545, 2434463563776, 5406644895747, 14509150044163, 1546181607424, 2222527152130, 3508346486785, 3537698684928, 3774944706563, 15278658158592]
  | _ => []
def Sd17_17_cpT : Nat → Nat → List Nat
  | 4 => Sd17_17_cpT_L4
  | 5 => Sd17_17_cpT_L5
  | _ => fun _ => []
def Sd17_17_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_17_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 6, 9, 9, 13, 14, 14, 16, 19, 21, 21, 22, 24, 26, 32]
  | _ => []
def Sd17_17_cbT : Nat → Nat → List Nat
  | 4 => Sd17_17_cbT_L4
  | 5 => Sd17_17_cbT_L5
  | _ => fun _ => []
def Sd17_17_cbAt (s b : Nat) : Nat := (Sd17_17_cbT s (b / 64)).getD (b % 64) 0
def Sd17_17_cpAt (s i : Nat) : Nat := (Sd17_17_cpT s (i / 64)).getD (i % 64) 0
def Sd17_17_cvAt (k : Nat) : Nat :=
  let e := (Sd17_17_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_17_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_17 roots_d19_17 5 s ws hint
  | 1 => checkCutEntry dom_d25_17 roots_d25_17 5 s ws hint
  | 2 => checkCutEntry dom_d21_21 roots_d21_21 5 s ws hint
  | 3 => checkCutEntry dom_d49_49 roots_d49_49 5 s ws hint
  | _ => false
def Sd17_17_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd17_17_cpAt s) (fun k => Sd17_17_checkCutByIdx s ws (Sd17_17_cvAt k)) (h1 / Sd17_17_CM s) 12
    (Sd17_17_cbAt s (h1 % Sd17_17_CM s)) (Sd17_17_cbAt s (h1 % Sd17_17_CM s + 1))
def Sd17_17_cutHit (s : Nat) (ws : List Nat) : Bool := Sd17_17_cutHitH s (hk 0 ws) ws
theorem Sd17_17_cutHitH_sound {u ys} (h : Sd17_17_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d17_17 Sd17_17_goalM u ys := by
  unfold Sd17_17_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd17_17_checkCutByIdx u ys (Sd17_17_cvAt k) = true := hk1
  unfold Sd17_17_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_49 _ hc
  · contradiction
theorem Sd17_17_cutHit_sound {u ys} (h : Sd17_17_cutHit u ys = true) : ¬ RunD dom_d17_17 Sd17_17_goalM u ys := Sd17_17_cutHitH_sound h
def Sd17_17_symsG : List (List (Nat × Nat)) := []
theorem Sd17_17_symsG_ok : Sd17_17_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_17 == dom_d17_17) && (applyMoves ms Sd17_17_goalM == Sd17_17_goalM)) = true := by decide +kernel
def Sd17_17_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd17_17_xsG : List Nat := []
def Sd17_17_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_17_symsG cz (hk 0 cz)
def Sd17_17_oriC (zs : List Nat) : List Nat := capply dom_d17_17 Sd17_17_goalM (csel (ckeys Sd17_17_xsG Sd17_17_goalM zs) Sd17_17_netG) zs
def Sd17_17_ori (zs : List Nat) : List Nat := Sd17_17_oriP (Sd17_17_oriC zs)
theorem Sd17_17_ori_ok {u ys} (h : RunD dom_d17_17 Sd17_17_goalM u ys) : RunD dom_d17_17 Sd17_17_goalM u (Sd17_17_ori ys) :=
  pickMin_runD 0 (Sd17_17_oriC ys) (capply_runD (csel (ckeys Sd17_17_xsG Sd17_17_goalM ys) Sd17_17_netG) ys h) Sd17_17_symsG (Sd17_17_oriC ys) (hk 0 (Sd17_17_oriC ys)) Sd17_17_symsG_ok (capply_runD (csel (ckeys Sd17_17_xsG Sd17_17_goalM ys) Sd17_17_netG) ys h)
def Sd17_17_Z (s : Nat) := bar dom_d17_17 Sd17_17_goalM Sd17_17_pairsG Sd17_17_r1sG Sd17_17_r2sG Sd17_17_mpG Sd17_17_SD Sd17_17_SS Sd17_17_NN Sd17_17_htAt Sd17_17_idxH Sd17_17_ori 0 Sd17_17_pool6G Sd17_17_cutHitH s
theorem Sd17_17_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 0 i = true := by omega
theorem Sd17_17_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 1 i = true := by omega
theorem Sd17_17_z2 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 2 i = true := by omega
theorem Sd17_17_z3 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 3 i = true := by omega
theorem Sd17_17_z4 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_z5 : ∀ i, 0 ≤ i → i < 2 → Sd17_17_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd17_17_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_z6 : ∀ i, 0 ≤ i → i < 1 → Sd17_17_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd17_17_Z 6) 1 0 = true)
theorem Sd17_17_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd17_17_NN s, Sd17_17_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_17_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z6 i (Nat.zero_le i) hi
def Sd17_17_RootG (s : Nat) : Bool :=
  scr dom_d17_17 Sd17_17_goalM s Sd17_17_pool6G Sd17_17_xsM || Sd17_17_cutHit s (Sd17_17_ori Sd17_17_xsM) || found Sd17_17_SS Sd17_17_NN Sd17_17_idx s (Sd17_17_ori Sd17_17_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_rootChecked : span Sd17_17_RootG 3 4 = true := by decide +kernel
theorem Sd17_17_proper_failG : ∀ zs ∈ Sd17_17_xsM.sublists, zs ≠ Sd17_17_xsM → unorientedCov Sd17_17_pairsG zs = false := by decide +kernel
theorem Sd17_17_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d17_17 Sd17_17_goalM s Sd17_17_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_17_rootChecked s hmin (by omega)
  unfold Sd17_17_RootG at hr
  rw [scr_no Sd17_17_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_17_cutHit_sound hcut (Sd17_17_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_17_SD_eq (by decide +kernel) Sd17_17_ori_ok Sd17_17_cutHitH_sound Sd17_17_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_17_ori_ok h))
theorem Sd17_17_noCircuit : Lower dom_d17_17 roots_d17_17 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd17_17_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd17_17_proper_failG Sd17_17_noRunFull
theorem low_d17_17 : Lower dom_d17_17 roots_d17_17 goalT 7 := Sd17_17_noCircuit

def dom_d35_33 : Nat := (2459565875921944576 * 18446744073709551616 + 2459565875921944576)
set_option maxRecDepth 100000 in
def roots_d35_33 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_33 : Lower dom_d35_33 roots_d35_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459528346497712128 * 18446744073709551616 + 2459528346497712128), 45, 61)] (by decide +kernel) (by decide +kernel) low_d51_49

def dom_d41_33 : Nat := (47851476185251840 * 18446744073709551616 + 47851476185251840)
set_option maxRecDepth 100000 in
def roots_d41_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d41_33 : Lower dom_d41_33 roots_d41_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((38281180948201472 * 18446744073709551616 + 38281180948201472), 53, 55)] (by decide +kernel) (by decide +kernel) low_d43_35

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd33_33_pairsG : List (Nat × Nat) := [(37, 101), (39, 55), (39, 103), (41, 105), (43, 107), (45, 61), (45, 109), (47, 63), (47, 111), (51, 55), (51, 115), (53, 55), (53, 61), (53, 117), (57, 61), (57, 121), (59, 63), (59, 123), (97, 101), (97, 105), (99, 103), (99, 107), (99, 115), (113, 115), (113, 117), (113, 121)]
set_option maxRecDepth 100000 in
def Sd33_33_r1sG : List Nat := [37, 39, 39, 41, 43, 45, 45, 47, 47, 51, 51, 53, 53, 53, 57, 57, 59, 59, 97, 97, 99, 99, 99, 113, 113, 113]
set_option maxRecDepth 100000 in
def Sd33_33_r2sG : List Nat := [101, 55, 103, 105, 107, 61, 109, 63, 111, 55, 115, 55, 61, 117, 61, 121, 63, 123, 101, 105, 103, 107, 115, 115, 117, 121]
def Sd33_33_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd33_33_pool6G : List Nat := []
def Sd33_33_xsM : List Nat := roots_d33_33.map (· &&& dom_d33_33)
def Sd33_33_goalM : Nat := goalT &&& dom_d33_33
def Sd33_33_NN : Nat → Nat
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd33_33_dictT : Nat → List Nat
  | 0 => [(9838263503687778304 * 18446744073709551616 + 9838263503687778304), (11574427651397386240 * 18446744073709551616 + 11574427651397386240), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12297641732488560640 * 18446744073709551616 + 11574251042342174720), (12297829379609722880 * 18446744073709551616 + 0), (11574427651397386240 * 18446744073709551616 + 0), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (12297829379609722880 * 18446744073709551616 + 11574427651397386240), (12295014586892943360 * 18446744073709551616 + 12249977903424471040), (723401728212336640 * 18446744073709551616 + 723401728212336640), 12297829379609722880]
  | _ => []
def Sd33_33_wireAt (i : Nat) : Nat := (Sd33_33_dictT (i / 64)).getD (i % 64) 0
def Sd33_33_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [0, 5, 2, 6, 7], [0, 1, 8, 6, 4]]
  | _ => []
def Sd33_33_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 2, 6, 4], [0, 5, 1, 2, 6, 4], [0, 1, 2, 6, 4, 7], [10, 0, 1, 2, 6, 4], [9, 0, 1, 2, 6, 4], [10, 0, 1, 2, 6]]
  | _ => []
def Sd33_33_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 6, 4]]
  | _ => []
def Sd33_33_stT : Nat → Nat → List (List Nat)
  | 4 => Sd33_33_stT_L4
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
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd33_33_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 3]
  | _ => []
def Sd33_33_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 2, 4, 5, 5, 5]
  | _ => []
def Sd33_33_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd33_33_btT : Nat → Nat → List Nat
  | 4 => Sd33_33_btT_L4
  | 5 => Sd33_33_btT_L5
  | 6 => Sd33_33_btT_L6
  | _ => fun _ => []
def Sd33_33_btAt (s b : Nat) : Nat := (Sd33_33_btT s (b / 64)).getD (b % 64) 0
def Sd33_33_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd33_33_htAt s) (Sd33_33_NN s) h1 4 (Sd33_33_btAt s (h1 % Sd33_33_BM s))
def Sd33_33_idx (s : Nat) (zs : List Nat) : Nat := Sd33_33_idxH s (hk 0 zs)
def Sd33_33_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (3, 0), (1, 0)]
  | _ => []
def Sd33_33_CM : Nat → Nat
  | 4 => 3
  | 5 => 14
  | _ => 1
def Sd33_33_cpT_L4 : Nat → List Nat
  | 0 => [72862681268226, 76567938007043, 45063313752065, 83952916955136, 25091575644160]
  | _ => []
def Sd33_33_cpT_L5 : Nat → List Nat
  | 0 => [985897238528, 6404987420673, 12223969951744, 13378540535809, 3365329829888, 6168440602627, 392694792193, 3196626468864, 13479054278658, 14559208407041, 19928523603970, 5751091888128, 7982776844288, 8788946649088, 17169711431680, 5376766181376, 7535506096130, 14238921785344, 19306242375681, 1653486190594, 5928533295106, 17495894458369, 7286871031808, 10089981804544, 4466844762113, 11765544845313, 17565610803202]
  | _ => []
def Sd33_33_cpT : Nat → Nat → List Nat
  | 4 => Sd33_33_cpT_L4
  | 5 => Sd33_33_cpT_L5
  | _ => fun _ => []
def Sd33_33_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 4, 5]
  | _ => []
def Sd33_33_cbT_L5 : Nat → List Nat
  | 0 => [0, 4, 6, 6, 7, 7, 10, 11, 15, 16, 19, 21, 22, 24, 27]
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
  | 1 => checkCutEntry dom_d35_35 roots_d35_35 5 s ws hint
  | 2 => checkCutEntry dom_d41_33 roots_d41_33 5 s ws hint
  | 3 => checkCutEntry dom_d49_49 roots_d49_49 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_49 _ hc
  · contradiction
theorem Sd33_33_cutHit_sound {u ys} (h : Sd33_33_cutHit u ys = true) : ¬ RunD dom_d33_33 Sd33_33_goalM u ys := Sd33_33_cutHitH_sound h
def Sd33_33_symsG : List (List (Nat × Nat)) := []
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_33_z4 : ∀ i, 0 ≤ i → i < 3 → Sd33_33_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd33_33_Z 4) 3 0 = true)
theorem Sd33_33_z5_0 : span (Sd33_33_Z 5) 4 0 = true := by decide +kernel
theorem Sd33_33_z5_1 : span (Sd33_33_Z 5) 2 4 = true := by decide +kernel
theorem Sd33_33_z5 : ∀ i, 0 ≤ i → i < 6 → Sd33_33_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd33_33_z5_0 i (by omega) (by omega) else span_ok Sd33_33_z5_1 i (by omega) (by omega))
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
    [((2305878194122661888 * 18446744073709551616 + 2305878194122661888), 57, 61)] (by decide +kernel) (by decide +kernel) low_d15_13

def dom_d67_65 : Nat := (2459565876494606882 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_65 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd67_65_pairsG : List (Nat × Nat) := [(69, 101), (73, 89), (73, 105), (77, 93), (77, 109), (81, 89), (85, 93), (85, 117), (97, 101), (97, 105), (113, 117), (113, 121)]
set_option maxRecDepth 100000 in
def Sd67_65_r1sG : List Nat := [69, 73, 73, 77, 77, 81, 85, 85, 97, 97, 113, 113]
set_option maxRecDepth 100000 in
def Sd67_65_r2sG : List Nat := [101, 89, 105, 93, 109, 89, 93, 117, 101, 105, 117, 121]
def Sd67_65_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd67_65_pool6G : List Nat := []
def Sd67_65_xsM : List Nat := roots_d67_65.map (· &&& dom_d67_65)
def Sd67_65_goalM : Nat := goalT &&& dom_d67_65
def Sd67_65_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd67_65_dictT : Nat → List Nat
  | 0 => [(2314885530818453536 * 18446744073709551616 + 0), (2449995581255328256 * 18446744073709551616 + 0), (2459528347070365696 * 18446744073709551616 + 0), (2459565875921944576 * 18446744073709551616 + 0)]
  | _ => []
def Sd67_65_wireAt (i : Nat) : Nat := (Sd67_65_dictT (i / 64)).getD (i % 64) 0
def Sd67_65_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd67_65_stT : Nat → Nat → List (List Nat)
  | 3 => Sd67_65_stT_L3
  | _ => fun _ => []
def Sd67_65_SS (s j : Nat) : List Nat := ((Sd67_65_stT s (j / 64)).getD (j % 64) []).map Sd67_65_wireAt
def Sd67_65_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd67_65_SS s j).map (fun w => (w, projBit Sd67_65_r1sG w, projBit Sd67_65_r2sG w))
theorem Sd67_65_SD_eq (s j : Nat) :
    Sd67_65_SD s j = (Sd67_65_SS s j).map (fun w => (w, projBit Sd67_65_r1sG w, projBit Sd67_65_r2sG w)) := rfl
def Sd67_65_htAt (s i : Nat) : Nat := hk 0 (Sd67_65_SS s i)
def Sd67_65_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd67_65_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd67_65_btT : Nat → Nat → List Nat
  | 3 => Sd67_65_btT_L3
  | _ => fun _ => []
def Sd67_65_btAt (s b : Nat) : Nat := (Sd67_65_btT s (b / 64)).getD (b % 64) 0
def Sd67_65_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd67_65_htAt s) (Sd67_65_NN s) h1 4 (Sd67_65_btAt s (h1 % Sd67_65_BM s))
def Sd67_65_idx (s : Nat) (zs : List Nat) : Nat := Sd67_65_idxH s (hk 0 zs)
def Sd67_65_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd67_65_CM : Nat → Nat
  | _ => 1
def Sd67_65_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd67_65_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd67_65_cbAt (s b : Nat) : Nat := (Sd67_65_cbT s (b / 64)).getD (b % 64) 0
def Sd67_65_cpAt (s i : Nat) : Nat := (Sd67_65_cpT s (i / 64)).getD (i % 64) 0
def Sd67_65_cvAt (k : Nat) : Nat :=
  let e := (Sd67_65_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd67_65_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd67_65_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd67_65_cpAt s) (fun k => Sd67_65_checkCutByIdx s ws (Sd67_65_cvAt k)) (h1 / Sd67_65_CM s) 12
    (Sd67_65_cbAt s (h1 % Sd67_65_CM s)) (Sd67_65_cbAt s (h1 % Sd67_65_CM s + 1))
def Sd67_65_cutHit (s : Nat) (ws : List Nat) : Bool := Sd67_65_cutHitH s (hk 0 ws) ws
theorem Sd67_65_cutHitH_sound {u ys} (h : Sd67_65_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d67_65 Sd67_65_goalM u ys := by
  unfold Sd67_65_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd67_65_checkCutByIdx u ys (Sd67_65_cvAt k) = true := hk1
  unfold Sd67_65_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd67_65_cutHit_sound {u ys} (h : Sd67_65_cutHit u ys = true) : ¬ RunD dom_d67_65 Sd67_65_goalM u ys := Sd67_65_cutHitH_sound h
def Sd67_65_symsG : List (List (Nat × Nat)) := [[((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd67_65_symsG_ok : Sd67_65_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d67_65 == dom_d67_65) && (applyMoves ms Sd67_65_goalM == Sd67_65_goalM)) = true := by decide +kernel
def Sd67_65_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd67_65_xsG : List Nat := []
def Sd67_65_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd67_65_symsG cz (hk 0 cz)
def Sd67_65_oriC (zs : List Nat) : List Nat := capply dom_d67_65 Sd67_65_goalM (csel (ckeys Sd67_65_xsG Sd67_65_goalM zs) Sd67_65_netG) zs
def Sd67_65_ori (zs : List Nat) : List Nat := Sd67_65_oriP (Sd67_65_oriC zs)
theorem Sd67_65_ori_ok {u ys} (h : RunD dom_d67_65 Sd67_65_goalM u ys) : RunD dom_d67_65 Sd67_65_goalM u (Sd67_65_ori ys) :=
  pickMin_runD 0 (Sd67_65_oriC ys) (capply_runD (csel (ckeys Sd67_65_xsG Sd67_65_goalM ys) Sd67_65_netG) ys h) Sd67_65_symsG (Sd67_65_oriC ys) (hk 0 (Sd67_65_oriC ys)) Sd67_65_symsG_ok (capply_runD (csel (ckeys Sd67_65_xsG Sd67_65_goalM ys) Sd67_65_netG) ys h)
def Sd67_65_Z (s : Nat) := bar dom_d67_65 Sd67_65_goalM Sd67_65_pairsG Sd67_65_r1sG Sd67_65_r2sG Sd67_65_mpG Sd67_65_SD Sd67_65_SS Sd67_65_NN Sd67_65_htAt Sd67_65_idxH Sd67_65_ori 0 Sd67_65_pool6G Sd67_65_cutHitH s
theorem Sd67_65_z0 : ∀ i, 0 ≤ i → i < 0 → Sd67_65_Z 0 i = true := by omega
theorem Sd67_65_z1 : ∀ i, 0 ≤ i → i < 0 → Sd67_65_Z 1 i = true := by omega
theorem Sd67_65_z2 : ∀ i, 0 ≤ i → i < 0 → Sd67_65_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd67_65_z3 : ∀ i, 0 ≤ i → i < 1 → Sd67_65_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd67_65_Z 3) 1 0 = true)
theorem Sd67_65_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd67_65_NN s, Sd67_65_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd67_65_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_65_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_65_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_65_z3 i (Nat.zero_le i) hi
def Sd67_65_RootG (s : Nat) : Bool :=
  scr dom_d67_65 Sd67_65_goalM s Sd67_65_pool6G Sd67_65_xsM || Sd67_65_cutHit s (Sd67_65_ori Sd67_65_xsM) || found Sd67_65_SS Sd67_65_NN Sd67_65_idx s (Sd67_65_ori Sd67_65_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd67_65_rootChecked : span Sd67_65_RootG 1 3 = true := by decide +kernel
theorem Sd67_65_proper_failG : ∀ zs ∈ Sd67_65_xsM.sublists, zs ≠ Sd67_65_xsM → unorientedCov Sd67_65_pairsG zs = false := by decide +kernel
theorem Sd67_65_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d67_65 Sd67_65_goalM s Sd67_65_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd67_65_rootChecked s hmin (by omega)
  unfold Sd67_65_RootG at hr
  rw [scr_no Sd67_65_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd67_65_cutHit_sound hcut (Sd67_65_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd67_65_SD_eq (by decide +kernel) Sd67_65_ori_ok Sd67_65_cutHitH_sound Sd67_65_checked s hs _ hf.1 (Run.perm hf.2 (Sd67_65_ori_ok h))
theorem Sd67_65_noCircuit : Lower dom_d67_65 roots_d67_65 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd67_65_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd67_65_proper_failG Sd67_65_noRunFull
theorem low_d67_65 : Lower dom_d67_65 roots_d67_65 goalT 4 := Sd67_65_noCircuit

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_1_pairsG : List (Nat × Nat) := [(25, 89), (29, 61), (29, 93), (37, 101), (41, 105), (45, 61), (45, 109), (53, 61), (53, 117), (57, 61), (57, 121), (69, 101), (73, 89), (73, 105), (77, 93), (77, 109), (81, 89), (85, 93), (85, 117), (97, 101), (97, 105), (113, 117), (113, 121)]
set_option maxRecDepth 100000 in
def Sd3_1_r1sG : List Nat := [25, 29, 29, 37, 41, 45, 45, 53, 53, 57, 57, 69, 73, 73, 77, 77, 81, 85, 85, 97, 97, 113, 113]
set_option maxRecDepth 100000 in
def Sd3_1_r2sG : List Nat := [89, 61, 93, 101, 105, 61, 109, 61, 117, 61, 121, 101, 89, 105, 93, 109, 89, 93, 117, 101, 105, 117, 121]
def Sd3_1_mpG : Nat := 2 ^ 23 - 1
set_option maxRecDepth 100000 in
def Sd3_1_pool6G : List Nat := []
def Sd3_1_xsM : List Nat := roots_d3_1.map (· &&& dom_d3_1)
def Sd3_1_goalM : Nat := goalT &&& dom_d3_1
def Sd3_1_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def Sd3_1_dictT : Nat → List Nat
  | 0 => [2459565876494606882, (2314885530818453536 * 18446744073709551616 + 2314885530818453536), (2449995581255328256 * 18446744073709551616 + 2449995581255328256), (2459528347070365696 * 18446744073709551616 + 2459528347070365696), (2459565875921944576 * 18446744073709551616 + 2459565875921944576), (2459565876494606882 * 18446744073709551616 + 0)]
  | _ => []
def Sd3_1_wireAt (i : Nat) : Nat := (Sd3_1_dictT (i / 64)).getD (i % 64) 0
def Sd3_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd3_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd3_1_stT : Nat → Nat → List (List Nat)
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
  | 5 => 2
  | 6 => 2
  | _ => 1
def Sd3_1_btT_L5 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_1_btT : Nat → Nat → List Nat
  | 5 => Sd3_1_btT_L5
  | 6 => Sd3_1_btT_L6
  | _ => fun _ => []
def Sd3_1_btAt (s b : Nat) : Nat := (Sd3_1_btT s (b / 64)).getD (b % 64) 0
def Sd3_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_1_htAt s) (Sd3_1_NN s) h1 4 (Sd3_1_btAt s (h1 % Sd3_1_BM s))
def Sd3_1_idx (s : Nat) (zs : List Nat) : Nat := Sd3_1_idxH s (hk 0 zs)
def Sd3_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]
  | _ => []
def Sd3_1_CM : Nat → Nat
  | 4 => 1
  | 5 => 10
  | _ => 1
def Sd3_1_cpT_L4 : Nat → List Nat
  | 0 => [241511885373440]
  | _ => []
def Sd3_1_cpT_L5 : Nat → List Nat
  | 0 => [834109243394, 2739310231552, 4767090868224, 17046444638212, 19824851288064, 11583420825603, 14191230976, 2323299500033, 19889958092800, 24151188504576, 10026196533248, 23424377159682, 20966608207873, 817154293761, 11381036613634, 4295740751874, 6575393406976, 7569095786499, 10442957324290]
  | _ => []
def Sd3_1_cpT : Nat → Nat → List Nat
  | 4 => Sd3_1_cpT_L4
  | 5 => Sd3_1_cpT_L5
  | _ => fun _ => []
def Sd3_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd3_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 5, 5, 6, 8, 10, 12, 13, 15, 19]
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
  | 0 => checkCutEntry dom_d7_5 roots_d7_5 5 s ws hint
  | 1 => checkCutEntry dom_d19_17 roots_d19_17 5 s ws hint
  | 2 => checkCutEntry dom_d35_33 roots_d35_33 5 s ws hint
  | 3 => checkCutEntry dom_d11_9 roots_d11_9 5 s ws hint
  | 4 => checkCutEntry dom_d67_65 roots_d67_65 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_65 _ hc
  · contradiction
theorem Sd3_1_cutHit_sound {u ys} (h : Sd3_1_cutHit u ys = true) : ¬ RunD dom_d3_1 Sd3_1_goalM u ys := Sd3_1_cutHitH_sound h
def Sd3_1_symsG : List (List (Nat × Nat)) := [[((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd3_1_symsG_ok : Sd3_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_1 == dom_d3_1) && (applyMoves ms Sd3_1_goalM == Sd3_1_goalM)) = true := by decide +kernel
def Sd3_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd3_1_xsG : List Nat := []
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
theorem Sd3_1_z4 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_z5 : ∀ i, 0 ≤ i → i < 1 → Sd3_1_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd3_1_Z 5) 1 0 = true)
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

def dom_d69_65 : Nat := (723401728380766730 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_65 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_65 : Lower dom_d69_65 roots_d69_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578721382704613384 * 18446744073709551616 + 0), 113, 115)] (by decide +kernel) (by decide +kernel) low_d71_67

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(23, 55), (25, 89), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (37, 101), (39, 55), (39, 103), (41, 105), (43, 107), (45, 61), (45, 109), (47, 63), (47, 111), (51, 55), (51, 115), (53, 55), (53, 61), (53, 117), (57, 61), (57, 121), (59, 63), (59, 123), (69, 101), (71, 103), (73, 89), (73, 105), (75, 91), (75, 107), (77, 93), (77, 109), (79, 95), (79, 111), (81, 89), (83, 91), (83, 115), (85, 93), (85, 117), (87, 95), (87, 119), (97, 101), (97, 105), (99, 103), (99, 107), (99, 115), (113, 115), (113, 117), (113, 121)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [23, 25, 27, 29, 29, 31, 31, 37, 39, 39, 41, 43, 45, 45, 47, 47, 51, 51, 53, 53, 53, 57, 57, 59, 59, 69, 71, 73, 73, 75, 75, 77, 77, 79, 79, 81, 83, 83, 85, 85, 87, 87, 97, 97, 99, 99, 99, 113, 113, 113]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [55, 89, 91, 61, 93, 63, 95, 101, 55, 103, 105, 107, 61, 109, 63, 111, 55, 115, 55, 61, 117, 61, 121, 63, 123, 101, 103, 89, 105, 91, 107, 93, 109, 95, 111, 89, 91, 115, 93, 117, 95, 119, 101, 105, 103, 107, 115, 115, 117, 121]
def Sd1_1_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 10
  | 6 => 54
  | 7 => 90
  | 8 => 21
  | 9 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12288071586132525056 * 18446744073709551616 + 0), (12297829379609722880 * 18446744073709551616 + 12288071583280398336), (12288071586132525056 * 18446744073709551616 + 12288071586132525056), (12297829382473034410 * 18446744073709551616 + 0), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 12288071586132525056), (11574427654092267680 * 18446744073709551616 + 11565243845771788288), 12297829382473034410, (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12288258503118203392 * 18446744073709551616 + 12288258503118203392), (9757796340509354 * 18446744073709551616 + 9757796340509354), (2863267840 * 18446744073709551616 + 12297641735351828480), (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (12153140203514494976 * 18446744073709551616 + 9838113385990848512), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (187647121205930 * 18446744073709551616 + 187647121205930), (9838263505978427528 * 18446744073709551616 + 9838263505978427528), (11574427651397386240 * 18446744073709551616 + 11574427651397386240), (12297641735351828480 * 18446744073709551616 + 0), (12297829379609722880 * 18446744073709551616 + 0), (47851476196393130 * 18446744073709551616 + 47851476196393130), (723401728380766730 * 18446744073709551616 + 723401728380766730), (2863311530 * 18446744073709551616 + 2863311530), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (9838263503687778304 * 18446744073709551616 + 9838263503687778304), (12297641732488560640 * 18446744073709551616 + 0), (723401731075648170 * 18446744073709551616 + 723401731075648170), (2863311530 * 18446744073709551616 + 47851479048563370), (187647121205930 * 18446744073709551616 + 48038393173158570), (12297829382461893120 * 18446744073709551616 + 12249977906276641280), (38281180957114504 * 18446744073709551616 + 38281180957114504), (2863311530 * 18446744073709551616 + 12297829382473034410), (12295003594639319200 * 18446744073709551616 + 12249790989299875840), (187647121162240 * 18446744073709551616 + 12297829379609722880), (12249790989299875840 * 18446744073709551616 + 12297829382473034410), (187649984473770 * 18446744073709551616 + 12297829382473034410), (12288259087224842752 * 18446744073709551616 + 12288259087224842752), (12249977903424471040 * 18446744073709551616 + 12297829382473034410), (187647121205930 * 18446744073709551616 + 12297829382473034410), (12295014589587824800 * 18446744073709551616 + 12249977903424471040), (12153140206344118432 * 18446744073709551616 + 9838113388281462784), (12297829379609722880 * 18446744073709551616 + 12249977903424471040), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (11574427654092267680 * 18446744073709551616 + 0), (12297829382473034410 * 18446744073709551616 + 12249977906276641280), (12249977906276641280 * 18446744073709551616 + 0), (12295014589745113600 * 18446744073709551616 + 12295014589745113600), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (12249977906276641280 * 18446744073709551616 + 12297829382473034410), (12297828652328593920 * 18446744073709551616 + 12249977906276641280), (12297641735351828480 * 18446744073709551616 + 12249790989299875840), (11529390970613309440 * 18446744073709551616 + 11529390970613309440)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd1_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 3, 5], [0, 1, 2, 6, 7], [8, 1, 4, 6, 5]]
  | _ => []
def Sd1_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 10, 11, 6], [0, 1, 4, 6, 5, 7], [12, 0, 1, 6, 5], [13, 14, 0, 1, 6, 5], [9, 0, 1, 4, 6, 5], [0, 1, 2, 4, 6, 5], [0, 15, 1, 16, 6, 5], [9, 0, 10, 11, 6, 5], [9, 0, 1, 4, 6], [12, 0, 1, 4, 6, 5]]
  | _ => []
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[9, 17, 18, 19, 1, 6], [18, 19, 1, 20, 16, 21], [9, 17, 22, 18, 0, 6], [9, 22, 23, 18, 16, 6], [9, 14, 0, 10, 1, 6], [9, 24, 14, 0, 1, 16], [18, 0, 1, 25, 20, 21, 5], [9, 17, 26, 0, 1, 6], [18, 19, 1, 27, 16, 21, 5], [9, 23, 26, 1, 16, 6], [17, 18, 19, 1, 21, 5], [17, 28, 18, 1, 6, 5], [29, 18, 0, 1, 16, 6, 5], [9, 22, 18, 19, 16, 6], [9, 14, 0, 10, 1, 6, 5], [9, 23, 14, 1, 16, 6], [24, 17, 23, 18, 1, 5], [30, 18, 0, 1, 16, 6, 5], [9, 22, 26, 0, 16, 6], [22, 18, 19, 16, 21, 5], [22, 28, 18, 16, 6, 5], [18, 19, 1, 16, 21, 31, 5], [0, 1, 4, 6, 5], [9, 0, 1, 11, 16, 6], [9, 32, 22, 0, 16, 6], [33, 18, 19, 1, 16, 21, 5], [9, 22, 14, 0, 16, 6], [18, 0, 1, 34, 16, 6, 5], [9, 14, 19, 1, 16, 6], [33, 14, 0, 1, 16, 6, 5], [35, 18, 0, 1, 16, 6, 5], [33, 18, 19, 1, 16, 5], [24, 22, 23, 18, 16, 5], [18, 0, 36, 1, 16, 6, 5], [9, 24, 17, 18, 0, 1], [13, 18, 0, 1, 16, 6, 5], [37, 18, 0, 1, 16, 6, 5], [14, 19, 1, 16, 21, 5], [28, 14, 1, 16, 6, 5], [9, 24, 23, 18, 1, 16], [9, 0, 1, 38, 16, 6], [18, 0, 39, 1, 16, 6, 5], [9, 0, 1, 11, 16, 6, 5], [17, 22, 23, 18, 6, 5], [0, 10, 11, 6, 5], [40, 18, 19, 1, 16, 6, 5], [9, 17, 23, 18, 1, 6], [24, 23, 14, 1, 16, 5], [18, 0, 1, 41, 16, 6, 5], [18, 0, 1, 25, 20, 21], [40, 26, 0, 1, 16, 6, 5], [9, 24, 22, 18, 0, 16], [9, 0, 1, 38, 16, 6, 5], [0, 42, 1, 16, 6, 5]]
  | _ => []
def Sd1_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[18, 0, 1, 16, 43, 6, 5], [18, 19, 1, 16, 21, 5], [18, 0, 1, 20, 16, 21, 6, 5], [22, 23, 18, 16, 6, 5], [0, 1, 38, 16, 6, 5], [9, 18, 0, 44, 1, 16, 6], [18, 0, 1, 27, 20, 16, 6, 5], [9, 22, 18, 0, 16, 6, 5], [18, 45, 0, 1, 25, 16, 6, 5], [24, 18, 0, 1, 20, 16, 5], [40, 18, 0, 1, 16, 6, 5], [17, 18, 45, 0, 1, 6, 5], [23, 18, 1, 16, 21, 6, 5], [18, 0, 1, 25, 16, 21, 5], [22, 18, 19, 16, 6, 5], [22, 18, 19, 0, 16, 6, 5], [24, 23, 18, 1, 16, 5], [9, 22, 18, 0, 1, 16, 6], [18, 45, 0, 44, 1, 16, 6, 5], [9, 24, 18, 0, 1, 16, 5], [22, 14, 0, 16, 6, 5], [17, 18, 0, 1, 6, 5, 46], [14, 0, 10, 1, 6, 5], [9, 18, 0, 10, 1, 16, 6], [18, 0, 1, 27, 16, 6, 5], [14, 0, 1, 16, 21, 6, 5], [23, 18, 1, 20, 16, 6, 5], [33, 18, 0, 1, 16, 21, 6, 5], [24, 14, 0, 1, 16, 5], [9, 18, 0, 47, 1, 16, 6], [22, 26, 0, 16, 6, 5], [18, 19, 1, 48, 16, 6, 5], [17, 22, 18, 0, 6, 5], [18, 19, 1, 20, 16, 6, 5], [18, 0, 1, 20, 16, 21, 6], [22, 18, 49, 0, 16, 6, 5], [9, 22, 18, 0, 16, 6], [17, 18, 0, 1, 21, 6, 5], [18, 45, 0, 10, 1, 16, 6, 5], [24, 17, 18, 0, 1, 5], [26, 0, 1, 20, 16, 6, 5], [9, 18, 0, 1, 16, 21, 6], [14, 19, 0, 1, 16, 6, 5], [23, 14, 1, 16, 6, 5], [24, 18, 49, 0, 1, 16, 5], [9, 24, 18, 0, 1, 16], [22, 18, 45, 0, 16, 6, 5], [9, 14, 0, 1, 16, 6, 5], [23, 26, 1, 16, 6, 5], [9, 18, 0, 1, 20, 16, 6], [9, 26, 0, 1, 16, 6, 5], [14, 19, 1, 16, 6, 5], [24, 18, 45, 0, 1, 16, 5], [23, 18, 1, 25, 16, 6, 5], [9, 18, 0, 1, 25, 16, 6, 5], [18, 0, 1, 25, 20, 6, 5], [17, 18, 19, 0, 1, 6, 5], [33, 18, 0, 1, 16, 6, 5], [17, 23, 18, 1, 6, 5], [9, 17, 18, 0, 1, 6, 5], [24, 18, 0, 1, 16, 5, 46], [9, 23, 18, 1, 16, 6], [23, 18, 44, 1, 16, 6, 5], [17, 18, 19, 1, 6, 5]]
  | 1 => [[9, 18, 0, 1, 50, 16, 6], [9, 18, 0, 44, 1, 16, 6, 5], [9, 14, 0, 1, 16, 6], [9, 18, 19, 1, 16, 6], [32, 22, 0, 16, 6, 5], [0, 1, 11, 16, 6, 5], [17, 26, 0, 1, 6, 5], [40, 18, 0, 1, 20, 16, 6, 5], [9, 18, 0, 1, 25, 16, 6], [18, 0, 1, 16, 21, 6, 31, 5], [9, 26, 0, 1, 16, 6], [18, 0, 1, 27, 16, 21, 6, 5], [22, 18, 0, 16, 21, 6, 5], [9, 22, 18, 0, 1, 16, 6, 5], [28, 18, 1, 16, 6, 5], [14, 45, 0, 1, 16, 6, 5], [23, 18, 47, 1, 16, 6, 5], [24, 22, 18, 0, 16, 5], [18, 0, 47, 16, 6, 46], [26, 45, 0, 1, 16, 6, 5], [23, 18, 10, 1, 16, 6, 5], [22, 18, 0, 20, 16, 6, 5], [9, 18, 0, 10, 1, 16, 6, 5], [18, 0, 1, 20, 16, 51, 6, 5], [9, 17, 18, 0, 1, 6], [18, 0, 1, 52, 16, 6, 5]]
  | _ => []
def Sd1_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[18, 0, 1, 25, 16, 6, 5], [18, 0, 1, 16, 21, 6, 5], [18, 0, 1, 20, 16, 6, 5], [18, 49, 0, 1, 16, 6, 5], [18, 0, 44, 1, 16, 6, 5], [14, 0, 1, 16, 6, 5], [24, 18, 0, 1, 16, 5], [22, 18, 0, 1, 16, 6, 5], [18, 53, 0, 1, 16, 6, 5], [18, 45, 0, 1, 16, 6, 5], [26, 0, 1, 16, 6, 5], [22, 18, 0, 16, 6, 5], [23, 18, 1, 16, 6, 5], [17, 18, 0, 1, 6, 5], [18, 19, 1, 16, 6, 5], [18, 0, 47, 1, 16, 6, 5], [9, 18, 0, 1, 16, 6], [18, 0, 10, 1, 16, 6, 5], [18, 19, 0, 1, 16, 6, 5], [18, 0, 1, 16, 6, 5, 46], [9, 18, 0, 1, 16, 6, 5]]
  | _ => []
def Sd1_1_stT_L9 : Nat → List (List Nat)
  | 0 => [[18, 0, 1, 16, 6, 5]]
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
  | 3 => 2
  | 4 => 5
  | 5 => 16
  | 6 => 82
  | 7 => 136
  | 8 => 32
  | 9 => 2
  | _ => 1
def Sd1_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_1_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 3]
  | _ => []
def Sd1_1_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3, 4, 4, 5, 6, 6, 6, 8, 8, 9, 9, 10]
  | _ => []
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 2, 3, 3, 4, 6, 6, 7, 9, 9, 10, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 15, 15, 16, 17, 18, 19, 19, 19, 21, 21, 22, 22, 24, 24, 24, 26, 27, 29, 29, 31, 31, 31, 31, 33, 33, 34, 34, 35, 37, 40, 40, 40, 40, 42, 43, 43, 43]
  | 1 => [44, 44, 44, 45, 46, 46, 47, 50, 50, 51, 52, 52, 52, 52, 53, 54, 54, 54]
  | _ => []
def Sd1_1_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 3, 4, 4, 8, 9, 9, 10, 10, 11, 13, 15, 15, 15, 15, 15, 18, 18, 20, 20, 20, 21, 22, 23, 23, 24, 24, 25, 25, 26, 26, 26, 26, 26, 26, 29, 29, 30, 30, 30, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 38, 38, 38, 38, 38, 39, 40, 41, 42, 42]
  | 1 => [42, 43, 43, 44, 47, 48, 49, 50, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 53, 54, 54, 56, 57, 58, 59, 59, 60, 60, 60, 60, 61, 61, 63, 64, 66, 67, 67, 67, 67, 67, 67, 68, 69, 70, 70, 70, 72, 72, 72, 72, 72, 73, 74, 74, 75, 76, 76, 76, 76, 76, 77, 77, 78, 79]
  | 2 => [79, 81, 82, 83, 84, 86, 86, 88]
  | _ => []
def Sd1_1_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 3, 5, 5, 5, 6, 8, 9, 12, 12, 14, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 18, 19, 19, 19, 19]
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
  | 0 => [(621072896, 0), (625738242, 0), (6, 0), (540932, 0), (306725376, 0), (653192332033, 0), (889721347, 0), (1124860416, 0), (11, 0), (1347437058, 0), (2, 0), (315648, 0), (524554, 0), (5, 0), (382789501697, 0), (1097987, 0), (524549, 0), (73984, 0), (0, 0), (299264, 0), (7, 0), (3, 0), (1124876802, 0), (9, 0), (1097986, 0), (10, 0), (1162347009, 0), (524551, 0), (524545, 0), (1152159318784, 0), (786688, 0), (657936122627, 0), (839401989, 0), (1152159351552, 0), (819461, 0), (540928, 0), (554172929, 0), (540929, 0), (839647747, 0), (357040641, 0), (786691, 0), (786692, 0), (57601, 0), (1090527744, 0), (1048832, 0), (1069312, 0), (73987, 0), (73988, 0), (528643, 0), (24833, 0), (73986, 0), (805347840, 0), (1393578496, 0), (805380608, 0), (540933, 0), (524550, 0), (93061632, 0), (1095778817, 0), (625738243, 0), (58794496, 0), (41216, 0), (8, 0), (57600, 0), (357302785, 0)]
  | 1 => [(528642, 0), (1048836, 0), (803074, 0), (25240064, 0), (57604, 0), (786689, 0), (24832, 0), (12, 0), (8430080, 0), (24834, 0), (24836, 0), (806404608, 0), (786690, 0), (41217, 0), (24835, 0), (42000896, 0), (524544, 0), (852226, 0), (8448, 0), (93372928, 0), (1097984, 0), (357302784, 0), (1124893184, 0), (25207296, 0), (786698, 0), (1095778816, 0), (803073, 0), (8446464, 0), (1085699, 0), (1065216, 0), (356590080, 0), (1112572418, 0), (1, 0), (545027, 0), (8413696, 0), (93356544, 0), (4, 0), (57603, 0), (1085698, 0), (1108083200, 0), (1065218, 0), (73985, 0), (57602, 0), (1376801280, 0), (8452, 0), (41218, 0), (1065219, 0), (41219, 0), (42017280, 0), (819456, 0), (41220, 0), (1108115968, 0), (805331456, 0), (8462848, 0), (25223680, 0), (1091588608, 0), (1090593280, 0), (1158447616, 0), (1081604, 0), (1081600, 0), (1112572419, 0), (1097988, 0), (1125155328, 0), (819457, 0)]
  | 2 => [(803072, 0), (806388224, 0), (1097985, 0), (262400, 0), (1081601, 0), (540931, 0), (1069313, 0), (819458, 0), (1065217, 0), (1081602, 0), (540930, 0), (803075, 0), (819459, 0), (1081603, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 4 => 5
  | 5 => 56
  | 6 => 364
  | 7 => 484
  | 8 => 14
  | _ => 1
def Sd1_1_cpT_L4 : Nat → List Nat
  | 0 => [20447877857282, 24941081329666, 44805070454789, 20275273596929, 41502630150148, 3579265286144, 4344521031681, 22608592961539, 45312792788998]
  | _ => []
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [1814139830295, 1857583185922, 4200505081861, 974863663117, 3032817139739, 4197369053202, 470745350157, 1458543001614, 2641575542798, 4342513139743, 4399664594946, 641627127823, 3790735736852, 3029625733122, 3402324574224, 1547602624532, 2206583816219, 3346395562015, 3713549402143, 4362699997189, 4454074613783, 979296911373, 3073444347926, 3454463967255, 443077427212, 2145663189018, 4673141276678, 419317547014, 3581821911071, 3796019445787, 4983645863959, 977009901580, 4499871170573, 2611910017027, 3472163078169, 4898557722626, 370103418885, 974913536013, 2048527826966, 4934652264450, 74566402056, 1727478235157, 2166795796503, 3352576131093, 4986719698950, 617300033550, 4471877009410, 1773591789589, 1945821773848, 2135853826070, 3908812210178, 1286133645314, 1122320711699, 4803144450080, 832461799434, 989619027973, 665818169360, 2447429664785, 2731947720726, 3713302986765, 1297651597315, 2990638366749, 868445323281, 1855394283530]
  | 1 => [2342018416661, 276409942026, 4904606040082, 555038408710, 706493874181, 2257624170501, 3633838293016, 4823081091093, 3091669516288, 3121970282514, 3892528939041, 8461484039, 1028553179142, 3116414926875, 3913328689158, 2329611665410, 3756118114318, 2198145859611, 3825184342018, 1745954471958, 956498378758, 3402421305360, 3543410802698, 1056215793682, 3252898627614, 3279957131266, 3928862687259, 1964426461194, 3325899243530, 4753243570201, 3378938052640, 4756739063814, 195807150086, 410004684806, 4976616996899, 4280828624930, 1999430811673, 2237754441756, 2799388196889, 4791662739459, 2722375794702, 2813750411287, 3941053104155, 229489573897, 293331468290, 422306643979, 3729756782600]
  | _ => []
def Sd1_1_cpT_L6_g0 : Nat → List Nat
  | 0 => [239216427033, 492720750612, 90338361382, 495671246940, 515161325603, 535415422997, 28027191341, 599140466746, 1400897564, 185487327272, 368263364610, 132166582274, 132539482187, 239428698211, 439228563464, 330549428245, 282499285096, 155785166860, 128713031753, 439226269703, 96152059906, 352324681745, 454677233753, 72743518271, 162494742546, 554897965058, 246247784459, 266786963481, 490263019544, 502730915860, 411587379210, 623388328006, 126774476852, 159852331033, 704519995470, 737473462297, 190699077718, 339208110143, 735752355900, 58990919710, 418826223654, 579548020812, 664144445486, 769730543655, 49948590131, 357515591705, 436618133532, 488658108423, 543279480847, 682169532505, 56348508185, 689365516290, 83376865346, 150810001459, 158798446595, 680064450585, 314869219375, 317381935206, 425751281719, 292171612175, 101195055152, 575893995530, 12926910505, 348947415065]
  | 1 => [494112735251, 503811080258, 304421666888, 702362025997, 176406659156, 212451852380, 601605799961, 704113934393, 142373879833, 213878112311, 413197598740, 654954987543, 338571952138, 378181451778, 587923324953, 82022105096, 245443592217, 665729106028, 113097703436, 399596060760, 424184250404, 6788087846, 268965773335, 421184077832, 589416300580, 47938863154, 92796223556, 521668198408, 694941515810, 283732607001, 581838372872, 286460215316, 9593880588, 452507074610, 655398273100, 340653113453, 699915370499, 215831740505, 236459130977, 424875786356, 761074024512, 123512881159, 145644388428, 442112147575, 582485409804, 628426997783, 707145629774, 412281012247, 474640744471, 640117112857, 766819696653, 635877326965, 707126362186, 327187759119, 365978386487, 523056054384, 277279211594, 741252857902, 62944444475, 520137212015, 54569598996, 603949760530, 1698889730, 131815964682]
  | 2 => [128545194031, 205185286233, 380509487114, 704264536089, 98848407592, 149119500358, 758170517517, 180437975079, 459334025290, 51004440593, 765542334486, 112931831881, 85713682455, 356908597358, 499373441037, 728118853640, 413804331099, 440870764565, 491403608130, 436374929458, 619558076429, 625175822364, 703785598978, 300983058511, 446902566951, 32449298451, 164423532554, 715379572864, 633191333953, 229959270421, 450453307407, 479405080684, 668490006546, 514314534969, 584464007176, 755164774446, 118238085136, 482137079833, 60913352761, 296948203590, 584464531458, 584908210238, 653906870274, 309473116185, 635203092606, 208889511959, 240148676616, 304406134797, 436080214034, 330379886696, 123732004, 450035777544, 481404387368, 514357854248, 568138399767, 35309944834, 20174602283, 284691529830, 494173028362, 234542202908, 368514957353, 520796962857, 734749327408, 518902841379]
  | 3 => [595245334545, 245688828005, 708706304023, 664807931926, 78687174721, 153775177805, 521097969687, 100368580679, 233298591754, 528878534720, 385939406954, 390669205570, 632438718523, 125430136840, 699344945182, 419050356825, 459560779883, 356742725693, 241365942275, 705174634545, 28575268891, 556780945429, 252140060675, 458899521632, 203312332888, 153310068761, 388726259825, 563323535373, 744671150097, 345521324045, 739493871676, 546036711449, 227196272736, 401150902327, 548217028624, 257420951652, 610564702229, 492459458577, 574190780477, 581492604938, 325674336348, 368441557038, 693846671471, 109393346573, 304935665734, 485230837865, 527168700520, 625171562562, 278114336771, 443713257496, 658726256725, 122373210137, 663094362137, 37629198383, 243073744957, 478353096773, 475570569236, 25324093468, 31654281262, 120167465034, 388955635724, 201431842870, 521667739714, 33339605032]
  | 4 => [115265503278, 350091935760, 451035922488, 695427727410, 368605397000, 439750885483, 640578748508, 388565041228, 503697768472, 139602493460, 768892469347, 225932541965, 59150172170, 78600470592, 113886232616, 485466636309, 268070944870, 366751449184, 595404521496, 21972582428, 35458318359, 395507662958, 353328627788, 363131306047, 466125389902, 642318860335, 90315685955, 241721409614, 297490251796, 539239055376, 392241610852, 491910463539, 65816035331, 244605452373, 298446684181, 631165812749, 452685725778, 473357484045, 736270352401, 346203357197, 119188815890, 293925093393, 548746559558, 550916063327, 580236869653, 770979594301, 514545352714, 687524151311, 50027102260, 115626475533, 45618298893, 68335370301, 292813733984, 369786683481, 456454570004, 328354299991, 345528991757, 349181902876, 436416282639, 632766529582, 107182424066, 385744175216, 419880763477, 15698886663]
  | 5 => [140767264802, 334849703977, 391109869578, 251185266690, 353968324628, 644784980050, 79829598274, 598433792040, 766555783297, 235528192002, 203929354242, 231345881129, 726677454914, 71852097598, 662129541147, 103525253130, 540916842620, 719121088640, 419933519908, 511881838594, 621602996303, 736604061768, 265783476293, 324603215972, 451952312420, 260414767117, 573723246594, 703502417941, 23028432898, 58104479800, 308215349298, 461314392127, 686989115455, 151803527189, 163671179343, 420984455170, 636052504676, 80314892336, 165018140738, 189526507530, 348448489513, 100633018440, 165657182216, 702027137113, 413310648429, 417636810768, 541605888101, 659809960003, 669347676167, 696496619602, 746591813670, 220183527518, 693854011442, 723016024066, 300420628546, 633702383619, 758356246604, 62289674253, 597763817507, 634246594567, 681602252807, 201446719542, 593503584345, 413619060851]
  | 6 => [635147386888, 79813148718, 595348815897, 666893877288, 249685737495, 502825353217, 56518836279, 402290769922, 55927898113, 267964645389, 411882029170, 437736964214, 470825762855, 203438424088, 245097234450, 160497532929, 646933512205, 638227841032, 631296426008, 758294970388, 6025117733, 74477731858, 266988159010, 185589366857, 432088678517, 755627196436, 266839326722, 392467775601, 652872974463, 65435402300, 365293862937, 539253932048, 564061143106, 564385284109, 280549851183, 298351984745, 514883518504, 527792603151, 680815427597, 672736083993, 191063523330, 339820740705, 514672230407, 176029827136, 326608551980, 594530140269, 95703793733, 315933458539, 45928677424, 78882144304, 172822298706, 198719504414, 526165934105, 544231522405, 592666755161, 603063320588, 229364924418, 495022571545, 290511519780, 382442733679, 576346718236, 210015682651, 290529083441, 466619269133]
  | 7 => [226616148045, 686763212815, 743337689135, 499559497740, 425226076185, 409803292712, 493496631319, 224079577101, 126027366425, 354658091097, 518708527227, 88624791569, 381469655042, 365353304065, 104547024946, 661638545410, 331607310419, 22523543577, 34463154188, 50717458486, 130157510722, 627225591842, 244631666788, 20342702082, 408694358073, 525331267648, 38197133325, 104926740498, 18743492650, 51730579466, 154721452110, 172100812881, 280047845416, 352178798605, 521268166668, 747610505264, 439484678226, 658907398191, 55455907853, 634030522378, 157434249218, 509039411296, 603744501812, 19386466306, 736445071448, 322684977172, 426790944872, 470426648578, 614369329188, 730844889184, 251197063233, 610519810112, 667334017034, 77087965186, 99223339078, 273004691529, 568952750093, 163622355008, 7695106061, 312318033927, 447018565726, 124495855679, 508219162652, 739587653652]
  | _ => []
def Sd1_1_cpT_L6_g1 : Nat → List Nat
  | 0 => [551136002098, 745922297920, 69160861704, 191042420823, 617855057968, 99809165319, 224530595935, 8969846823, 634369212438, 676097753184, 738360557580, 236860407810, 353980776468, 465940119567, 531883622492, 516783800360, 630761848957, 646948388877, 710372360230, 75593613374, 79934980137, 182935748633, 335998812202, 360230486082, 348357918808, 615190888548, 647942438936, 214832250895, 278582788117, 359933083661, 568977129480, 94813552668, 215762534493, 515673227277, 568977653785, 226716286989, 715330945032, 749461372969, 153623134266, 186576601096, 281312952362, 466975981657, 25288310828, 366415904781, 765079060526, 589275136008, 760235491369, 537050808340, 765931094071, 141232898063, 651674058762, 704105807948, 206243364954, 262912081974, 698037698561, 726844637296, 50083201077, 690009669657, 466634145805, 37506777103, 477108633603, 412254666754, 268700418150, 685095649299]
  | 1 => [201827221532, 733454467085, 377093488658, 61600235578, 243521552450, 6262358043, 162958082096, 169982689282, 516397989909, 291201744944, 760594694165, 12701466659, 173888897082, 288121815091, 758356902006, 491502043258, 504771641423, 153638731816, 338624446533, 669303439367, 5186584594, 259810197524, 700569616508, 740164829209, 710786875481, 214308880401, 237386924130, 383928369198, 28644999183, 179775733819, 591525380104, 383383240805, 469315747860, 678359793775, 156888662040, 421223727150, 454643417183, 504781406243, 228130488333, 437174534152, 631901323285, 80202432533, 659105710093, 491445944331, 718955020332, 725549514765, 108338872330, 114146017327, 573911466024, 644248436776, 11026694184, 99778625582, 132732092441, 334605058102, 565168767058, 656065560668, 158996758556, 461675233293, 530635620443, 772492099608, 535354802226, 674990719003, 324228808732, 373078163522]
  | 2 => [619577475125, 372100562984, 445638115397, 152114823186, 548635934794, 46114734129, 490958356601, 680520384534, 553713729590, 176013967443, 434727878697, 406381658178, 631469178982, 363239505932, 415301657, 714838900782, 636763504710, 650576592906, 51876069412, 110916665374, 338587353101, 490493902872, 2429681689, 158272651266, 313281806442, 545235271693, 430457946119, 662036021311, 337640161330, 567731617849, 703732514940, 720783474741, 281360990221, 732784295948, 533259681908, 564749991957, 21400649767, 442597572728, 524961382413, 672037273615, 471941382146, 680985428079, 744188870657, 165859819600, 190486675458, 320914653292, 222738841628, 701046718487, 102964854854, 363370053681, 270652538938, 547260465175, 22123970585, 184138006613, 568420663373, 251580645416, 314851590246, 398896201792, 102404259886, 114547228685, 151343398928, 334348288013, 353800421472, 615911456789]
  | 3 => [654824505400, 664488509464, 596183154708, 388577165320, 768488374292, 464861265989, 333545996306, 345122406403, 274866634855, 298910941197, 496394960921, 724069449849, 12906987533, 770469331036, 356197859330, 607050399854, 299468521496, 68581457932, 411084324959, 476351037450, 64685998102, 727998005261, 557092700261]
  | _ => []
def Sd1_1_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L6_g0 (c % 8)
  | 1 => Sd1_1_cpT_L6_g1 (c % 8)
  | _ => []
def Sd1_1_cpT_L7_g0 : Nat → List Nat
  | 0 => [325971345504, 37564645442, 45559185488, 101447499872, 383355060254, 514009989165, 14788264068, 162953232397, 262883246110, 494606221356, 180014874637, 379469693001, 558614315086, 43998969922, 223143591957, 457556688940, 451554967570, 370888409148, 487391690857, 165224775693, 187350777952, 321683259420, 456740962314, 546746531870, 118348972053, 165410439193, 272263544849, 87879581792, 151791730705, 240840015885, 308256964643, 280249040965, 311039361085, 405485846618, 540543549453, 29740826760, 164798529549, 464567795823, 490428497933, 529625251902, 14277869670, 112052076590, 114683478029, 1380777994, 4698013806, 81460330605, 190357700736, 214506143765, 69885886592, 85532540941, 289449640018, 313570164797, 263528972313, 520024424579, 30146232341, 71996276749, 439573872717, 151210164254, 223292620825, 523459756077, 573770563680, 125020667922, 345076138009, 401057775636]
  | 1 => [427027136537, 427496308749, 523655512113, 315646410762, 103573422129, 285547429898, 358642417744, 365103022101, 238170603600, 151122214929, 162568208397, 308527366214, 445287956585, 188055552070, 495034892332, 126613454988, 19286327306, 118449176606, 191219367944, 198430949515, 511692701709, 135947681805, 138166992921, 231425179673, 148315897967, 513946419217, 577922203744, 470600450126, 472099061898, 127923388461, 476896886801, 567795122186, 125536108640, 135129726997, 140697796669, 197417828380, 320174227579, 33541849201, 432040575104, 500868382755, 520473673794, 56295555165, 377770999821, 568310956166, 388293263373, 502053011466, 341816246364, 394991042688, 530053922878, 19246022749, 281984106506, 461128728716, 338298732604, 22959620229, 478012047370, 485021581405, 95162400813, 554047176717, 59926380644, 24038211630, 220093481091, 399192948849, 215986536510, 49211768908]
  | 2 => [241287430240, 550210240582, 563275759696, 10243670026, 361856892953, 430453620766, 559180415053, 497186898022, 513160708166, 260042588183, 554364043310, 191964053539, 436953808989, 135250837529, 366431961201, 62740562004, 107886280766, 356906303618, 221605330954, 22985965648, 254178558045, 366717239321, 514375090193, 152320802912, 110417084555, 408959385670, 518550978573, 60302033007, 243255345248, 25516769360, 214250684466, 226153267221, 432469246080, 552983593091, 56724226141, 253622878221, 219098906649, 303777906698, 407166844973, 73771843594, 408156962954, 247934550037, 429154762875, 45677150253, 119922622489, 387580493837, 11835473933, 114297733189, 404785856612, 460194775140, 334613446681, 89233096842, 373114863756, 398975565837, 412704899092, 438761816085, 23230545933, 383302696970, 376750145557, 278274375722, 43698421785, 550638911558, 288974635033, 401672437783]
  | 3 => [141343457301, 362693197952, 137958129764, 420807508045, 555865210890, 212029014024, 250610057312, 414992040018, 54827745301, 432202580005, 79521316894, 205679362108, 373687058528, 12120490021, 85207547964, 238433337369, 327896203281, 528447111186, 131297116283, 532120797260, 45467893861, 291775316038, 401046568980, 577743814681, 71483326477, 560244195338, 541789061166, 244334723097, 162557001741, 535820959761, 125869031448, 262595543145, 295135215633, 496948215931, 96887111708, 244191068230, 227323281542, 150308585522, 220496330848, 335206481941, 347598815345, 31540969497, 323084550146, 241314365571, 472087855213, 180689698906, 12218073192, 178587304063, 328182792217, 377759793165, 369547804685, 464187228283, 338226577426, 255330091057, 319360598026, 447362236476, 50211061856, 225897414752, 498592841855, 521399959596, 40083980298, 302810529813, 410312704060, 54808674384]
  | 4 => [348974415968, 365138935904, 220082274374, 347775565845, 413645930589, 579390013540, 4693622854, 298859364401, 557955678221, 47237103722, 363590844493, 367432433677, 447283789844, 239514550356, 491563712649, 254071799908, 266081337440, 350306369675, 46321958933, 226635612298, 489362161684, 555996020766, 127446220837, 319848185869, 453407408149, 478120509513, 111263154276, 556418990142, 118092136579, 125863591980, 142649786434, 154711621732, 317506453539, 7868317789, 26924286086, 77312163953, 206753562708, 383792447511, 71489093645, 137512091683, 195256844399, 375711203424, 48321724439, 61926932504, 163331702802, 339756449902, 549367250962, 224178602005, 528791896157, 552972386374, 27400798343, 93102604332, 262257180741, 31558271026, 226114928722, 408145756269, 66474868757, 228679942167, 241957732370, 263863795843, 532709244973, 556370755680, 160882622526, 298193846399]
  | 5 => [447790907452, 460183437330, 162294923364, 193154711562, 161258405906, 46895857689, 319591284757, 349112631319, 410730233876, 412693692418, 502571073557, 270395375757, 400636182549, 495127101544, 540740157457, 107290558569, 402740674595, 412599189574, 552680554546, 115406340156, 256295305246, 484745478240, 128121634878, 328377761817, 70305054750, 458834313344, 83089293405, 506142916704, 518758006868, 427296096361, 15823339533, 117937143818, 470188163093, 42791337994, 309593636884, 67822092397, 507186315299, 276342571140, 559005040722, 415801016416, 530146132074, 23609081879, 223534317598, 126593925141, 145203789841, 405107048492, 414178410569, 354182692960, 494271070221, 78707687490, 117862826009, 395051401241, 61858185285, 229342969869, 577003978822, 63297945728, 126827233372, 137839247370, 230621249632, 321869185026, 359096647726, 578073657357, 193388216360, 380634923018]
  | 6 => [388327538701, 524796428313, 83255623701, 313145557005, 112442802193, 6015418385, 159820939391, 277190803477, 286306861069, 294878642186, 301134315545, 152514068501, 244763590664, 286914838553, 440126079038, 43061608466, 191260786748, 231368884308, 30536958080, 367118909470, 231582662736, 196011360333, 18908905602, 181467611206, 514467299378, 128629342243, 348758867978, 527903490088, 346372571232, 396172525661, 481430274144, 175067431035, 226897100905, 275700711517, 431315222541, 445475520651, 535538761758, 159777816578, 557576421386, 131244425347, 365127729201, 395360469103, 432561455239, 10772611203, 56816435337, 235961057421, 248294539289, 338914443394, 55192649758, 198821675088, 546779758622, 148706623558, 494280441891, 53995044874, 158869094425, 3879993453, 343832133677, 395949113476, 225263485024, 226624405613, 489350955028, 136275886110, 424447246353, 29481173017]
  | 7 => [417346551833, 58542981181, 165597020173, 550731120749, 81744494617, 555182391362, 186375667825, 342541402240, 461519454243, 180338622488, 375699996695, 61810081868, 465068163112, 149326135409, 316692824074, 405531197442, 458470785026, 559730327573, 260282515498, 543846957098, 243289489504, 306255036441, 307006144514, 64500203541, 140546605066, 146805620754, 450573238368, 35689660512, 263852589126, 321240760340, 372927299715, 112989110317, 148783562777, 165592563714, 79921741842, 510826119248, 335877767299, 357946949634, 224349192205, 332358680601, 460711067718, 88524193897, 138515447938, 223581896729, 410719027220, 50304581769, 259421896706, 439889625128, 531895615590, 154512457856, 232657059913, 355695198304, 82452545616, 159912886293, 354989310052, 468829208589, 477014720605, 36358914110, 214106832921, 484734271537, 523692212245, 147947192461, 173807894541, 24864489568]
  | _ => []
def Sd1_1_cpT_L7_g1 : Nat → List Nat
  | 0 => [320266371200, 536443551746, 384258670705, 465718345741, 381732651104, 506131709972, 257576206468, 392633909258, 46261928032, 177457725553, 244603682921, 306338660362, 474155974716, 42448060539, 78895251484, 220906192980, 310410870786, 48821370905, 186804338801, 418134097933, 8446214226, 269885243474, 372752777229, 427533533314, 570810302595, 43002953738, 121540116505, 162697838682, 530649448492, 258754412653, 141915586570, 229331763213, 262826622978, 63357845512, 10977017952, 17272471554, 222060675085, 479335415821, 81280958485, 373355970691, 313134350349, 66839773284, 78619607100, 115078922257, 387814588429, 147434962962, 155296202848, 330982555744, 439641112593, 78029389841, 243831603213, 328467218445, 142540930, 135200243737, 280867504177, 424163278858, 478888263750, 512164364384, 565668479038, 13155565581, 292512464997, 543804948497, 549328060441, 273674797093]
  | 1 => [358421168138, 552368930836, 45858619452, 346361364529, 481419067405, 573627760740, 138352263178, 284130934907, 500188250217, 566829514828, 21549285472, 169875931146, 373661040706, 44204687465, 131233218630, 183065575552, 201459957804, 247081402491, 383945801738, 10761404486, 401072848921, 426212458606, 135171473418, 397898022932, 65602125849, 348819488786, 455909113960, 488877588614, 522736631833, 459278188554, 523434328166, 96585908268, 112147693668, 312961925137, 372305035326, 106349395988, 155496546350, 549989646353, 359371571213, 16447176835, 350374264934, 410889224222, 115507593233, 319789006869, 130583560288, 418581512288, 468083802240, 92338782301, 386504523912, 525125484557, 26697269332, 80468508721, 167971192840, 172399656995, 313407766628, 487451721824, 60024750105, 357863063612, 443777482848, 482013937787, 557755662357, 16923295840, 151980998752, 121576423520]
  | 2 => [137265872978, 499449856023, 16794058834, 319266095124, 455423295572, 372916092998, 38358679569, 284559605883, 387820355597, 335866560582, 393281339429, 417070841952, 341772337196, 387602448429, 40889483289, 64462323737, 390351159309, 239670853642, 414678777876, 234018308189, 469515436132, 498023989273, 66993127485, 122206748690, 340678803579, 539013873765, 542076829721, 224580272212, 376791367742, 523811487813, 137878831114, 304648224786, 460170985493, 84425965588, 529400725525, 570799095878, 27125940308, 80646832149, 43478024222, 110929313836, 221681418253, 227955703829, 341899214930, 135781941338, 559097380874, 3812753421, 6428491806, 136953462801, 375301734425, 385308164172, 447409684490, 199774175276, 373344763974, 472204050462, 529835819112, 87563567204, 461679558717, 301535854688, 518790053913, 34217394186, 62330109970, 320862552160, 353081622530, 493397999712]
  | 3 => [510679711826, 531212271751, 155467251849, 328456011789, 464210362429, 213169406065, 254908432421, 278269853726, 373960015968, 389966135306, 145948344382, 157798039582, 256948699153, 436884209677, 61139189773, 95886704653, 339851083789, 32780058756, 39780286499, 160277790750, 361112535057, 118058385429, 345875415180, 564854849642, 175728754698, 82265571424, 550347079730, 576831750226, 279206690944, 317495836777, 399721037955, 241361027102, 480208420960, 60325232665, 247826743317, 340796768274, 470111223942, 569402785813, 66896920646, 76270600288, 270682161288, 327558692899, 332408750093, 555053875202, 355422765076, 379377418322, 18765381712, 254983077933, 43906695198, 134511263789, 67480649741, 432624173105, 31525896213, 269112770653, 94771609692, 401343905888, 447491407952, 130269511697, 397376356422, 4184670339, 173874610211, 518960381965, 468685357152, 519952728094]
  | 4 => [483005628557, 133034344478, 549176016946, 48363667584, 383467585546, 482903195678, 281463160867, 526252638321, 218077528197, 405780824177, 236351783005, 420135174165, 121565216817, 244413628451, 467270172807, 16060055565, 91525152905, 186896547850, 366041169941, 56652202005, 389055184917, 163687104535, 478490001421, 68029186148, 372550926447, 216648384592, 471818108949, 30044520469, 96073089044, 142554038285, 188907520015, 308308017160, 486817792096, 166533333062, 461965426712, 496665952301, 66890825794, 141872660497, 373448179850, 552592801925, 459616419885, 153813057586, 314100219914, 19194052688, 96876494961, 348314468456, 118849994762, 505045123141, 278859153433, 479346163747, 72782446715, 350035050498, 310924673147, 441678233602, 521836822570, 102137462916, 520381399070, 548356227165, 6757744732, 256771686425, 499193610324, 281891831843, 283428126851, 129705508885]
  | 5 => [444209037373, 118400942082, 223342034965, 235305041990, 39647379466, 237003079690, 385542651948, 430164017165, 278027304981, 138170138720, 497094623277, 509461069924, 165235916813, 454955892753, 478746181698, 316762357781, 334484078609, 129281163279, 506157989993, 53491007572, 340449558556, 38109118481, 115599802418, 294744424494, 420561682494, 464578936965, 114694619149, 543365529666, 424252145754, 454484885525, 48507125896, 266875371522, 300543901698, 399709831238, 413944578068, 329486827533, 367654666290, 503536091259, 201946234890, 294528352316, 284651814922, 462017593428, 463796437007, 368512663688, 515974365214, 285748822151, 548475371541, 67469443085, 172730351636, 523666653280, 516730257433, 25579749393, 103584563296, 6003687437, 137909239816, 187495874653, 234257711117, 268601852000, 542421811249, 41691643925, 4173463622, 518949175309, 230027559018, 382170038280]
  | 6 => [542833901593, 30112284709, 59079393305, 547502620685, 342959259666, 254021074957, 400011624473, 404882849809, 25023676426, 454033539082, 218066321519, 194631762043, 403918487661, 33578549293, 366574239828, 405742485586, 246102425684, 322977005696, 70271762462, 106064117785, 468051427424, 27218149400, 206362771477, 245315076230, 469843443733, 94098423828, 460056100892, 206730559534, 252923281452, 477138124810, 132451467308, 390637355135, 21832335404, 373436973165, 493225574408, 552581595247, 543858688090, 92711813230, 168113668232, 491261722704, 441146671174, 557736525849, 107406491669, 565256126485, 189511106580, 230334398485, 503070457898, 222418894961, 260053729376, 317943185433, 375782572047, 516584636543, 238692139010, 249002065945, 508367601777, 579714547772, 224098975822, 287942311998, 96166739993, 300258295821, 5519507538, 180652802061, 268014583818, 283416920134]
  | 7 => [54968713226, 425947693152, 78419591193, 82127749133, 288456179725, 408970526851, 571207581780]
  | _ => []
def Sd1_1_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L7_g0 (c % 8)
  | 1 => Sd1_1_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_1_cpT_L8 : Nat → List Nat
  | 0 => [4224863371282, 15609096634378, 1779193282570, 4426968072288, 7402352410642, 291998859360, 3989762801674, 7918650851346, 15382925410322, 16896128188434, 1487552577554, 11977051144288, 15313232527381, 3729783128085, 576074088466, 17572496211986, 561254170642, 1807321202706, 11355047460960, 12311287300114, 579262480394, 6772547977237, 8146404573202, 19385754386450, 6786056716306, 19748574593120]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 4 => Sd1_1_cpT_L4
  | 5 => Sd1_1_cpT_L5
  | 6 => Sd1_1_cpT_L6
  | 7 => Sd1_1_cpT_L7
  | 8 => Sd1_1_cpT_L8
  | _ => fun _ => []
def Sd1_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 5, 9]
  | _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 6, 7, 9, 9, 11, 12, 13, 15, 20, 21, 21, 24, 27, 31, 32, 33, 36, 40, 42, 43, 45, 47, 49, 51, 52, 54, 56, 56, 60, 62, 65, 65, 67, 72, 75, 79, 80, 81, 83, 84, 86, 87, 91, 94, 94, 95, 95, 96, 96, 99, 100, 104, 105, 107, 111]
  | _ => []
def Sd1_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 3, 6, 8, 8, 11, 11, 14, 15, 16, 17, 18, 20, 22, 23, 26, 26, 30, 31, 32, 36, 39, 40, 42, 44, 48, 50, 52, 56, 59, 60, 62, 63, 66, 68, 72, 76, 76, 77, 79, 81, 82, 85, 85, 89, 93, 94, 95, 96, 99, 101, 105, 108, 108, 111, 111, 114, 115, 117, 119, 120, 122, 124]
  | 1 => [125, 126, 126, 126, 128, 132, 135, 137, 139, 140, 144, 147, 151, 153, 156, 157, 159, 161, 164, 166, 166, 171, 173, 174, 176, 177, 178, 180, 183, 184, 187, 191, 193, 195, 196, 199, 202, 205, 207, 209, 210, 212, 212, 214, 214, 214, 216, 217, 217, 221, 222, 223, 223, 224, 224, 227, 229, 232, 235, 240, 243, 245, 248, 249]
  | 2 => [253, 253, 255, 256, 260, 260, 263, 264, 265, 267, 268, 269, 272, 275, 276, 278, 282, 284, 286, 286, 288, 290, 291, 292, 295, 296, 302, 304, 305, 306, 311, 316, 318, 319, 323, 324, 325, 325, 326, 329, 330, 333, 335, 338, 342, 345, 348, 353, 356, 356, 356, 357, 361, 362, 364, 371, 373, 374, 377, 379, 380, 381, 381, 383]
  | 3 => [385, 386, 388, 389, 390, 392, 392, 397, 399, 401, 402, 404, 407, 410, 413, 418, 419, 419, 423, 424, 427, 428, 430, 432, 437, 440, 442, 445, 445, 448, 448, 451, 452, 453, 455, 456, 458, 459, 459, 461, 462, 464, 465, 468, 470, 471, 474, 476, 477, 479, 484, 486, 488, 489, 491, 491, 493, 494, 498, 501, 505, 505, 506, 509]
  | 4 => [512, 514, 517, 519, 523, 527, 531, 536, 539, 543, 544, 545, 547, 548, 550, 554, 556, 557, 557, 559, 560, 561, 564, 568, 570, 570, 571, 573, 574, 574, 575, 576, 578, 579, 581, 584, 585, 587, 591, 593, 593, 596, 596, 596, 599, 600, 601, 604, 607, 610, 611, 614, 617, 617, 618, 618, 619, 622, 626, 632, 636, 638, 641, 643]
  | 5 => [644, 645, 648, 649, 651, 653, 653, 653, 654, 656, 658, 662, 662, 666, 668, 672, 674, 676, 680, 682, 682, 683, 685, 686, 688, 690, 692, 695, 698, 703, 706, 707, 709, 710, 712, 716, 718, 718, 719, 720, 721, 723, 724, 726, 727]
  | _ => []
def Sd1_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 6, 9, 10, 13, 13, 16, 17, 18, 19, 24, 25, 25, 27, 31, 35, 37, 40, 43, 48, 51, 52, 53, 54, 57, 58, 59, 61, 62, 67, 68, 72, 73, 77, 79, 80, 85, 88, 89, 90, 91, 93, 96, 99, 101, 105, 108, 110, 113, 116, 117, 120, 120, 122, 123, 126, 127, 127, 128, 130, 131, 135, 137]
  | 1 => [138, 139, 141, 143, 146, 146, 147, 151, 152, 152, 155, 155, 157, 162, 164, 167, 169, 171, 173, 173, 174, 178, 179, 184, 186, 187, 188, 190, 190, 191, 192, 194, 197, 199, 200, 202, 205, 210, 211, 212, 212, 216, 218, 219, 220, 222, 222, 223, 226, 228, 229, 233, 235, 237, 238, 239, 241, 241, 242, 244, 244, 245, 248, 251]
  | 2 => [252, 255, 258, 262, 265, 268, 269, 271, 272, 274, 274, 278, 279, 282, 284, 289, 291, 291, 294, 298, 299, 303, 303, 304, 306, 307, 309, 312, 318, 321, 322, 324, 325, 329, 331, 334, 335, 336, 339, 342, 344, 344, 346, 349, 350, 353, 355, 357, 359, 361, 363, 367, 369, 370, 371, 372, 375, 382, 385, 386, 387, 388, 389, 394]
  | 3 => [395, 399, 401, 402, 404, 405, 406, 409, 412, 415, 418, 421, 423, 427, 432, 432, 434, 435, 437, 439, 439, 442, 445, 447, 448, 449, 450, 452, 454, 457, 459, 461, 463, 463, 464, 466, 468, 471, 475, 479, 482, 484, 486, 489, 493, 497, 500, 501, 504, 505, 509, 511, 514, 516, 518, 520, 521, 521, 525, 529, 531, 532, 532, 537]
  | 4 => [541, 541, 542, 545, 546, 550, 552, 552, 553, 555, 556, 557, 561, 564, 571, 574, 574, 575, 576, 578, 582, 586, 588, 589, 595, 596, 598, 600, 601, 601, 603, 605, 607, 608, 611, 613, 614, 615, 615, 615, 618, 620, 623, 626, 632, 637, 639, 640, 642, 645, 646, 646, 649, 650, 650, 652, 652, 654, 657, 659, 661, 662, 662, 662]
  | 5 => [664, 665, 666, 667, 668, 668, 668, 670, 672, 673, 676, 678, 680, 683, 685, 689, 691, 695, 697, 697, 699, 706, 707, 707, 709, 714, 718, 721, 721, 725, 727, 728, 728, 729, 732, 735, 737, 739, 742, 743, 748, 750, 752, 754, 756, 756, 758, 761, 762, 763, 766, 768, 769, 771, 774, 776, 778, 780, 782, 783, 787, 789, 790, 791]
  | 6 => [792, 793, 795, 801, 804, 805, 808, 809, 811, 812, 812, 812, 814, 814, 816, 818, 820, 823, 826, 826, 827, 829, 831, 833, 833, 835, 835, 835, 836, 839, 839, 839, 840, 841, 841, 844, 847, 849, 850, 851, 853, 856, 856, 858, 860, 862, 866, 867, 870, 871, 871, 872, 875, 877, 879, 882, 883, 885, 887, 891, 892, 894, 897, 900]
  | 7 => [901, 904, 906, 907, 909, 909, 912, 914, 915, 915, 917, 919, 921, 923, 926, 927, 928, 932, 933, 936, 936, 938, 940, 941, 943, 948, 952, 953, 954, 955, 956, 957, 958, 960, 962, 967, 967]
  | _ => []
def Sd1_1_cbT_L8 : Nat → List Nat
  | 0 => [0, 0, 2, 3, 5, 10, 12, 13, 14, 16, 20, 21, 21, 24, 26]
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
  | 0 => checkCutEntry dom_d3_3 roots_d3_3 8 s ws hint
  | 1 => checkCutEntry dom_d5_5 roots_d5_5 7 s ws hint
  | 2 => checkCutEntry dom_d17_17 roots_d17_17 7 s ws hint
  | 3 => checkCutEntry dom_d33_33 roots_d33_33 7 s ws hint
  | 4 => checkCutEntry dom_d3_1 roots_d3_1 7 s ws hint
  | 5 => checkCutEntry dom_d25_17 roots_d25_17 5 s ws hint
  | 6 => checkCutEntry dom_d11_9 roots_d11_9 5 s ws hint
  | 7 => checkCutEntry dom_d41_33 roots_d41_33 5 s ws hint
  | 8 => checkCutEntry dom_d23_21 roots_d23_21 4 s ws hint
  | 9 => checkCutEntry dom_d15_13 roots_d15_13 4 s ws hint
  | 10 => checkCutEntry dom_d69_65 roots_d69_65 5 s ws hint
  | 11 => checkCutEntry dom_d57_49 roots_d57_49 4 s ws hint
  | 12 => checkCutEntry dom_d35_35 roots_d35_35 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d57_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_35 _ hc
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
theorem Sd1_1_z3 : ∀ i, 0 ≤ i → i < 1 → Sd1_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 3 → Sd1_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 4) 3 0 = true)
theorem Sd1_1_z5_0 : span (Sd1_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_1_z5_1 : span (Sd1_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_1_z5_2 : span (Sd1_1_Z 5) 2 8 = true := by decide +kernel
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 10 → Sd1_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_1_z5_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd1_1_z5_1 i (by omega) (by omega) else span_ok Sd1_1_z5_2 i (by omega) (by omega)))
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
theorem Sd1_1_z6_13 : span (Sd1_1_Z 6) 2 52 = true := by decide +kernel
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 54 → Sd1_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 28 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd1_1_z6_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd1_1_z6_1 i (by omega) (by omega) else span_ok Sd1_1_z6_2 i (by omega) (by omega))) else (if h2 : i < 20 then (if h3 : i < 16 then span_ok Sd1_1_z6_3 i (by omega) (by omega) else span_ok Sd1_1_z6_4 i (by omega) (by omega)) else (if h3 : i < 24 then span_ok Sd1_1_z6_5 i (by omega) (by omega) else span_ok Sd1_1_z6_6 i (by omega) (by omega)))) else (if h1 : i < 40 then (if h2 : i < 32 then span_ok Sd1_1_z6_7 i (by omega) (by omega) else (if h3 : i < 36 then span_ok Sd1_1_z6_8 i (by omega) (by omega) else span_ok Sd1_1_z6_9 i (by omega) (by omega))) else (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd1_1_z6_10 i (by omega) (by omega) else span_ok Sd1_1_z6_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd1_1_z6_12 i (by omega) (by omega) else span_ok Sd1_1_z6_13 i (by omega) (by omega)))))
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
theorem Sd1_1_z7_22 : span (Sd1_1_Z 7) 2 88 = true := by decide +kernel
theorem Sd1_1_z7 : ∀ i, 0 ≤ i → i < 90 → Sd1_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 44 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_1_z7_0 i (by omega) (by omega) else span_ok Sd1_1_z7_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_1_z7_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_1_z7_3 i (by omega) (by omega) else span_ok Sd1_1_z7_4 i (by omega) (by omega)))) else (if h2 : i < 32 then (if h3 : i < 24 then span_ok Sd1_1_z7_5 i (by omega) (by omega) else (if h4 : i < 28 then span_ok Sd1_1_z7_6 i (by omega) (by omega) else span_ok Sd1_1_z7_7 i (by omega) (by omega))) else (if h3 : i < 36 then span_ok Sd1_1_z7_8 i (by omega) (by omega) else (if h4 : i < 40 then span_ok Sd1_1_z7_9 i (by omega) (by omega) else span_ok Sd1_1_z7_10 i (by omega) (by omega))))) else (if h1 : i < 68 then (if h2 : i < 56 then (if h3 : i < 48 then span_ok Sd1_1_z7_11 i (by omega) (by omega) else (if h4 : i < 52 then span_ok Sd1_1_z7_12 i (by omega) (by omega) else span_ok Sd1_1_z7_13 i (by omega) (by omega))) else (if h3 : i < 60 then span_ok Sd1_1_z7_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok Sd1_1_z7_15 i (by omega) (by omega) else span_ok Sd1_1_z7_16 i (by omega) (by omega)))) else (if h2 : i < 80 then (if h3 : i < 72 then span_ok Sd1_1_z7_17 i (by omega) (by omega) else (if h4 : i < 76 then span_ok Sd1_1_z7_18 i (by omega) (by omega) else span_ok Sd1_1_z7_19 i (by omega) (by omega))) else (if h3 : i < 84 then span_ok Sd1_1_z7_20 i (by omega) (by omega) else (if h4 : i < 88 then span_ok Sd1_1_z7_21 i (by omega) (by omega) else span_ok Sd1_1_z7_22 i (by omega) (by omega))))))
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
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 104, 105)] (by decide +kernel) (by decide +kernel) low_d1_1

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 15]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112517__k11_aux

theorem PEqualNP.Outside.V_meta_112517__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266687429582918015698352999271235584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266687429582918015698352999271235584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112517__k11_aux.upper, PEqualNP.Outside.V_meta_112517__k11_aux.lower⟩
