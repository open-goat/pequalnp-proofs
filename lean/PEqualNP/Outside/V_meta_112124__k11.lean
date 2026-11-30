import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112124__k11_aux

def tabT : ℕ := 0xfffffffffffffeee * 2 ^ 64 + 0xfffffcfcfa000000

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

def dom_d15_8 : Nat := (72058693566333184 * 18446744073709551616 + 72058693566333184)
set_option maxRecDepth 100000 in
def roots_d15_8 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_8_pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (40, 56), (40, 104), (72, 88), (72, 104)]
set_option maxRecDepth 100000 in
def Sd15_8_r1sG : List Nat := [24, 24, 40, 40, 72, 72]
set_option maxRecDepth 100000 in
def Sd15_8_r2sG : List Nat := [56, 88, 56, 104, 88, 104]
def Sd15_8_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_8_pool6G : List Nat := []
def Sd15_8_xsM : List Nat := roots_d15_8.map (· &&& dom_d15_8)
def Sd15_8_goalM : Nat := goalT &&& dom_d15_8
def Sd15_8_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_8_dictT : Nat → List Nat
  | 0 => [(72057594054705152 * 18446744073709551616 + 72057594054705152), (72058693549555712 * 18446744073709551616 + 72058693549555712), (72058693566333184 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_8_wireAt (i : Nat) : Nat := (Sd15_8_dictT (i / 64)).getD (i % 64) 0
def Sd15_8_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_8_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_8_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_8_stT_L2
  | 3 => Sd15_8_stT_L3
  | _ => fun _ => []
def Sd15_8_SS (s j : Nat) : List Nat := ((Sd15_8_stT s (j / 64)).getD (j % 64) []).map Sd15_8_wireAt
def Sd15_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_8_SS s j).map (fun w => (w, projBit Sd15_8_r1sG w, projBit Sd15_8_r2sG w))
theorem Sd15_8_SD_eq (s j : Nat) :
    Sd15_8_SD s j = (Sd15_8_SS s j).map (fun w => (w, projBit Sd15_8_r1sG w, projBit Sd15_8_r2sG w)) := rfl
def Sd15_8_htAt (s i : Nat) : Nat := hk 0 (Sd15_8_SS s i)
def Sd15_8_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_8_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_8_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_8_btT : Nat → Nat → List Nat
  | 2 => Sd15_8_btT_L2
  | 3 => Sd15_8_btT_L3
  | _ => fun _ => []
def Sd15_8_btAt (s b : Nat) : Nat := (Sd15_8_btT s (b / 64)).getD (b % 64) 0
def Sd15_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_8_htAt s) (Sd15_8_NN s) h1 4 (Sd15_8_btAt s (h1 % Sd15_8_BM s))
def Sd15_8_idx (s : Nat) (zs : List Nat) : Nat := Sd15_8_idxH s (hk 0 zs)
def Sd15_8_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_8_CM : Nat → Nat
  | _ => 1
def Sd15_8_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_8_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_8_cbAt (s b : Nat) : Nat := (Sd15_8_cbT s (b / 64)).getD (b % 64) 0
def Sd15_8_cpAt (s i : Nat) : Nat := (Sd15_8_cpT s (i / 64)).getD (i % 64) 0
def Sd15_8_cvAt (k : Nat) : Nat :=
  let e := (Sd15_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_8_cpAt s) (fun k => Sd15_8_checkCutByIdx s ws (Sd15_8_cvAt k)) (h1 / Sd15_8_CM s) 12
    (Sd15_8_cbAt s (h1 % Sd15_8_CM s)) (Sd15_8_cbAt s (h1 % Sd15_8_CM s + 1))
def Sd15_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_8_cutHitH s (hk 0 ws) ws
theorem Sd15_8_cutHitH_sound {u ys} (h : Sd15_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_8 Sd15_8_goalM u ys := by
  unfold Sd15_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_8_checkCutByIdx u ys (Sd15_8_cvAt k) = true := hk1
  unfold Sd15_8_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_8_cutHit_sound {u ys} (h : Sd15_8_cutHit u ys = true) : ¬ RunD dom_d15_8 Sd15_8_goalM u ys := Sd15_8_cutHitH_sound h
def Sd15_8_symsG : List (List (Nat × Nat)) := []
theorem Sd15_8_symsG_ok : Sd15_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_8 == dom_d15_8) && (applyMoves ms Sd15_8_goalM == Sd15_8_goalM)) = true := by decide +kernel
def Sd15_8_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_8_xsG : List Nat := [(72057594054705152 * 18446744073709551616 + 72057594054705152), (72058693549555712 * 18446744073709551616 + 72058693549555712), (72058693566333184 * 18446744073709551616 + 0)]
def Sd15_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_8_symsG cz (hk 0 cz)
def Sd15_8_oriC (zs : List Nat) : List Nat := capply dom_d15_8 Sd15_8_goalM (csel (ckeys Sd15_8_xsG Sd15_8_goalM zs) Sd15_8_netG) zs
def Sd15_8_ori (zs : List Nat) : List Nat := Sd15_8_oriP (Sd15_8_oriC zs)
theorem Sd15_8_ori_ok {u ys} (h : RunD dom_d15_8 Sd15_8_goalM u ys) : RunD dom_d15_8 Sd15_8_goalM u (Sd15_8_ori ys) :=
  pickMin_runD 0 (Sd15_8_oriC ys) (capply_runD (csel (ckeys Sd15_8_xsG Sd15_8_goalM ys) Sd15_8_netG) ys h) Sd15_8_symsG (Sd15_8_oriC ys) (hk 0 (Sd15_8_oriC ys)) Sd15_8_symsG_ok (capply_runD (csel (ckeys Sd15_8_xsG Sd15_8_goalM ys) Sd15_8_netG) ys h)
def Sd15_8_Z (s : Nat) := bar dom_d15_8 Sd15_8_goalM Sd15_8_pairsG Sd15_8_r1sG Sd15_8_r2sG Sd15_8_mpG Sd15_8_SD Sd15_8_SS Sd15_8_NN Sd15_8_htAt Sd15_8_idxH Sd15_8_ori 0 Sd15_8_pool6G Sd15_8_cutHitH s
theorem Sd15_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_8_Z 0 i = true := by omega
theorem Sd15_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_8_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_8_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_8_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_8_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_8_Z 3) 1 0 = true)
theorem Sd15_8_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_8_NN s, Sd15_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_8_z3 i (Nat.zero_le i) hi
def Sd15_8_RootG (s : Nat) : Bool :=
  scr dom_d15_8 Sd15_8_goalM s Sd15_8_pool6G Sd15_8_xsM || Sd15_8_cutHit s (Sd15_8_ori Sd15_8_xsM) || found Sd15_8_SS Sd15_8_NN Sd15_8_idx s (Sd15_8_ori Sd15_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_8_rootChecked : span Sd15_8_RootG 2 2 = true := by decide +kernel
theorem Sd15_8_proper_failG : ∀ zs ∈ Sd15_8_xsM.sublists, zs ≠ Sd15_8_xsM → unorientedCov Sd15_8_pairsG zs = false := by decide +kernel
theorem Sd15_8_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_8 Sd15_8_goalM s Sd15_8_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_8_rootChecked s hmin (by omega)
  unfold Sd15_8_RootG at hr
  rw [scr_no Sd15_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_8_cutHit_sound hcut (Sd15_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_8_SD_eq (by decide +kernel) Sd15_8_ori_ok Sd15_8_cutHitH_sound Sd15_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_8_ori_ok h))
theorem Sd15_8_noCircuit : Lower dom_d15_8 roots_d15_8 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_8_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_8_proper_failG Sd15_8_noRunFull
theorem low_d15_8 : Lower dom_d15_8 roots_d15_8 goalT 4 := Sd15_8_noCircuit

def dom_d43_8 : Nat := (285217024 * 18446744073709551616 + 285217024)
set_option maxRecDepth 100000 in
def roots_d43_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d43_8 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d43_8 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d43_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d43_8 : Lower dom_d43_8 roots_d43_8 goalT 4 :=
  lower_iso isoMv_d43_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d43_8

def dom_d75_8 : Nat := 1224997790627664128
set_option maxRecDepth 100000 in
def roots_d75_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_8 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28), (17361641481138401520, 60)]
theorem lowT_d75_8 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d75_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d75_8 : Lower dom_d75_8 roots_d75_8 goalT 4 :=
  lower_iso isoMv_d75_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_8

def dom_d11_8 : Nat := (1224997790627664128 * 18446744073709551616 + 1224997790627664128)
set_option maxRecDepth 100000 in
def roots_d11_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd11_8_pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (12, 76), (24, 28), (24, 56), (24, 88), (40, 44), (40, 56), (40, 104), (72, 76), (72, 88), (72, 104)]
set_option maxRecDepth 100000 in
def Sd11_8_r1sG : List Nat := [12, 12, 12, 24, 24, 24, 40, 40, 40, 72, 72, 72]
set_option maxRecDepth 100000 in
def Sd11_8_r2sG : List Nat := [28, 44, 76, 28, 56, 88, 44, 56, 104, 76, 88, 104]
def Sd11_8_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd11_8_pool6G : List Nat := []
def Sd11_8_xsM : List Nat := roots_d11_8.map (· &&& dom_d11_8)
def Sd11_8_goalM : Nat := goalT &&& dom_d11_8
def Sd11_8_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd11_8_dictT : Nat → List Nat
  | 0 => [(1152939097061330944 * 18446744073709551616 + 1152939097061330944), (1224997790627659776 * 18446744073709551616 + 1224997790627659776), (1224997790627664128 * 18446744073709551616 + 1224979098929987584), (1224997790627664128 * 18446744073709551616 + 1224997790342447104), (1224979098929987584 * 18446744073709551616 + 1224979098929987584), (1224997790342447104 * 18446744073709551616 + 1224997790342447104), (1224997790627664128 * 18446744073709551616 + 0), (1224997790627664128 * 18446744073709551616 + 1224997790627659776), (18691697676544 * 18446744073709551616 + 18691697676544), (72058693566333184 * 18446744073709551616 + 72058693566333184), 285217024]
  | _ => []
def Sd11_8_wireAt (i : Nat) : Nat := (Sd11_8_dictT (i / 64)).getD (i % 64) 0
def Sd11_8_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd11_8_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6, 7], [0, 4, 5, 2, 3], [8, 9, 5, 6], [10, 0, 4, 5, 6]]
  | _ => []
def Sd11_8_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6], [9, 4, 5, 6], [0, 4, 5, 6, 3]]
  | _ => []
def Sd11_8_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6]]
  | _ => []
def Sd11_8_stT : Nat → Nat → List (List Nat)
  | 3 => Sd11_8_stT_L3
  | 4 => Sd11_8_stT_L4
  | 5 => Sd11_8_stT_L5
  | 6 => Sd11_8_stT_L6
  | _ => fun _ => []
def Sd11_8_SS (s j : Nat) : List Nat := ((Sd11_8_stT s (j / 64)).getD (j % 64) []).map Sd11_8_wireAt
def Sd11_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd11_8_SS s j).map (fun w => (w, projBit Sd11_8_r1sG w, projBit Sd11_8_r2sG w))
theorem Sd11_8_SD_eq (s j : Nat) :
    Sd11_8_SD s j = (Sd11_8_SS s j).map (fun w => (w, projBit Sd11_8_r1sG w, projBit Sd11_8_r2sG w)) := rfl
def Sd11_8_htAt (s i : Nat) : Nat := hk 0 (Sd11_8_SS s i)
def Sd11_8_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd11_8_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd11_8_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3, 3, 4]
  | _ => []
def Sd11_8_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2]
  | _ => []
def Sd11_8_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd11_8_btT : Nat → Nat → List Nat
  | 3 => Sd11_8_btT_L3
  | 4 => Sd11_8_btT_L4
  | 5 => Sd11_8_btT_L5
  | 6 => Sd11_8_btT_L6
  | _ => fun _ => []
def Sd11_8_btAt (s b : Nat) : Nat := (Sd11_8_btT s (b / 64)).getD (b % 64) 0
def Sd11_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd11_8_htAt s) (Sd11_8_NN s) h1 4 (Sd11_8_btAt s (h1 % Sd11_8_BM s))
def Sd11_8_idx (s : Nat) (zs : List Nat) : Nat := Sd11_8_idxH s (hk 0 zs)
def Sd11_8_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (2, 0)]
  | _ => []
def Sd11_8_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd11_8_cpT_L2 : Nat → List Nat
  | 0 => [172463072215040]
  | _ => []
def Sd11_8_cpT_L3 : Nat → List Nat
  | 0 => [24636787064833, 34495168708609, 82242840428546, 89764048863232]
  | _ => []
def Sd11_8_cpT_L4 : Nat → List Nat
  | 0 => [14782072225793, 38659315662849, 41846233825280, 10685471326208, 37074687950850, 50241816887297, 54709450375168, 26008385224704]
  | _ => []
def Sd11_8_cpT_L5 : Nat → List Nat
  | 0 => [96648289189889, 136773626036224]
  | _ => []
def Sd11_8_cpT : Nat → Nat → List Nat
  | 2 => Sd11_8_cpT_L2
  | 3 => Sd11_8_cpT_L3
  | 4 => Sd11_8_cpT_L4
  | 5 => Sd11_8_cpT_L5
  | _ => fun _ => []
def Sd11_8_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_8_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 3, 4]
  | _ => []
def Sd11_8_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 3, 4, 7, 8]
  | _ => []
def Sd11_8_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd11_8_cbT : Nat → Nat → List Nat
  | 2 => Sd11_8_cbT_L2
  | 3 => Sd11_8_cbT_L3
  | 4 => Sd11_8_cbT_L4
  | 5 => Sd11_8_cbT_L5
  | _ => fun _ => []
def Sd11_8_cbAt (s b : Nat) : Nat := (Sd11_8_cbT s (b / 64)).getD (b % 64) 0
def Sd11_8_cpAt (s i : Nat) : Nat := (Sd11_8_cpT s (i / 64)).getD (i % 64) 0
def Sd11_8_cvAt (k : Nat) : Nat :=
  let e := (Sd11_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd11_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d15_8 roots_d15_8 4 s ws hint
  | 1 => checkCutEntry dom_d43_8 roots_d43_8 4 s ws hint
  | 2 => checkCutEntry dom_d75_8 roots_d75_8 4 s ws hint
  | _ => false
def Sd11_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd11_8_cpAt s) (fun k => Sd11_8_checkCutByIdx s ws (Sd11_8_cvAt k)) (h1 / Sd11_8_CM s) 12
    (Sd11_8_cbAt s (h1 % Sd11_8_CM s)) (Sd11_8_cbAt s (h1 % Sd11_8_CM s + 1))
def Sd11_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd11_8_cutHitH s (hk 0 ws) ws
theorem Sd11_8_cutHitH_sound {u ys} (h : Sd11_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d11_8 Sd11_8_goalM u ys := by
  unfold Sd11_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd11_8_checkCutByIdx u ys (Sd11_8_cvAt k) = true := hk1
  unfold Sd11_8_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_8 _ hc
  · contradiction
theorem Sd11_8_cutHit_sound {u ys} (h : Sd11_8_cutHit u ys = true) : ¬ RunD dom_d11_8 Sd11_8_goalM u ys := Sd11_8_cutHitH_sound h
def Sd11_8_symsG : List (List (Nat × Nat)) := []
theorem Sd11_8_symsG_ok : Sd11_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d11_8 == dom_d11_8) && (applyMoves ms Sd11_8_goalM == Sd11_8_goalM)) = true := by decide +kernel
def Sd11_8_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (2, 3, 18446744069414584320, 32), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd11_8_xsG : List Nat := [(1152939097061330944 * 18446744073709551616 + 1152939097061330944), (1224979098929987584 * 18446744073709551616 + 1224979098929987584), (1224997790342447104 * 18446744073709551616 + 1224997790342447104), (1224997790627664128 * 18446744073709551616 + 0)]
def Sd11_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd11_8_symsG cz (hk 0 cz)
def Sd11_8_oriC (zs : List Nat) : List Nat := capply dom_d11_8 Sd11_8_goalM (csel (ckeys Sd11_8_xsG Sd11_8_goalM zs) Sd11_8_netG) zs
def Sd11_8_ori (zs : List Nat) : List Nat := Sd11_8_oriP (Sd11_8_oriC zs)
theorem Sd11_8_ori_ok {u ys} (h : RunD dom_d11_8 Sd11_8_goalM u ys) : RunD dom_d11_8 Sd11_8_goalM u (Sd11_8_ori ys) :=
  pickMin_runD 0 (Sd11_8_oriC ys) (capply_runD (csel (ckeys Sd11_8_xsG Sd11_8_goalM ys) Sd11_8_netG) ys h) Sd11_8_symsG (Sd11_8_oriC ys) (hk 0 (Sd11_8_oriC ys)) Sd11_8_symsG_ok (capply_runD (csel (ckeys Sd11_8_xsG Sd11_8_goalM ys) Sd11_8_netG) ys h)
def Sd11_8_Z (s : Nat) := bar dom_d11_8 Sd11_8_goalM Sd11_8_pairsG Sd11_8_r1sG Sd11_8_r2sG Sd11_8_mpG Sd11_8_SD Sd11_8_SS Sd11_8_NN Sd11_8_htAt Sd11_8_idxH Sd11_8_ori 0 Sd11_8_pool6G Sd11_8_cutHitH s
theorem Sd11_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd11_8_Z 0 i = true := by omega
theorem Sd11_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd11_8_Z 1 i = true := by omega
theorem Sd11_8_z2 : ∀ i, 0 ≤ i → i < 0 → Sd11_8_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd11_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd11_8_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_8_z4 : ∀ i, 0 ≤ i → i < 4 → Sd11_8_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd11_8_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_8_z5 : ∀ i, 0 ≤ i → i < 3 → Sd11_8_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd11_8_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_8_z6 : ∀ i, 0 ≤ i → i < 1 → Sd11_8_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd11_8_Z 6) 1 0 = true)
theorem Sd11_8_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd11_8_NN s, Sd11_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd11_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_8_z6 i (Nat.zero_le i) hi
def Sd11_8_RootG (s : Nat) : Bool :=
  scr dom_d11_8 Sd11_8_goalM s Sd11_8_pool6G Sd11_8_xsM || Sd11_8_cutHit s (Sd11_8_ori Sd11_8_xsM) || found Sd11_8_SS Sd11_8_NN Sd11_8_idx s (Sd11_8_ori Sd11_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_8_rootChecked : span Sd11_8_RootG 4 3 = true := by decide +kernel
theorem Sd11_8_proper_failG : ∀ zs ∈ Sd11_8_xsM.sublists, zs ≠ Sd11_8_xsM → unorientedCov Sd11_8_pairsG zs = false := by decide +kernel
theorem Sd11_8_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d11_8 Sd11_8_goalM s Sd11_8_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd11_8_rootChecked s hmin (by omega)
  unfold Sd11_8_RootG at hr
  rw [scr_no Sd11_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd11_8_cutHit_sound hcut (Sd11_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd11_8_SD_eq (by decide +kernel) Sd11_8_ori_ok Sd11_8_cutHitH_sound Sd11_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd11_8_ori_ok h))
theorem Sd11_8_noCircuit : Lower dom_d11_8 roots_d11_8 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd11_8_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd11_8_proper_failG Sd11_8_noRunFull
theorem low_d11_8 : Lower dom_d11_8 roots_d11_8 goalT 7 := Sd11_8_noCircuit

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1224997790627664128 * 18446744073709551616 + 1224997790627664128), 20, 28)] (by decide +kernel) (by decide +kernel) low_d11_8

def dom_d9_8 : Nat := (6124988953138320640 * 18446744073709551616 + 6124988953138320640)
set_option maxRecDepth 100000 in
def roots_d9_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_8 : Lower dom_d9_8 roots_d9_8 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 4899991162510656512), 40, 42)] (by decide +kernel) (by decide +kernel) low_d11_8

def dom_d27_8 : Nat := (18691697676544 * 18446744073709551616 + 18691697676544)
set_option maxRecDepth 100000 in
def roots_d27_8 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d27_8 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12)]
theorem lowT_d27_8 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d27_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d27_8 : Lower dom_d27_8 roots_d27_8 goalT 4 :=
  lower_iso isoMv_d27_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d27_8

def dom_d19_0 : Nat := (18764712120593 * 18446744073709551616 + 18764712120593)
set_option maxRecDepth 100000 in
def roots_d19_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_0 : Lower dom_d19_0 roots_d19_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18691697676544 * 18446744073709551616 + 18691697676544), 68, 76)] (by decide +kernel) (by decide +kernel) low_d27_8

def dom_d29_0 : Nat := (21474836485 * 18446744073709551616 + 21474836485)
set_option maxRecDepth 100000 in
def roots_d29_0 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd29_0_pairsG : List (Nat × Nat) := [(2, 34), (2, 66), (32, 34), (32, 96), (64, 66), (64, 96)]
set_option maxRecDepth 100000 in
def Sd29_0_r1sG : List Nat := [2, 2, 32, 32, 64, 64]
set_option maxRecDepth 100000 in
def Sd29_0_r2sG : List Nat := [34, 66, 34, 96, 66, 96]
def Sd29_0_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd29_0_pool6G : List Nat := []
def Sd29_0_xsM : List Nat := roots_d29_0.map (· &&& dom_d29_0)
def Sd29_0_goalM : Nat := goalT &&& dom_d29_0
def Sd29_0_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd29_0_dictT : Nat → List Nat
  | 0 => [(17179869188 * 18446744073709551616 + 17179869188), (21474836480 * 18446744073709551616 + 21474836480), (21474836485 * 18446744073709551616 + 0)]
  | _ => []
def Sd29_0_wireAt (i : Nat) : Nat := (Sd29_0_dictT (i / 64)).getD (i % 64) 0
def Sd29_0_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd29_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd29_0_stT : Nat → Nat → List (List Nat)
  | 2 => Sd29_0_stT_L2
  | 3 => Sd29_0_stT_L3
  | _ => fun _ => []
def Sd29_0_SS (s j : Nat) : List Nat := ((Sd29_0_stT s (j / 64)).getD (j % 64) []).map Sd29_0_wireAt
def Sd29_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd29_0_SS s j).map (fun w => (w, projBit Sd29_0_r1sG w, projBit Sd29_0_r2sG w))
theorem Sd29_0_SD_eq (s j : Nat) :
    Sd29_0_SD s j = (Sd29_0_SS s j).map (fun w => (w, projBit Sd29_0_r1sG w, projBit Sd29_0_r2sG w)) := rfl
def Sd29_0_htAt (s i : Nat) : Nat := hk 0 (Sd29_0_SS s i)
def Sd29_0_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd29_0_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd29_0_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd29_0_btT : Nat → Nat → List Nat
  | 2 => Sd29_0_btT_L2
  | 3 => Sd29_0_btT_L3
  | _ => fun _ => []
def Sd29_0_btAt (s b : Nat) : Nat := (Sd29_0_btT s (b / 64)).getD (b % 64) 0
def Sd29_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd29_0_htAt s) (Sd29_0_NN s) h1 4 (Sd29_0_btAt s (h1 % Sd29_0_BM s))
def Sd29_0_idx (s : Nat) (zs : List Nat) : Nat := Sd29_0_idxH s (hk 0 zs)
def Sd29_0_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd29_0_CM : Nat → Nat
  | _ => 1
def Sd29_0_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd29_0_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd29_0_cbAt (s b : Nat) : Nat := (Sd29_0_cbT s (b / 64)).getD (b % 64) 0
def Sd29_0_cpAt (s i : Nat) : Nat := (Sd29_0_cpT s (i / 64)).getD (i % 64) 0
def Sd29_0_cvAt (k : Nat) : Nat :=
  let e := (Sd29_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd29_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd29_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd29_0_cpAt s) (fun k => Sd29_0_checkCutByIdx s ws (Sd29_0_cvAt k)) (h1 / Sd29_0_CM s) 12
    (Sd29_0_cbAt s (h1 % Sd29_0_CM s)) (Sd29_0_cbAt s (h1 % Sd29_0_CM s + 1))
def Sd29_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd29_0_cutHitH s (hk 0 ws) ws
theorem Sd29_0_cutHitH_sound {u ys} (h : Sd29_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d29_0 Sd29_0_goalM u ys := by
  unfold Sd29_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd29_0_checkCutByIdx u ys (Sd29_0_cvAt k) = true := hk1
  unfold Sd29_0_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd29_0_cutHit_sound {u ys} (h : Sd29_0_cutHit u ys = true) : ¬ RunD dom_d29_0 Sd29_0_goalM u ys := Sd29_0_cutHitH_sound h
def Sd29_0_symsG : List (List (Nat × Nat)) := []
theorem Sd29_0_symsG_ok : Sd29_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d29_0 == dom_d29_0) && (applyMoves ms Sd29_0_goalM == Sd29_0_goalM)) = true := by decide +kernel
def Sd29_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30), (1, 2, 18446744069414584320, 32), (0, 1, (3435973836 * 18446744073709551616 + 3435973836), 30)]
set_option maxRecDepth 100000 in
def Sd29_0_xsG : List Nat := [(17179869188 * 18446744073709551616 + 17179869188), (21474836480 * 18446744073709551616 + 21474836480), (21474836485 * 18446744073709551616 + 0)]
def Sd29_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd29_0_symsG cz (hk 0 cz)
def Sd29_0_oriC (zs : List Nat) : List Nat := capply dom_d29_0 Sd29_0_goalM (csel (ckeys Sd29_0_xsG Sd29_0_goalM zs) Sd29_0_netG) zs
def Sd29_0_ori (zs : List Nat) : List Nat := Sd29_0_oriP (Sd29_0_oriC zs)
theorem Sd29_0_ori_ok {u ys} (h : RunD dom_d29_0 Sd29_0_goalM u ys) : RunD dom_d29_0 Sd29_0_goalM u (Sd29_0_ori ys) :=
  pickMin_runD 0 (Sd29_0_oriC ys) (capply_runD (csel (ckeys Sd29_0_xsG Sd29_0_goalM ys) Sd29_0_netG) ys h) Sd29_0_symsG (Sd29_0_oriC ys) (hk 0 (Sd29_0_oriC ys)) Sd29_0_symsG_ok (capply_runD (csel (ckeys Sd29_0_xsG Sd29_0_goalM ys) Sd29_0_netG) ys h)
def Sd29_0_Z (s : Nat) := bar dom_d29_0 Sd29_0_goalM Sd29_0_pairsG Sd29_0_r1sG Sd29_0_r2sG Sd29_0_mpG Sd29_0_SD Sd29_0_SS Sd29_0_NN Sd29_0_htAt Sd29_0_idxH Sd29_0_ori 0 Sd29_0_pool6G Sd29_0_cutHitH s
theorem Sd29_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd29_0_Z 0 i = true := by omega
theorem Sd29_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd29_0_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_0_z2 : ∀ i, 0 ≤ i → i < 1 → Sd29_0_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd29_0_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd29_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd29_0_Z 3) 1 0 = true)
theorem Sd29_0_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd29_0_NN s, Sd29_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd29_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd29_0_z3 i (Nat.zero_le i) hi
def Sd29_0_RootG (s : Nat) : Bool :=
  scr dom_d29_0 Sd29_0_goalM s Sd29_0_pool6G Sd29_0_xsM || Sd29_0_cutHit s (Sd29_0_ori Sd29_0_xsM) || found Sd29_0_SS Sd29_0_NN Sd29_0_idx s (Sd29_0_ori Sd29_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd29_0_rootChecked : span Sd29_0_RootG 2 2 = true := by decide +kernel
theorem Sd29_0_proper_failG : ∀ zs ∈ Sd29_0_xsM.sublists, zs ≠ Sd29_0_xsM → unorientedCov Sd29_0_pairsG zs = false := by decide +kernel
theorem Sd29_0_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d29_0 Sd29_0_goalM s Sd29_0_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd29_0_rootChecked s hmin (by omega)
  unfold Sd29_0_RootG at hr
  rw [scr_no Sd29_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd29_0_cutHit_sound hcut (Sd29_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd29_0_SD_eq (by decide +kernel) Sd29_0_ori_ok Sd29_0_cutHitH_sound Sd29_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd29_0_ori_ok h))
theorem Sd29_0_noCircuit : Lower dom_d29_0 roots_d29_0 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd29_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd29_0_proper_failG Sd29_0_noRunFull
theorem low_d29_0 : Lower dom_d29_0 roots_d29_0 goalT 4 := Sd29_0_noCircuit

def dom_d25_8 : Nat := (93458488382720 * 18446744073709551616 + 93458488382720)
set_option maxRecDepth 100000 in
def roots_d25_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_8 : Lower dom_d25_8 roots_d25_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((74766790706176 * 18446744073709551616 + 74766790706176), 40, 42)] (by decide +kernel) (by decide +kernel) low_d27_8

def dom_d17_0 : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
set_option maxRecDepth 100000 in
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_0_pairsG : List (Nat × Nat) := [(2, 34), (2, 66), (4, 36), (6, 38), (6, 70), (10, 42), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (32, 34), (32, 36), (32, 96), (40, 42), (40, 44), (40, 104), (64, 66), (64, 96), (68, 70), (68, 76), (68, 100), (72, 74), (72, 76), (72, 104)]
set_option maxRecDepth 100000 in
def Sd17_0_r1sG : List Nat := [2, 2, 4, 6, 6, 10, 10, 12, 12, 14, 14, 32, 32, 32, 40, 40, 40, 64, 64, 68, 68, 68, 72, 72, 72]
set_option maxRecDepth 100000 in
def Sd17_0_r2sG : List Nat := [34, 66, 36, 38, 70, 42, 74, 44, 76, 46, 78, 34, 36, 96, 42, 44, 104, 66, 96, 70, 76, 100, 74, 76, 104]
def Sd17_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd17_0_pool6G : List Nat := []
def Sd17_0_xsM : List Nat := roots_d17_0.map (· &&& dom_d17_0)
def Sd17_0_goalM : Nat := goalT &&& dom_d17_0
def Sd17_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd17_0_dictT : Nat → List Nat
  | 0 => [(88304527626320 * 18446744073709551616 + 88304527626320), (93458488382720 * 18446744073709551616 + 93458488382720), (93823560598596 * 18446744073709551616 + 75058848482372), (93823560602965 * 18446744073709551616 + 93823560581120), (93823560581120 * 18446744073709551616 + 93823560581120), (93823560602965 * 18446744073709551616 + 0), (75058848482372 * 18446744073709551616 + 75058848482372), (93823560581120 * 18446744073709551616 + 0), (93823560601680 * 18446744073709551616 + 88304527626320), 93823560602965, (21845 * 18446744073709551616 + 21845)]
  | _ => []
def Sd17_0_wireAt (i : Nat) : Nat := (Sd17_0_dictT (i / 64)).getD (i % 64) 0
def Sd17_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd17_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 2, 5], [6, 0, 1, 7, 3], [6, 1, 4, 8, 5]]
  | _ => []
def Sd17_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[6, 0, 1, 4, 5, 3], [9, 6, 0, 1, 4], [6, 0, 1, 7, 4, 5], [10, 6, 0, 1, 5], [9, 6, 0, 1, 4, 5], [10, 6, 0, 1, 4, 5]]
  | _ => []
def Sd17_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[6, 0, 1, 4, 5]]
  | _ => []
def Sd17_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd17_0_stT_L3
  | 4 => Sd17_0_stT_L4
  | 5 => Sd17_0_stT_L5
  | 6 => Sd17_0_stT_L6
  | _ => fun _ => []
def Sd17_0_SS (s j : Nat) : List Nat := ((Sd17_0_stT s (j / 64)).getD (j % 64) []).map Sd17_0_wireAt
def Sd17_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_0_SS s j).map (fun w => (w, projBit Sd17_0_r1sG w, projBit Sd17_0_r2sG w))
theorem Sd17_0_SD_eq (s j : Nat) :
    Sd17_0_SD s j = (Sd17_0_SS s j).map (fun w => (w, projBit Sd17_0_r1sG w, projBit Sd17_0_r2sG w)) := rfl
def Sd17_0_htAt (s i : Nat) : Nat := hk 0 (Sd17_0_SS s i)
def Sd17_0_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd17_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 3]
  | _ => []
def Sd17_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 2, 2, 2, 3, 5, 6]
  | _ => []
def Sd17_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_0_btT : Nat → Nat → List Nat
  | 3 => Sd17_0_btT_L3
  | 4 => Sd17_0_btT_L4
  | 5 => Sd17_0_btT_L5
  | 6 => Sd17_0_btT_L6
  | _ => fun _ => []
def Sd17_0_btAt (s b : Nat) : Nat := (Sd17_0_btT s (b / 64)).getD (b % 64) 0
def Sd17_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_0_htAt s) (Sd17_0_NN s) h1 4 (Sd17_0_btAt s (h1 % Sd17_0_BM s))
def Sd17_0_idx (s : Nat) (zs : List Nat) : Nat := Sd17_0_idxH s (hk 0 zs)
def Sd17_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (1, 0), (0, 0)]
  | _ => []
def Sd17_0_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd17_0_cpT_L4 : Nat → List Nat
  | 0 => [22426816479233, 47568756146177, 4640199475200, 67310970011650, 13089846394880, 40088165482497, 45522902253570]
  | _ => []
def Sd17_0_cpT_L5 : Nat → List Nat
  | 0 => [4144547102721, 4380162719746, 8924689268737, 15018354409473, 8864418430978, 8379788886017, 16681837527041, 4987534442497, 8011155701762, 9263418834946, 12188303032322, 14018314698753, 12852186972161, 16827742486530, 9459932528641, 393625796609, 13287497334786, 3499896537090, 10536499871746, 927570395138, 947931774977, 9589650030593, 11501137559553, 8108883116033, 11286833922048, 6207263670274, 7894579478529, 10884328652802, 2962307547137, 7772417097730]
  | _ => []
def Sd17_0_cpT : Nat → Nat → List Nat
  | 4 => Sd17_0_cpT_L4
  | 5 => Sd17_0_cpT_L5
  | _ => fun _ => []
def Sd17_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 7]
  | _ => []
def Sd17_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 4, 5, 7, 10, 12, 12, 14, 15, 17, 19, 19, 19, 23, 25, 28, 30]
  | _ => []
def Sd17_0_cbT : Nat → Nat → List Nat
  | 4 => Sd17_0_cbT_L4
  | 5 => Sd17_0_cbT_L5
  | _ => fun _ => []
def Sd17_0_cbAt (s b : Nat) : Nat := (Sd17_0_cbT s (b / 64)).getD (b % 64) 0
def Sd17_0_cpAt (s i : Nat) : Nat := (Sd17_0_cpT s (i / 64)).getD (i % 64) 0
def Sd17_0_cvAt (k : Nat) : Nat :=
  let e := (Sd17_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_0 roots_d19_0 5 s ws hint
  | 1 => checkCutEntry dom_d29_0 roots_d29_0 4 s ws hint
  | 2 => checkCutEntry dom_d25_8 roots_d25_8 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d29_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_8 _ hc
  · contradiction
theorem Sd17_0_cutHit_sound {u ys} (h : Sd17_0_cutHit u ys = true) : ¬ RunD dom_d17_0 Sd17_0_goalM u ys := Sd17_0_cutHitH_sound h
def Sd17_0_symsG : List (List (Nat × Nat)) := []
theorem Sd17_0_symsG_ok : Sd17_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_0 == dom_d17_0) && (applyMoves ms Sd17_0_goalM == Sd17_0_goalM)) = true := by decide +kernel
def Sd17_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd17_0_xsG : List Nat := []
def Sd17_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_0_symsG cz (hk 0 cz)
def Sd17_0_oriC (zs : List Nat) : List Nat := capply dom_d17_0 Sd17_0_goalM (csel (ckeys Sd17_0_xsG Sd17_0_goalM zs) Sd17_0_netG) zs
def Sd17_0_ori (zs : List Nat) : List Nat := Sd17_0_oriP (Sd17_0_oriC zs)
theorem Sd17_0_ori_ok {u ys} (h : RunD dom_d17_0 Sd17_0_goalM u ys) : RunD dom_d17_0 Sd17_0_goalM u (Sd17_0_ori ys) :=
  pickMin_runD 0 (Sd17_0_oriC ys) (capply_runD (csel (ckeys Sd17_0_xsG Sd17_0_goalM ys) Sd17_0_netG) ys h) Sd17_0_symsG (Sd17_0_oriC ys) (hk 0 (Sd17_0_oriC ys)) Sd17_0_symsG_ok (capply_runD (csel (ckeys Sd17_0_xsG Sd17_0_goalM ys) Sd17_0_netG) ys h)
def Sd17_0_Z (s : Nat) := bar dom_d17_0 Sd17_0_goalM Sd17_0_pairsG Sd17_0_r1sG Sd17_0_r2sG Sd17_0_mpG Sd17_0_SD Sd17_0_SS Sd17_0_NN Sd17_0_htAt Sd17_0_idxH Sd17_0_ori 0 Sd17_0_pool6G Sd17_0_cutHitH s
theorem Sd17_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_0_Z 0 i = true := by omega
theorem Sd17_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_0_Z 1 i = true := by omega
theorem Sd17_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd17_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd17_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd17_0_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_0_z4 : ∀ i, 0 ≤ i → i < 3 → Sd17_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd17_0_Z 4) 3 0 = true)
theorem Sd17_0_z5_0 : span (Sd17_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd17_0_z5_1 : span (Sd17_0_Z 5) 2 4 = true := by decide +kernel
theorem Sd17_0_z5 : ∀ i, 0 ≤ i → i < 6 → Sd17_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd17_0_z5_0 i (by omega) (by omega) else span_ok Sd17_0_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd17_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd17_0_Z 6) 1 0 = true)
theorem Sd17_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd17_0_NN s, Sd17_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_0_z6 i (Nat.zero_le i) hi
def Sd17_0_RootG (s : Nat) : Bool :=
  scr dom_d17_0 Sd17_0_goalM s Sd17_0_pool6G Sd17_0_xsM || Sd17_0_cutHit s (Sd17_0_ori Sd17_0_xsM) || found Sd17_0_SS Sd17_0_NN Sd17_0_idx s (Sd17_0_ori Sd17_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_0_rootChecked : span Sd17_0_RootG 3 4 = true := by decide +kernel
theorem Sd17_0_proper_failG : ∀ zs ∈ Sd17_0_xsM.sublists, zs ≠ Sd17_0_xsM → unorientedCov Sd17_0_pairsG zs = false := by decide +kernel
theorem Sd17_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d17_0 Sd17_0_goalM s Sd17_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_0_rootChecked s hmin (by omega)
  unfold Sd17_0_RootG at hr
  rw [scr_no Sd17_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_0_cutHit_sound hcut (Sd17_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_0_SD_eq (by decide +kernel) Sd17_0_ori_ok Sd17_0_cutHitH_sound Sd17_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_0_ori_ok h))
theorem Sd17_0_noCircuit : Lower dom_d17_0 roots_d17_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd17_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd17_0_proper_failG Sd17_0_noRunFull
theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 7 := Sd17_0_noCircuit

def dom_d39_4 : Nat := (269488144 * 18446744073709551616 + 269488144)
set_option maxRecDepth 100000 in
def roots_d39_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_4 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d39_4 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d39_4 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d39_4 : Lower dom_d39_4 roots_d39_4 goalT 4 :=
  lower_iso isoMv_d39_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_4

def dom_d7_4 : Nat := (1157442765409226768 * 18446744073709551616 + 1157442765409226768)
set_option maxRecDepth 100000 in
def roots_d7_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_4 : Lower dom_d7_4 roots_d7_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765139738624 * 18446744073709551616 + 1157442765139738624), 4, 36)] (by decide +kernel) (by decide +kernel) low_d39_4

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 68, 70)] (by decide +kernel) (by decide +kernel) low_d7_4

def dom_d37_4 : Nat := (1347440720 * 18446744073709551616 + 1347440720)
set_option maxRecDepth 100000 in
def roots_d37_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_4 : Lower dom_d37_4 roots_d37_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1077952576 * 18446744073709551616 + 1077952576), 68, 70)] (by decide +kernel) (by decide +kernel) low_d39_4

def dom_d67_0 : Nat := 1229782938247303441
set_option maxRecDepth 100000 in
def roots_d67_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_0 : Lower dom_d67_0 roots_d67_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(1224997790627664128, 20, 28)] (by decide +kernel) (by decide +kernel) low_d75_8

def dom_d65_0 : Nat := 6148914691236517205
set_option maxRecDepth 100000 in
def roots_d65_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_0 : Lower dom_d65_0 roots_d65_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4919131752989213764, 32, 34)] (by decide +kernel) (by decide +kernel) low_d67_0

def dom_d15_0 : Nat := (281479271743489 * 18446744073709551616 + 281479271743489)
set_option maxRecDepth 100000 in
def roots_d15_0 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_0 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d15_0 : Lower dom_d29_0 roots_d29_0 (applyMoves isoMv_d15_0 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d29_0
theorem low_d15_0 : Lower dom_d15_0 roots_d15_0 goalT 4 :=
  lower_iso isoMv_d15_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_0

def dom_d11_0 : Nat := (4785147619639313 * 18446744073709551616 + 4785147619639313)
set_option maxRecDepth 100000 in
def roots_d11_0 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_0 : Lower dom_d11_0 roots_d11_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4503668347895824 * 18446744073709551616 + 4503668347895824), 32, 36)] (by decide +kernel) (by decide +kernel) low_d15_0

def dom_d35_0 : Nat := (286331153 * 18446744073709551616 + 286331153)
set_option maxRecDepth 100000 in
def roots_d35_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_0 : Lower dom_d35_0 roots_d35_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((269488144 * 18446744073709551616 + 269488144), 24, 28)] (by decide +kernel) (by decide +kernel) low_d39_4

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(2, 34), (2, 66), (4, 36), (6, 38), (6, 70), (10, 42), (10, 74), (12, 28), (12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (16, 48), (16, 80), (18, 50), (18, 82), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 34), (32, 36), (32, 48), (32, 96), (40, 42), (40, 44), (40, 56), (40, 104), (64, 66), (64, 80), (64, 96), (68, 70), (68, 76), (68, 84), (68, 100), (72, 74), (72, 76), (72, 88), (72, 104)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [2, 2, 4, 6, 6, 10, 10, 12, 12, 12, 14, 14, 14, 16, 16, 18, 18, 20, 20, 20, 22, 22, 22, 24, 24, 24, 26, 26, 26, 32, 32, 32, 32, 40, 40, 40, 40, 64, 64, 64, 68, 68, 68, 68, 72, 72, 72, 72]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [34, 66, 36, 38, 70, 42, 74, 28, 44, 76, 30, 46, 78, 48, 80, 50, 82, 28, 52, 84, 30, 54, 86, 28, 56, 88, 30, 58, 90, 34, 36, 48, 96, 42, 44, 56, 104, 66, 80, 96, 70, 76, 84, 100, 74, 76, 88, 104]
def Sd1_0_mpG : Nat := 2 ^ 48 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 2 => 2
  | 3 => 15
  | 4 => 48
  | 5 => 105
  | 6 => 196
  | 7 => 112
  | 8 => 18
  | 9 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(4919131752989213764 * 18446744073709551616 + 4919131752989213764), (6148914691236515840 * 18446744073709551616 + 6148909172203520000), (6148914691236517205 * 18446744073709551616 + 6148914691147059200), (5787213827046133840 * 18446744073709551616 + 5787213827046113280), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148914691236512836 * 18446744073709551616 + 6148895925092745216), (5787213827046133840 * 18446744073709551616 + 5787213827046133840), (6148914691236517205 * 18446744073709551616 + 6148914691236495360), (6148895926524396612 * 18446744073709551616 + 6148895926524396612), (6148914691147059200 * 18446744073709551616 + 6148820867586457600), (6148914691236517205 * 18446744073709551616 + 6148914689804861440), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148914691147059200 * 18446744073709551616 + 5787213825698693120), (6148914691236512836 * 18446744073709551616 + 6148895926524396612), (6148909172203520000 * 18446744073709551616 + 6148909172203520000), (6148914691147059200 * 18446744073709551616 + 0), (6124988953138320640 * 18446744073709551616 + 6124988953138298880), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (6148914691236515840 * 18446744073709551616 + 6148820867675914240), (6148914691147059200 * 18446744073709551616 + 6148914691147059200), (6148914691218625604 * 18446744073709551616 + 4919131752989213764), (6148914691236517205 * 18446744073709551616 + 5787213825698693120), (6148895926524396612 * 18446744073709551616 + 6148895925092745216), (6148914689804861440 * 18446744073709551616 + 0), (6148914691152302160 * 18446744073709551616 + 6148909172119326800), (6148914691230946560 * 18446744073709551616 + 6148914691230924800), (6148914691236517205 * 18446744073709551616 + 0), (6148914691218625604 * 18446744073709551616 + 6076574518128952388), (6148914690950186052 * 18446744073709551616 + 4919131753275544917), (6148914690950186052 * 18446744073709551616 + 4919131752989213764), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (89458005 * 18446744073709551616 + 89458005), 361700865537824085, 6148914691236517205, (6148914691236495360 * 18446744073709551616 + 6148820867675914240), (5787213825788151125 * 18446744073709551616 + 5787213825788151125), (6148914691236512836 * 18446744073709551616 + 6148895926238069828), (6148914689804861440 * 18446744073709551616 + 6148820866244280320), (6124988953138320640 * 18446744073709551616 + 6124895494649937920), (6148914691236517205 * 18446744073709551616 + 6148820867675914240), (6148914691236495360 * 18446744073709551616 + 6148914691236495360), (6148914690950186052 * 18446744073709551616 + 6148895926238069828), (4919131752989213764 * 18446744073709551616 + 4919131753275544917), (5764695485306654720 * 18446744073709551616 + 5764695485306654720), 1431655765, (6148895926524396612 * 18446744073709551616 + 6148895926524400981), (6072070850050544708 * 18446744073709551616 + 6072070850050544708), (6148914691236495360 * 18446744073709551616 + 0), (6148914691152302160 * 18446744073709551616 + 6148820867591700480), (21845 * 18446744073709551616 + 93823560602965), (6148913587429921876 * 18446744073709551616 + 6148913587429921876), (6148914691236517205 * 18446744073709551616 + 6148895926524396612), (5787213827046133840 * 18446744073709551616 + 5787213825698693120), (4919131752989213764 * 18446744073709551616 + 6076574518398440532), (4919131752989213764 * 18446744073709551616 + 4919131752989218133), (6148914691236517205 * 18446744073709551616 + 5764695485306654720), (6148914691236517205 * 18446744073709551616 + 5787213827046133840), (6076574518128952388 * 18446744073709551616 + 6076574518128952388), (6148914689804861440 * 18446744073709551616 + 1431655765), 93823560602965, (6148914691236495360 * 18446744073709551616 + 6148820866244280320), (6148914691236512836 * 18446744073709551616 + 6148914691236512836), (93823560602965 * 18446744073709551616 + 93823560602965), (6148914691236517205 * 18446744073709551616 + 6148909172203540560)]
  | 1 => [(1431655765 * 18446744073709551616 + 1431655765), (6148914691236512836 * 18446744073709551616 + 4919131752989213764), (5764695485306654720 * 18446744073709551616 + 5764701347937015125), (18764712120593 * 18446744073709551616 + 18764712120593), (1431655765 * 18446744073709551616 + 1431633920), 6148914691236495360, (6124988953054433280 * 18446744073709551616 + 6124988953054433280), (1426085120 * 18446744073709551616 + 1426085120), (384219205929862485 * 18446744073709551616 + 384219205929862485), (6148914689804861440 * 18446744073709551616 + 6148914689804883285), 18764712120593, (361700864190383365 * 18446744073709551616 + 361700864190383365), (6148914691152302160 * 18446744073709551616 + 6148914691152302160), (6124988953138320640 * 18446744073709551616 + 6124970261440644096), (6148914691236517205 * 18446744073709551616 + 6148914691236512836), (21845 * 18446744073709551616 + 21845), 5787213827046133840, (84215045 * 18446744073709551616 + 1431655765), (6124983455580180480 * 18446744073709551616 + 6124983455580180480), 21845, (6148914691236517205 * 18446744073709551616 + 21845), (4369 * 18446744073709551616 + 4369), (6148909172203540560 * 18446744073709551616 + 6148909172203540560), (6148914691152302160 * 18446744073709551616 + 5787213827046133840), 6148914691152302160, (6124988953138320640 * 18446744073709551616 + 5764695485306654720), (6148820867675914240 * 18446744073709551616 + 6148820867675936085), 384219205929862485, (6148914691236515840 * 18446744073709551616 + 6148914691236515840), (5787213827046133840 * 18446744073709551616 + 0), (1431655765 * 18446744073709551616 + 0), (6148914691152302160 * 18446744073709551616 + 6148914689804861440), 6148914689804861440]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2], [3, 4, 5]]
  | _ => []
def Sd1_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[6, 4, 5, 7], [6, 8, 9, 10], [0, 11, 12, 2], [3, 4, 13, 10], [0, 14, 15, 2], [6, 16, 13, 10], [0, 17, 18, 2], [11, 19, 20, 21], [3, 4, 22, 23], [0, 19, 1, 21], [8, 24, 25, 26], [14, 19, 20, 26], [0, 19, 18, 21], [11, 19, 27, 21], [0, 19, 1, 26]]
  | _ => []
def Sd1_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[6, 4, 11, 28, 10], [3, 4, 11, 29, 10], [0, 11, 12, 19, 21], [0, 6, 30, 18, 2], [31, 0, 11, 21], [32, 0, 11, 19], [0, 17, 19, 18, 26], [0, 11, 19, 21, 2], [0, 14, 15, 19, 26], [33, 0, 14, 19, 26], [33, 0, 14, 19], [6, 4, 11, 5, 10], [0, 11, 24, 25, 26], [6, 4, 34, 5, 10], [0, 35, 11, 19, 26], [6, 4, 34, 36, 10], [6, 8, 37, 25, 26], [38, 8, 30, 24, 26], [0, 3, 4, 34, 10], [6, 4, 22, 23, 7], [31, 0, 14, 26], [0, 14, 19, 26, 2], [6, 16, 22, 30, 26], [31, 0, 11, 19, 21], [0, 6, 16, 34, 10], [6, 4, 22, 34, 10], [17, 11, 19, 20, 26], [6, 4, 13, 10, 7], [0, 6, 11, 9, 10], [32, 0, 11, 19, 21], [3, 4, 22, 30, 26], [6, 38, 8, 37, 10], [6, 8, 19, 39, 10], [3, 4, 8, 23, 10], [0, 6, 19, 18, 10], [6, 8, 30, 9, 26], [0, 17, 11, 15, 2], [6, 16, 11, 29, 10], [31, 0, 14, 19, 26], [6, 11, 19, 20, 10], [0, 11, 15, 19, 21], [0, 11, 12, 19, 26], [0, 6, 9, 40, 26], [6, 8, 19, 26, 7], [33, 0, 11, 19, 21], [6, 38, 11, 41, 10], [42, 6, 4, 34, 10], [6, 16, 8, 23, 10]]
  | _ => []
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[43, 6, 8, 30, 39, 10], [44, 6, 4, 11, 29, 10], [6, 4, 11, 45, 30, 26], [6, 46, 11, 30, 26, 2], [6, 11, 30, 19, 20, 26], [33, 0, 43, 14, 30], [0, 6, 11, 30, 15, 2], [6, 4, 8, 47, 40, 10], [3, 4, 8, 30, 26, 7], [6, 4, 8, 30, 48, 26], [49, 0, 6, 4, 34, 10], [43, 8, 50, 30, 26, 39], [6, 4, 11, 34, 13, 10], [0, 6, 11, 19, 26, 7], [6, 4, 8, 40, 51, 10], [0, 52, 11, 19, 26, 10], [6, 4, 8, 37, 26, 7], [33, 0, 17, 11, 19, 26], [33, 53, 43, 11, 30], [6, 38, 8, 37, 30, 26], [6, 8, 30, 25, 26, 39], [54, 6, 4, 11, 30, 26], [49, 0, 6, 4, 10], [0, 6, 16, 11, 23, 10], [42, 43, 6, 11, 30, 26], [6, 4, 11, 8, 13, 10], [6, 11, 8, 19, 26, 10], [0, 6, 11, 19, 55, 10], [6, 16, 8, 30, 26, 10], [43, 8, 30, 26, 56, 39], [6, 8, 30, 25, 26], [6, 46, 11, 30, 55, 10], [0, 17, 11, 19, 26, 2], [4, 8, 30, 24, 26, 39], [6, 4, 8, 30, 47, 7], [33, 43, 57, 11, 30], [0, 6, 11, 19, 39, 10], [0, 6, 11, 15, 19, 10], [0, 6, 4, 11, 58, 10], [33, 6, 38, 8, 30], [6, 16, 8, 30, 26, 7], [33, 0, 43, 14, 30, 26], [44, 0, 6, 4, 34, 10], [6, 4, 34, 13, 10], [6, 38, 11, 30, 41, 26], [6, 4, 11, 22, 23, 10], [6, 4, 8, 37, 39, 10], [6, 4, 22, 40, 26, 10], [42, 6, 4, 11, 23, 10], [59, 6, 38, 8, 30, 26], [0, 11, 19, 26, 21], [0, 6, 38, 40, 39, 10], [0, 38, 11, 30, 24, 26], [0, 6, 4, 60, 34, 10], [6, 38, 8, 30, 61, 26], [32, 0, 43, 11, 30, 21], [6, 4, 22, 30, 39, 10], [0, 17, 11, 15, 19, 26], [0, 6, 38, 11, 37, 10], [62, 6, 4, 29, 10], [6, 38, 8, 30, 26, 10], [0, 14, 19, 26], [6, 4, 11, 29, 10, 7], [33, 0, 17, 11, 19]]
  | 1 => [[6, 4, 8, 34, 10], [43, 6, 8, 40, 26, 10], [42, 6, 4, 11, 30, 26], [44, 6, 4, 11, 29], [6, 38, 8, 30, 26, 7], [0, 3, 4, 11, 23, 10], [6, 4, 22, 30, 26, 7], [6, 4, 8, 61, 39, 10], [0, 43, 6, 40, 39, 10], [43, 8, 30, 26, 39, 63], [6, 46, 11, 19, 26, 10], [0, 6, 19, 40, 26, 39], [3, 4, 8, 30, 26, 10], [64, 6, 38, 8, 30, 26], [6, 8, 30, 19, 26, 39], [6, 4, 11, 40, 65, 10], [6, 4, 11, 61, 51, 10], [0, 66, 6, 11, 30, 26], [0, 11, 19, 21], [6, 38, 8, 30, 39, 10], [43, 6, 8, 30, 26, 7], [0, 6, 11, 30, 9, 26], [67, 6, 38, 30, 26], [68, 6, 4, 8, 30, 26], [0, 6, 38, 37, 40, 26], [31, 0, 17, 11, 19, 26], [69, 6, 4, 8, 30, 26], [6, 4, 11, 41, 39, 10], [32, 0, 43, 11, 30], [0, 6, 4, 34, 10, 7], [0, 6, 4, 11, 58], [6, 4, 11, 13, 10], [44, 0, 6, 4, 34], [31, 0, 17, 11, 26], [0, 6, 11, 37, 25, 26], [0, 6, 30, 19, 18, 26], [33, 0, 43, 11, 30, 21], [64, 6, 38, 8, 26], [6, 8, 19, 40, 26], [6, 4, 8, 23, 10, 7], [33, 43, 57, 11, 30, 26]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[64, 67, 6, 4, 11, 26], [0, 6, 4, 40, 26, 39, 10], [33, 6, 4, 8, 30, 40, 26], [43, 57, 11, 30, 26], [49, 0, 6, 4, 30, 34, 26], [33, 0, 6, 70, 11, 30, 26], [0, 6, 11, 30, 15, 19, 26], [0, 43, 11, 30, 26, 56, 39], [33, 71, 0, 6, 11, 30], [43, 6, 11, 8, 30, 26, 10], [49, 0, 6, 4, 11, 30, 26], [31, 0, 6, 11, 30, 19, 26], [71, 64, 62, 0, 6, 26], [64, 6, 4, 8, 40, 26], [33, 0, 6, 4, 11, 30, 21], [0, 6, 4, 11, 30, 48, 26], [64, 72, 0, 6, 11, 26], [33, 0, 6, 4, 14, 30, 26], [0, 6, 11, 30, 25, 26], [0, 6, 4, 11, 30, 73, 26], [62, 0, 43, 30, 26, 56], [74, 6, 4, 11, 8, 30, 26], [64, 6, 4, 8, 30, 26, 39], [33, 75, 4, 11, 8, 30], [64, 0, 6, 38, 11, 26], [0, 6, 38, 11, 30, 26, 7], [33, 0, 17, 4, 11, 76], [6, 77, 11, 8, 30, 26, 51], [0, 6, 4, 30, 47, 40, 39], [69, 0, 6, 4, 11, 30, 26], [32, 0, 6, 4, 11, 30, 21], [6, 4, 11, 8, 30, 26, 78], [6, 4, 30, 34, 13, 26], [6, 4, 8, 30, 47, 40, 26], [42, 6, 4, 11, 30, 26], [43, 6, 11, 8, 30, 61, 26], [33, 43, 6, 46, 11, 30, 26], [79, 0, 43, 6, 11, 30, 26], [0, 43, 6, 11, 30, 39, 10], [79, 6, 4, 8, 30, 40, 26], [6, 46, 11, 30, 19, 26], [6, 4, 8, 37, 30, 26, 39], [0, 43, 6, 11, 30, 55, 10], [6, 4, 11, 29, 10], [32, 0, 6, 4, 11, 30], [33, 64, 62, 0, 6, 4], [64, 62, 75, 0, 4, 26], [0, 43, 6, 30, 40, 26, 39], [33, 0, 43, 17, 11, 30], [6, 4, 11, 22, 30, 26, 10], [0, 6, 4, 11, 34, 10], [64, 43, 6, 46, 11, 26], [0, 4, 11, 30, 24, 26, 39], [6, 4, 11, 30, 34, 13, 26], [80, 33, 0, 43, 11, 30], [81, 0, 6, 4, 11, 30, 26], [0, 6, 4, 40, 39, 10], [33, 0, 6, 82, 11, 30], [64, 62, 0, 43, 6, 26], [83, 0, 6, 4, 11, 30, 26], [33, 0, 6, 70, 11, 30], [6, 38, 8, 30, 26], [6, 4, 8, 40, 26, 10], [0, 6, 11, 19, 40, 26]]
  | 1 => [[33, 6, 4, 8, 30, 39], [59, 0, 43, 6, 11, 30, 26], [42, 6, 4, 11, 30, 26, 10], [33, 0, 6, 4, 14, 30], [64, 0, 6, 38, 11, 30, 26], [43, 11, 8, 50, 30, 26], [6, 4, 8, 30, 26, 39, 10], [0, 6, 11, 30, 19, 26, 39], [0, 6, 4, 34, 10], [59, 6, 4, 8, 30, 26, 39], [0, 6, 4, 11, 30, 26, 84], [85, 6, 4, 11, 8, 30, 26], [31, 0, 43, 6, 11, 30, 26], [6, 4, 11, 30, 13, 26], [33, 67, 6, 4, 11, 30], [0, 43, 11, 30, 26, 39, 63], [33, 6, 57, 4, 11, 30, 26], [62, 0, 6, 30, 19, 26], [0, 6, 38, 11, 37, 30, 26], [0, 6, 16, 11, 30, 26, 10], [62, 6, 4, 30, 29, 26], [6, 4, 8, 30, 26, 56, 39], [43, 6, 11, 8, 30, 26, 51], [33, 6, 4, 8, 30, 40], [75, 4, 8, 30, 40, 26], [6, 4, 8, 30, 26, 7], [71, 64, 6, 11, 8, 26], [6, 4, 11, 30, 41, 26, 39], [33, 72, 0, 6, 11, 30], [6, 4, 8, 30, 76, 26, 39], [0, 6, 38, 11, 30, 39, 10], [6, 46, 11, 30, 26, 55], [0, 6, 4, 30, 40, 39, 10], [6, 4, 8, 50, 30, 26, 39], [33, 0, 43, 11, 86, 30, 26], [0, 3, 4, 11, 30, 26, 10], [62, 0, 6, 4, 23, 10], [0, 43, 11, 30, 26, 21], [75, 4, 8, 30, 26, 39], [0, 6, 38, 30, 40, 26, 39], [6, 4, 8, 30, 61, 26, 39], [6, 4, 8, 30, 40, 26, 10], [43, 11, 8, 30, 26, 56], [43, 6, 8, 30, 40, 26], [62, 0, 4, 30, 87, 26], [44, 0, 6, 4, 11, 23], [44, 6, 4, 11, 8, 30, 26], [33, 0, 6, 38, 11, 30], [0, 6, 11, 30, 19, 26, 2], [33, 75, 0, 43, 11, 30], [43, 6, 8, 30, 26, 39], [0, 6, 11, 30, 19, 26, 55], [0, 6, 38, 11, 30, 26, 10], [0, 6, 4, 11, 37, 26, 7], [67, 75, 4, 11, 30, 26], [59, 0, 6, 38, 11, 30, 26], [6, 4, 8, 30, 26, 10, 7], [0, 6, 11, 30, 25, 26, 39], [33, 64, 6, 4, 11, 8], [88, 0, 6, 4, 11, 30, 26], [64, 75, 4, 11, 8, 26], [6, 11, 8, 30, 19, 26], [33, 43, 6, 46, 11, 30], [67, 43, 6, 11, 30, 26]]
  | 2 => [[44, 0, 6, 4, 11, 23, 10], [31, 0, 6, 11, 30, 26], [33, 62, 0, 43, 6, 30], [0, 17, 11, 19, 26], [0, 6, 4, 11, 23, 10, 7], [64, 43, 6, 11, 8, 26], [43, 6, 46, 11, 30, 26, 10], [6, 4, 11, 8, 30, 51, 10], [0, 6, 4, 11, 47, 40, 10], [6, 4, 8, 30, 40, 26, 51], [0, 6, 4, 11, 37, 39, 10], [33, 0, 43, 11, 86, 30], [68, 0, 6, 4, 11, 30, 26], [0, 43, 11, 30, 21], [33, 0, 6, 11, 30, 19, 26], [0, 43, 6, 11, 19, 26, 10], [44, 42, 6, 4, 11, 30, 26], [0, 43, 14, 30, 26], [67, 6, 4, 30, 26, 39], [33, 0, 17, 4, 11, 76, 26], [6, 4, 11, 30, 61, 26, 51], [0, 43, 6, 11, 40, 26, 10], [44, 0, 6, 4, 11, 30, 26], [79, 6, 4, 8, 30, 26], [6, 4, 8, 30, 39, 10], [6, 4, 8, 30, 34, 26], [33, 0, 6, 89, 11, 30], [33, 62, 75, 0, 4, 30], [6, 4, 8, 30, 26, 39, 63], [6, 38, 8, 30, 26, 39], [33, 43, 6, 11, 8, 30, 26], [33, 71, 64, 0, 6, 11], [6, 4, 11, 30, 40, 65, 26], [0, 43, 52, 11, 30, 26, 10], [33, 6, 57, 4, 11, 30], [0, 6, 4, 11, 90, 30, 26], [33, 71, 0, 6, 11, 30, 26], [33, 0, 43, 11, 30, 56], [0, 6, 4, 11, 30, 47, 7], [91, 0, 43, 6, 11, 30, 26], [0, 6, 16, 11, 30, 26, 7], [6, 4, 11, 8, 23, 10], [0, 6, 11, 30, 19, 92, 26], [33, 0, 6, 82, 11, 30, 26], [6, 4, 11, 8, 30, 13, 26], [4, 11, 8, 30, 87, 26], [67, 6, 4, 30, 40, 26], [59, 6, 4, 8, 30, 26], [44, 0, 43, 6, 11, 30, 26], [0, 3, 4, 11, 30, 26, 7], [0, 43, 6, 11, 30, 26, 7], [0, 6, 4, 37, 40, 26, 39], [6, 4, 8, 30, 40, 26, 7], [43, 46, 11, 30, 26, 56], [33, 53, 6, 4, 11, 30], [72, 0, 11, 30, 26, 56], [33, 64, 75, 0, 4, 11], [64, 6, 4, 8, 26, 39], [6, 4, 8, 30, 26, 39, 7], [33, 0, 6, 11, 30, 19], [0, 6, 11, 19, 26, 10], [33, 64, 0, 43, 6, 11], [32, 0, 6, 4, 11, 30, 26], [6, 4, 11, 8, 61, 26, 10]]
  | 3 => [[49, 0, 6, 4, 30, 26], [0, 43, 6, 11, 30, 26, 2], [33, 0, 43, 17, 11, 30, 26], [33, 43, 6, 11, 8, 30]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[33, 64, 0, 6, 4, 11, 26], [0, 6, 4, 11, 30, 26, 21], [0, 6, 11, 30, 19, 26], [0, 6, 4, 11, 30, 34, 26], [64, 0, 6, 4, 11, 26, 10], [0, 6, 4, 11, 30, 26, 39, 7], [43, 6, 46, 11, 30, 26], [0, 17, 4, 11, 76, 26], [6, 4, 11, 30, 29, 26], [6, 4, 11, 8, 30, 26, 56], [6, 4, 8, 30, 26, 39], [0, 43, 6, 11, 30, 26, 55], [0, 43, 17, 11, 30, 26], [75, 0, 4, 11, 30, 40, 26], [33, 62, 0, 6, 4, 30, 26], [0, 6, 4, 11, 37, 30, 26, 39], [64, 0, 6, 4, 11, 26, 39], [79, 0, 6, 4, 11, 30, 40, 26], [33, 0, 6, 4, 11, 30, 40], [0, 6, 4, 14, 30, 26], [6, 57, 4, 11, 30, 26], [59, 0, 6, 4, 11, 30, 26], [6, 4, 11, 8, 23, 30, 26], [79, 0, 6, 4, 11, 30, 26], [64, 62, 0, 6, 4, 30, 26], [72, 0, 6, 11, 30, 26], [75, 0, 43, 11, 30, 26], [33, 0, 17, 6, 4, 11, 30], [33, 64, 0, 6, 4, 11, 30], [0, 43, 11, 30, 26, 56], [33, 0, 43, 6, 11, 30], [33, 0, 17, 6, 4, 11, 30, 26], [33, 64, 0, 6, 4, 11, 30, 26], [0, 43, 6, 11, 30, 26, 10], [64, 75, 0, 4, 11, 26], [62, 0, 6, 4, 30, 26, 56], [0, 43, 6, 11, 30, 19, 26], [0, 43, 11, 86, 30, 26], [33, 75, 0, 6, 4, 11, 30, 26], [43, 6, 11, 8, 30, 26], [71, 64, 0, 6, 11, 26], [0, 6, 4, 30, 40, 26, 39], [0, 6, 4, 11, 30, 26, 39, 63], [0, 43, 6, 11, 30, 26, 39], [62, 75, 0, 4, 30, 26], [0, 93, 4, 11, 30, 56], [0, 4, 11, 30, 87, 26], [0, 6, 38, 11, 30, 26, 39], [62, 0, 6, 4, 30, 76, 26], [64, 6, 4, 11, 8, 26], [33, 75, 0, 4, 11, 30], [33, 62, 0, 6, 4, 30], [33, 0, 6, 4, 11, 30, 76], [33, 75, 0, 4, 11, 30, 26], [0, 6, 4, 30, 34, 26], [33, 0, 6, 4, 11, 30, 76, 26], [94, 64, 0, 6, 4, 11, 26], [33, 0, 6, 4, 11, 86, 30, 26], [75, 0, 4, 11, 30, 26, 10], [62, 0, 6, 4, 30, 26, 10], [33, 0, 6, 4, 11, 30, 10], [0, 6, 4, 11, 30, 95, 26], [44, 0, 6, 4, 11, 30, 26], [59, 0, 6, 4, 11, 30, 26, 39]]
  | 1 => [[80, 33, 0, 6, 4, 11, 30], [33, 6, 4, 11, 8, 30, 26], [0, 6, 4, 11, 30, 76, 26, 39], [71, 0, 6, 11, 30, 26], [33, 0, 6, 4, 11, 30, 39], [0, 52, 6, 4, 11, 30, 26, 10], [0, 6, 4, 11, 30, 40, 26, 7], [0, 43, 6, 11, 30, 40, 26], [96, 33, 0, 6, 4, 11, 30], [0, 6, 4, 11, 40, 26, 10], [6, 4, 11, 8, 50, 30, 26], [6, 4, 11, 8, 30, 61, 26], [0, 6, 4, 11, 30, 26, 39, 10], [6, 4, 11, 8, 30, 26, 51], [33, 75, 0, 6, 4, 11, 30], [64, 0, 93, 6, 4, 11, 26], [6, 4, 8, 30, 40, 26], [64, 6, 4, 11, 8, 30, 26], [33, 0, 6, 4, 11, 30, 56], [0, 6, 4, 11, 30, 26, 7], [64, 0, 6, 4, 11, 40, 26], [64, 0, 6, 4, 11, 30, 26, 39], [67, 6, 4, 11, 30, 26], [0, 6, 38, 11, 30, 26], [0, 6, 70, 11, 30, 26], [62, 0, 6, 4, 23, 30, 26], [0, 6, 82, 11, 30, 26], [33, 0, 6, 4, 11, 86, 30], [64, 0, 43, 6, 11, 26], [0, 6, 4, 11, 30, 26, 56, 39], [44, 0, 6, 4, 11, 30, 26, 10], [33, 0, 6, 4, 11, 30, 40, 26], [0, 6, 4, 11, 30, 47, 40, 26], [75, 4, 11, 8, 30, 26], [6, 4, 11, 8, 30, 76, 26], [0, 6, 4, 11, 30, 40, 26, 10], [0, 6, 4, 11, 23, 10], [33, 6, 4, 11, 8, 30], [75, 0, 4, 11, 30, 26, 39], [62, 0, 43, 6, 30, 26], [6, 4, 11, 8, 30, 26, 10], [0, 6, 89, 11, 30, 26], [33, 0, 43, 6, 11, 30, 26], [0, 6, 4, 11, 30, 39, 10], [0, 6, 4, 11, 30, 26, 10, 7], [64, 62, 0, 6, 4, 26], [33, 64, 0, 6, 4, 11], [0, 6, 4, 11, 30, 21]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[75, 0, 4, 11, 30, 26], [0, 93, 6, 4, 11, 30, 26], [0, 43, 6, 11, 30, 26], [0, 6, 4, 11, 30, 76, 26], [64, 0, 6, 4, 11, 30, 26], [62, 0, 6, 4, 30, 26], [6, 4, 11, 8, 30, 26], [75, 0, 6, 4, 11, 30, 26], [33, 0, 6, 4, 11, 30, 26], [0, 17, 6, 4, 11, 30, 26], [0, 6, 4, 11, 30, 40, 26], [64, 0, 6, 4, 11, 26], [0, 6, 4, 11, 86, 30, 26], [0, 6, 4, 11, 30, 26, 39], [0, 6, 4, 11, 30, 26, 10], [33, 0, 6, 4, 11, 30], [0, 6, 4, 11, 30, 26, 56], [0, 6, 4, 11, 23, 30, 26]]
  | _ => []
def Sd1_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 6, 4, 11, 30, 26]]
  | _ => []
def Sd1_0_stT : Nat → Nat → List (List Nat)
  | 2 => Sd1_0_stT_L2
  | 3 => Sd1_0_stT_L3
  | 4 => Sd1_0_stT_L4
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
  | 2 => 4
  | 3 => 23
  | 4 => 73
  | 5 => 158
  | 6 => 295
  | 7 => 169
  | 8 => 28
  | 9 => 2
  | _ => 1
def Sd1_0_btT_L2 : Nat → List Nat
  | 0 => [0, 1, 2, 2]
  | _ => []
def Sd1_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 3, 4, 4, 4, 5, 6, 8, 8, 9, 10, 10, 10, 13, 14, 14, 14, 14, 14]
  | _ => []
def Sd1_0_btT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 4, 4, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 11, 11, 11, 12, 12, 14, 16, 17, 18, 18, 18, 20, 21, 22, 22, 22, 22, 22, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 26, 26, 28, 31, 32, 32, 32, 33, 34, 34, 35, 37, 40, 40, 40, 40, 41]
  | 1 => [42, 42, 44, 45, 46, 47, 47, 47, 48]
  | _ => []
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 4, 7, 7, 7, 7, 9, 9, 9, 9, 10, 10, 10, 10, 10, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 18, 20, 21, 21, 21, 22, 22, 24, 24, 26, 27, 27, 27, 27, 29, 30, 31, 31, 33, 35, 35, 36, 37, 38, 39, 39, 40, 41, 44]
  | 1 => [45, 47, 48, 48, 48, 49, 49, 51, 51, 51, 52, 54, 55, 55, 55, 55, 55, 55, 56, 56, 58, 58, 59, 61, 61, 63, 63, 63, 65, 65, 68, 68, 68, 68, 68, 68, 69, 69, 69, 69, 71, 72, 73, 75, 75, 76, 76, 77, 78, 78, 78, 79, 79, 79, 79, 79, 80, 80, 80, 80, 81, 81, 81, 82]
  | 2 => [83, 83, 84, 84, 86, 87, 87, 88, 88, 88, 89, 89, 90, 90, 90, 92, 93, 94, 95, 95, 95, 95, 98, 99, 101, 102, 103, 103, 103, 105]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 4, 4, 4, 5, 6, 7, 8, 9, 10, 10, 12, 13, 14, 14, 15, 17, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 21, 21, 22, 23, 23, 24, 27, 27, 27, 27, 27, 27, 29, 29, 30, 30, 30, 32, 32, 32, 35, 35, 35, 36, 36, 39, 39, 41, 42, 45, 46, 47, 48]
  | 1 => [48, 48, 50, 50, 52, 53, 54, 56, 56, 57, 57, 58, 59, 60, 62, 62, 62, 63, 64, 64, 65, 65, 65, 65, 65, 65, 66, 67, 68, 68, 68, 69, 69, 70, 71, 72, 73, 73, 74, 75, 75, 75, 75, 77, 77, 78, 79, 80, 80, 80, 81, 81, 81, 82, 82, 82, 84, 85, 87, 87, 87, 88, 92, 92]
  | 2 => [94, 95, 96, 98, 98, 99, 99, 101, 104, 104, 104, 107, 109, 111, 111, 111, 111, 112, 112, 112, 112, 113, 115, 115, 115, 115, 116, 116, 116, 116, 116, 117, 117, 118, 119, 120, 120, 120, 121, 121, 121, 121, 122, 123, 125, 125, 125, 125, 128, 128, 128, 128, 128, 129, 130, 130, 131, 133, 134, 134, 134, 134, 136, 136]
  | 3 => [136, 136, 137, 137, 137, 138, 138, 138, 138, 138, 140, 140, 141, 142, 143, 144, 144, 146, 147, 147, 148, 148, 151, 151, 151, 151, 153, 153, 155, 156, 157, 158, 158, 160, 160, 161, 161, 162, 162, 162, 162, 162, 164, 164, 164, 164, 166, 167, 168, 168, 169, 169, 169, 171, 171, 171, 171, 171, 174, 175, 176, 176, 176, 177]
  | 4 => [177, 178, 178, 179, 180, 181, 181, 181, 181, 183, 183, 183, 184, 184, 184, 187, 187, 187, 187, 188, 188, 188, 188, 188, 188, 188, 189, 189, 189, 190, 191, 191, 191, 191, 192, 193, 195, 195, 196]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9, 10, 11, 11, 12, 16, 16, 17, 18, 19, 20, 22, 22, 22, 22, 22, 23, 23, 23, 24, 26, 26, 28, 29, 30, 30, 32, 33, 33, 33, 33, 33, 33, 33, 33, 35, 35, 35, 36, 36, 36, 37, 38, 40, 40, 40, 41, 42, 43, 43]
  | 1 => [44, 44, 44, 46, 47, 49, 51, 52, 53, 53, 54, 55, 56, 58, 58, 59, 60, 60, 60, 61, 61, 61, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 67, 68, 69, 69, 69, 70, 72, 73, 73, 74, 75, 77, 78, 80, 82, 83, 83, 84, 84, 85, 85, 86, 88, 88, 88, 88, 89, 90, 90, 90, 90, 90]
  | 2 => [90, 92, 92, 92, 93, 93, 93, 95, 95, 95, 95, 95, 96, 97, 97, 98, 98, 100, 100, 102, 102, 102, 104, 104, 104, 104, 104, 104, 106, 107, 107, 108, 108, 108, 109, 110, 110, 110, 111, 111, 111]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 6, 8, 9, 9, 10, 10, 11, 12, 12, 13, 14, 16, 18, 18, 18]
  | _ => []
def Sd1_0_btT_L9 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_btT : Nat → Nat → List Nat
  | 2 => Sd1_0_btT_L2
  | 3 => Sd1_0_btT_L3
  | 4 => Sd1_0_btT_L4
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
  | 0 => [(1254268783035392, 0), (1184729232331777, 0), (972243782599680, 0), (3, 0), (540938, 0), (1254285963183106, 0), (2011059683644416, 0), (1184763592070145, 0), (1129091589, 0), (932277125888, 0), (803076, 0), (262404, 0), (893927938, 0), (8, 0), (1184729454920705, 0), (541327872, 0), (10, 0), (933119922945, 0), (6, 0), (9, 0), (1129366018, 0), (528646, 0), (1081602, 0), (1207691379456, 0), (4, 0), (1156441723649, 0), (1156727227136, 0), (1650430087936, 0), (805569024, 0), (1129366016, 0), (1156727227137, 0), (1184815097844737, 0), (790791, 0), (266497, 0), (810320391, 0), (972244500141056, 0), (1156693672706, 0), (843862533, 0), (1360040448, 0), (1207779459840, 0), (1, 0), (266502, 0), (1112019457, 0), (1667609957120, 0), (1689051513600, 0), (1689080582913, 0), (274961867520, 0), (1156504638209, 0), (657935565568, 0), (1129075205, 0), (932562354946, 0), (540930, 0), (262400, 0), (819463, 0), (1346912770, 0), (864115233537, 0), (1654720844545, 0), (1740586357505, 0), (262409, 0), (1381024256, 0), (807173, 0), (0, 0), (2, 0), (893649408, 0)]
  | 1 => [(528645, 0), (1364247042, 0), (1085696, 0), (1156239852288, 0), (1095254530, 0), (1162625537, 0), (352379392, 0), (5, 0), (1156470805249, 0), (540935, 0), (1347469826, 0), (1156693672705, 0), (7, 0), (1689047323393, 0), (1102082, 0), (807169, 0), (1347174913, 0), (1667828339456, 0), (826544641, 0), (1359745536, 0), (1069313, 0), (1158435329, 0), (843862529, 0), (1162084864, 0), (73985, 0), (1207708435202, 0), (1359483392, 0), (1129337345, 0), (528640, 0), (1162646016, 0), (843584001, 0), (1654385033986, 0), (823552, 0), (894468610, 0), (894472705, 0), (21512706, 0), (1360056834, 0), (93082113, 0), (810287616, 0), (1380733441, 0), (1156458517249, 0), (1162609152, 0), (41217, 0), (864182076160, 0), (1122333377282, 0), (1156458517248, 0), (1347469824, 0), (1162629633, 0), (1654687585025, 0), (528641, 0), (786688, 0), (1654943433473, 0), (1156189786881, 0), (625754625, 0), (1207729394433, 0), (1094980097, 0), (555213427457, 0), (1078198784, 0), (1360007680, 0), (1650395972352, 0), (823557, 0), (1129075201, 0), (933367943936, 0), (1671866880769, 0)]
  | 2 => [(107467559681, 0), (1376834050, 0), (826806785, 0), (1689046749953, 0), (1102085, 0), (542151169, 0), (1363677697, 0), (1095520769, 0), (1650648470272, 0), (83960320, 0), (1102080, 0), (1097984, 0), (555431805697, 0), (1156458222337, 0), (1085697, 0), (625738240, 0), (1069314, 0), (73986, 0), (25223681, 0), (889266688, 0), (1343279616, 0), (93360641, 0), (1129091585, 0), (58794497, 0), (1162625538, 0), (1097986, 0), (93377025, 0), (1162646017, 0), (20738, 0), (541139457, 0), (1129366017, 0), (42017281, 0), (1347469825, 0), (545025, 0), (827081218, 0), (92537344, 0), (1111753216, 0), (827081217, 0), (1157685760, 0), (1129091584, 0), (541090305, 0), (541123073, 0), (1128530432, 0), (42000896, 0), (93377024, 0), (1381028352, 0), (1376801282, 0), (57602, 0), (268493312, 0), (894452225, 0), (1347174914, 0), (295170, 0), (1364247041, 0), (1078985216, 0), (1095778818, 0), (8430080, 0), (1381024257, 0), (1095778817, 0), (268476928, 0), (93098497, 0), (803073, 0), (268509696, 0), (8448, 0), (1129353728, 0)]
  | 3 => [(1112314369, 0), (893915649, 0), (42000897, 0), (894435840, 0), (1095242241, 0), (541889025, 0), (73984, 0), (1162351105, 0), (1125175809, 0), (542167553, 0), (41216, 0), (25240065, 0), (843317760, 0), (92803585, 0), (295175, 0), (1129353729, 0), (822624770, 0), (1128796673, 0), (541872641, 0), (620814850, 0), (268444160, 0), (58794496, 0), (24834, 0), (1376539138, 0), (57601, 0), (1124602369, 0), (1112314368, 0), (57600, 0), (25207297, 0), (1048832, 0), (807170, 0), (1052930, 0), (8450, 0), (790784, 0), (42017280, 0), (24833, 0), (8462848, 0), (542163457, 0), (542134785, 0), (790786, 0), (93098496, 0), (823553, 0), (93360640, 0), (8446464, 0), (1097985, 0), (1065217, 0), (1065218, 0), (803074, 0), (1052928, 0), (1102081, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 3 => 7
  | 4 => 75
  | 5 => 309
  | 6 => 753
  | 7 => 424
  | 8 => 15
  | _ => 1
def Sd1_0_cpT_L3 : Nat → List Nat
  | 0 => [661952724992, 20530773032963, 27061250228229, 30111447711747, 25641359704068, 27266420310022, 12554397024257, 19006801379330, 33156120707075, 37470674485255, 131387424768, 19537366614018]
  | _ => []
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [2900014006290, 2948077191171, 2934907469826, 3151453421581, 253753032718, 340564705283, 1841212751875, 2655184158723, 3392170819638, 1967018213379, 3646868422677, 335493988369, 1499144257560, 3366533660675, 1695304122371, 351609159690, 789774598146, 2906729873408, 3549239115779, 998905675776, 2781068984320, 3456580059139, 2617394135061, 3532162072579, 112202874889, 734827053079, 1276651175939, 1298779668501, 701197975557, 722314067978, 1881720291364, 170040623116, 1592927584259, 2213405720602, 3360045268995, 1420805931041, 2082426912773, 2304027066413, 3357583278106, 433690378243, 3421728473091, 3530785554432, 2511489269771, 21162688520, 1541905842179, 2835664404533, 3391826034691, 796259254277, 2192238116905, 839007010841, 3607773118519, 592757981206, 3703266476035, 1210727596035, 3544312578072, 2227966181418, 390222970900, 1041465868312, 2290367725612, 3202021982211, 2674742132788, 800730382339, 1747673415683, 1857230209059]
  | 1 => [14616363011, 562123898882, 1173202141184, 1199957671940, 3400064041009, 355113435155, 2216474509314, 3731507511352, 556387139605, 828005744664, 3443607535619, 1068430458909, 39962476547, 974695694339, 2510381776907, 2663445561395, 3642875248691, 132555538443, 661113405443, 1386498949146, 2719128682532, 2267171323947, 111822438403, 321153466383, 321769832464, 1483615436803, 1854632099843, 3217093427203, 1907881672741, 2061515358246, 2062651162663, 3261196926979, 1377519009795, 2547586433024, 817192108035, 2570400104497, 1217199144990, 1221439324163, 1771315396642, 2610392530982, 2760610938882, 204305989645, 1760149372949, 1849667551232, 2553525698563, 62683414537, 2842111442973, 2351351463983, 2496532316208, 1021062807579, 2317891600430, 2633305030659, 3650543812629, 864402210818, 1750453583874, 1302207201311, 2543352479749, 2599095959574, 3578525646870, 68205936650, 909566476314, 1054726815772, 2244618354691, 2855696596992]
  | 2 => [3530900176930, 454769180672, 1872034725912, 3221872443413, 2101140979731, 2113745846312, 2392506499075, 3429094326290, 343612981266, 2180832428053, 531093717010, 1443930570773, 2451049218072, 237706018818, 1389777518624, 1650488377347, 1755836383253, 2229000404992, 3641782763523, 2576137257010]
  | _ => []
def Sd1_0_cpT_L5_g0 : Nat → List Nat
  | 0 => [326872203351, 517681446962, 549568970831, 668027125763, 906908729347, 650666049539, 746449403999, 558427078770, 613513822211, 869558910979, 254690852873, 647355236478, 742066421808, 94842519615, 195570892803, 562703892576, 784102719491, 122015907878, 281096028245, 245384282196, 785381064722, 57912786947, 439590912098, 825875562508, 181043200043, 690857508992, 283300266045, 401928552460, 588742393882, 760269766717, 742528909358, 717203963907, 33286062083, 243242696734, 466032328707, 50840600636, 112549298179, 239969370115, 386293104661, 630584246281, 214779166723, 218836238386, 403571212342, 202645372996, 309973876754, 376046682133, 355687858179, 522098638866, 233692594179, 299798233136, 354241871904, 468730511463, 673931853827, 695457021993, 183309303838, 448118194199, 623326658649, 361707995139, 134048317508, 693326577785, 594500976760, 708170678275, 710168477699, 789511929883]
  | 1 => [63438454787, 220365324307, 233444999171, 257720516611, 268327845964, 82527911954, 137600368661, 341284814851, 856490639383, 870276661269, 873964240899, 160060801027, 610256683011, 707494477843, 740226498673, 246928441347, 598545334347, 622754988035, 91413872643, 262783041539, 292266639378, 411675394051, 657610178667, 901628755971, 160853393438, 349393977395, 3848339485, 136365998083, 391264141330, 397778026499, 458722181133, 545086111841, 699401371664, 752338141205, 534401253440, 564124057620, 743013089409, 807822557187, 522391060483, 538611941451, 212453031939, 216953913424, 524565545022, 575683362934, 584095563814, 858232717315, 396240289795, 775703691305, 104432402456, 167281492043, 226355445793, 393010806858, 692509605891, 57047973906, 173787250714, 549857394749, 64550993941, 150001549315, 723258310674, 482172731395, 856902664207, 148267270162, 190594088988, 379309457470]
  | 2 => [505306087532, 433729961987, 683173937203, 157390536766, 757527871550, 583468449816, 392113618972, 491666800747, 841674850307, 95909904414, 582159695898, 746566778898, 429481263200, 692688650261, 119372775486, 396781092876, 689548034051, 788674183186, 113903927299, 383362138135, 408388567043, 553257533449, 669269622795, 874146693123, 165360435273, 868877336599, 95406784576, 176265494546, 46908506171, 84331266110, 287103320067, 225150238723, 908517310530, 401742757951, 185535365197, 334263156796, 17353998349, 398647689269, 75207606334, 596433960981, 771139698716, 861991338008, 803951017987, 26449346617, 88712937526, 432423239683, 542684086290, 693366226984, 676360683647, 716828049503, 443913601042, 451212542027, 35600662586, 73836134426, 143234170904, 455644282883, 807690174597, 421598134323, 824944361607, 189132570633, 614144409723, 639074304032, 82780422184, 461556678666]
  | 3 => [724146585619, 874180313226, 900340383774, 320591757341, 190501748739, 331676712963, 333554057305, 43990777859, 88265195523, 864692076564, 895553699851, 495667576835, 902903103506, 531568132114, 881326161950, 161078706216, 756347306005, 332400295954, 508972826627, 516398579722, 540838002800, 23486332931, 380375269468, 502033612822, 575631392771, 480501039115, 805056610307, 305786912788, 493491519512, 871426424941, 268820480067, 162117189635, 273741250583, 862335991828, 880298360848, 718546862083, 832212566037, 20231094275, 466255609918, 739389472786, 69117870098, 244167344211, 327865991171, 181267333152, 607924912146, 242476253225, 891712438275, 128861929498, 284718137418, 582859816992, 253619208195, 696458936323, 788091240501, 805549899828, 187659059221, 541603921956, 830145036359, 898928803982, 302651473958, 612308811799, 82823217215, 510912299011, 277754675203, 548861575281]
  | 4 => [59223113748, 219495792643, 623169241091, 167477182467, 395007361073, 725134082051, 742594052183, 253614817283, 668803792985, 480781467753, 495976382476, 206413103122, 339595231235, 746858152066, 58435764227, 264357871619, 346445447189, 417061666819, 608920731651, 322911141974, 803790651395, 291678847028, 487444774915, 526426832928, 718547386408, 221439131651, 570019151945, 698531840003, 98437758999, 133561647171, 215160324130, 367002845275, 574841946115, 732409298947, 872913043459, 737572225042, 241328848929, 308703854595, 34990522401, 137634709556, 484164567059, 270359920663, 537471811587, 698158809160, 406052339715, 649299623960, 871438417998, 247614013499, 453998215171, 492387500053, 687254732809, 781706592279, 140310544418, 344071077978, 381170745365, 535044358209, 875716542512, 86484254723, 232987099218, 298405789717, 506810204163, 617381494802, 390524108811, 761620529178]
  | 5 => [827964522499, 462381056023, 228650385426, 414525751332, 784998268931, 188705865746, 235055022104, 392044740611, 803143221315, 8179810307, 60848209941, 322716106805, 337977868314, 808707489926, 214398206031, 814947368978, 78145716242, 434368675937, 527271919619, 732157313027, 749640155139, 802939142232, 423478624259, 84656324650, 130817654850, 198241812558, 806866649106, 398399635550, 640834469906, 719864987666, 270021230610, 443067990048, 168986345502, 438605578260, 563964346371, 95738396675, 283065122819, 783263596573, 440158650467, 583327547511, 712725299271, 264349286438, 307561955336, 357933383683, 731260321795, 357712396291, 108687589386, 525327007803, 515080585326, 450038530069, 459483774979, 466715934822, 139308302405, 507375648794, 1087897624, 286839865406, 626438439036, 660007878659, 889928089641, 376787173428, 433448353810, 341933621266, 603473707026, 637057564693]
  | 6 => [861328310275, 588227739696, 273216438275, 438390423584, 861748264963, 141583777854, 269964148739, 390025773059, 643876716562, 729646104597, 314468007959, 444623618060, 136553496597, 513292173421, 566081552387, 746903633923, 80595058691, 722901073950, 794849509379, 810960486448, 880629645451, 390675365951, 46955429906, 346089127939, 387619422226, 69931434042, 703886852114, 246021685251, 353982611482, 423465517086, 548024549394, 604719022098, 826319175702, 296995782665, 426346479619, 74285187133, 428071125067, 547747856396, 560398073971, 552022769726, 700972204127, 789427781635, 896070385667, 440559534180, 128075759678, 136962834444, 305973035011, 531099484163, 8504410148, 429330792509, 359044349973, 780678922329, 841257254915, 247951851560, 682892394611, 705368227849, 887854661694, 86389751811, 211196313619, 600706187385, 639182438489, 812414861322, 863942475871, 161379450900]
  | 7 => [203642437650, 399432286220, 414266490898, 807452803090, 367859924995, 561267015731, 369912184850, 244765687876, 634387562621, 838080397344, 825257492498, 709285249053, 778768154699, 903327186962, 12109938720, 345669435413, 561197678708, 171261689898, 862127652916, 7980580867, 545790099459, 29621420035, 355053207600, 188661891090, 701339598896, 16982343683, 103003062281, 667555069974, 735446892612, 243406929944, 826868498458, 167107821642, 632029708291, 720376430616, 797687611454, 396121866333, 441892667493, 209224597574, 547052716035, 516682088484, 517652414515, 27943501827, 109356253241, 245897166866, 769514012803, 530279301138, 159941918791, 511375507459, 759267590271, 66546368544, 699846623251, 516812308506, 617584328725, 653650755594, 507250868245, 507681570819, 801775026202, 860767649795, 894977638541, 140627542086, 549993250819, 471030628456, 892008333452, 209531371523]
  | _ => []
def Sd1_0_cpT_L5_g1 : Nat → List Nat
  | 0 => [492923977799, 424809857027, 908379816079, 47704244256, 132534435843, 518624706563, 91700199427, 577186889752, 483093315690, 155390312451, 261949620227, 344720736331, 526036107312, 566057369603, 229245911058, 521608691715, 708528701549, 36122198019, 735112986645, 101997150273, 109424869399, 137244180483, 697958268976, 165128372296, 325706514507, 220653224007, 836220092549, 457864380434, 344259362834, 459826200579, 613275205754, 9001107468, 219345322065, 332251136088, 376352604163, 404503199764, 49485053955, 205504774194, 168729837594, 535105241199, 838377078807, 109758971907, 195565322243, 182431645746, 400513302549, 506788905021, 605383819267, 233880027139, 411199602783, 587552915459, 121636323331, 275662307360, 327137689611, 183769825298, 199003275282, 221241933865, 535637852220, 692884799500, 146989842443, 594736906243, 858528088102, 536585043971, 640791937027, 729221038098]
  | 1 => [132319936536, 766726766667, 270313324573, 407663542275, 865020412041, 81374412803, 130406219797, 325562400792, 338334908489, 122618839049, 120159797269, 609261125700, 827404648521, 25617367061, 710478594051, 787243860100, 827814051976, 145700814906, 561473912903, 616495054899, 114608111619, 566158622723, 566906650741, 795992588356, 262899236942, 373166702640, 743462535226, 750208090130, 155078295555, 185495257164, 548633968666, 259070689306, 396078284803, 461186400265, 5787877379, 796150136835, 124991307796, 279968088116, 492876857365, 620980469873]
  | _ => []
def Sd1_0_cpT_L5 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L5_g0 (c % 8)
  | 1 => Sd1_0_cpT_L5_g1 (c % 8)
  | _ => []
def Sd1_0_cpT_L6_g0 : Nat → List Nat
  | 0 => [43503255736, 155485405397, 93305241668, 369438883920, 368356163664, 188828614730, 227738386450, 242752356376, 264900050947, 32849330194, 50719817908, 116048003193, 279857528861, 142154858499, 153653215444, 156575858726, 367356084367, 12858032166, 258414477451, 313023725571, 275653787651, 304594944094, 357732909134, 66645524670, 190968889384, 266029432977, 93780115643, 122747289659, 320594313435, 179672383564, 256535756939, 53401616474, 90184155139, 341755625475, 358701596675, 317633265829, 16765419574, 289417330810, 15961096353, 264971616274, 287024480472, 339627868222, 22808297642, 363747606599, 6085542040, 141711835206, 34054864938, 106849370217, 144860512466, 182463365138, 88531795983, 120046026811, 272532832259, 227636805683, 77051396114, 245635219518, 268508332181, 288822591506, 30492327998, 78061568063, 5664014398, 9384689667, 71262601245, 113364107335]
  | 1 => [310460874985, 329973694467, 85276164099, 165977653464, 218581041214, 77227753610, 222498521273, 89198821414, 252731981827, 294311100434, 197340233779, 234182737941, 241899732995, 326359121941, 89306562581, 18670223447, 31843090450, 334047215781, 85663612946, 100993269956, 135014842564, 31243305077, 323169288213, 329176842436, 53419507774, 231035633891, 247445520455, 88775000085, 88783978617, 109989003326, 109209649170, 294730924218, 27783987313, 73222782979, 91567816868, 162337914908, 177318330439, 320010584213, 7913603075, 183157325958, 188736536736, 349029597202, 286509498431, 307836158011, 369978572829, 43423891595, 26252214314, 26344161351, 141898744016, 308796981302, 364135448646, 134499598354, 189304733856, 143610544310, 210516181068, 134625427662, 349150380234, 145987272770, 343673470994, 215694770247, 242770313219, 72428879875, 178947096666, 267052253359]
  | 2 => [344378114066, 254714576955, 31888638040, 310946627587, 163882991831, 36583702589, 153004212242, 267222450286, 1564278889, 8227717123, 145995530327, 201130836046, 222626643986, 272570056707, 68507402320, 210167070779, 30735138819, 262316621842, 365657718802, 33584644099, 103403618378, 326785236995, 1645609106, 21406941305, 313844891753, 341622784019, 293341298900, 300607209475, 159994019843, 183762616398, 155540521030, 368638492793, 302663991347, 323114631171, 184566611986, 221516922892, 134745423942, 141269794892, 181521350801, 244610891794, 56814469280, 108976930985, 139212685496, 161587920967, 348199321668, 117099331784, 237927530671, 29138681932, 196412833894, 247963910147, 272141582414, 298770170078, 27038842931, 264171028483, 11349721129, 62994579508, 113295360018, 147543294015, 210739920899, 27181777010, 107529896050, 365291241512, 20446380083, 291524116483]
  | 3 => [179170770965, 193967161362, 49689198595, 94476632085, 129303445522, 331076141132, 306247827609, 356060954787, 227314237443, 222221107221, 322813624393, 30872961189, 173595754676, 359544848460, 26748387501, 329118449667, 72920334354, 260979622040, 56859230393, 277085224963, 54784819310, 249376866326, 14408810609, 280301076498, 187374632963, 241406378177, 254777819199, 230161186819, 275427950785, 205332873267, 163253846080, 240093626439, 6124273727, 9426567171, 287023300611, 44131745795, 179818397720, 308474085379, 3970367572, 225008877586, 313229574319, 66639167491, 87758733315, 357399330819, 212644397146, 324301553848, 132495573061, 324196302907, 341707522066, 216995659839, 233482354691, 325646417989, 326657572933, 67898114069, 119219421297, 356933107875, 22895853571, 38098829455, 144648503324, 255989776506, 121484214312, 342451945651, 348072509443, 131040149507]
  | 4 => [215750410357, 110272446485, 156407300310, 192182747311, 95399444498, 285010034802, 20804075687, 26153451571, 55384342547, 306984845544, 307517456506, 241513005126, 330368090130, 45700874258, 287071273036, 352689192963, 33797243056, 83157254215, 201521889298, 11030757469, 161615314947, 332253036778, 262679887875, 129649082572, 228813766718, 2058747907, 30074601535, 77013123075, 27287093251, 38822412353, 267315970256, 270163968003, 340064927925, 302353678430, 9837084701, 108408275054, 149618622527, 160461946941, 365022478357, 57707724803, 188745056479, 73350381700, 237046136835, 307149144267, 281266225216, 289575206944, 61958586383, 40982806710, 40902000643, 131665428685, 327707853012, 41519415347, 41868787895, 331907661864, 165254135811, 165687001293, 191383339088, 365067173964, 104824307890, 164890411037, 315442135134, 94365286552, 145519542275, 295817576619]
  | 5 => [294754255038, 159520456775, 178276007939, 243294142482, 310639984643, 11548229673, 230267944963, 42186440726, 197047222362, 107186749460, 278818783235, 303190114322, 201844326620, 309998256190, 127366725674, 253073293315, 289280557096, 325146837173, 338306138174, 6634078361, 260094558284, 67819864123, 122247315474, 26851803139, 326271631419, 226405908641, 298838720626, 29862264908, 366564606179, 250614186168, 330179084472, 107580555407, 188951429182, 321346142330, 70656393368, 145863606323, 249169248285, 307202293941, 367589064707, 22315335698, 58561396920, 17127964827, 38730334388, 183580688387, 96625098823, 71328989375, 72419835936, 105282142211, 280618532904, 153748897957, 167647248601, 34424356867, 39298531508, 43578687550, 179812761759, 284512485460, 81662705682, 272027353091, 99218817027, 141662421177, 75548065832, 117082882124, 194041675779, 109636681731]
  | 6 => [138492968975, 191144787971, 110205009972, 311909285906, 89357746235, 171902632154, 4784259075, 81209065533, 183892443155, 867434641, 56609996978, 253231890526, 320952336438, 3293839509, 116942897155, 242811535544, 79117418670, 324422729731, 114608832534, 124999237702, 180061798403, 153454182413, 176169287698, 328790900812, 350169923587, 7368081472, 52990705820, 148703281274, 224544555152, 116510163022, 339300778173, 356430905347, 367483355139, 52184350789, 115841302638, 230405636114, 309796667404, 3729129493, 252293087430, 288977322067, 64846889022, 132601282578, 181645344839, 142573830165, 257997733950, 55122460690, 104666300419, 210875908186, 236075745461, 128590741507, 169834971147, 204282920963, 110203043869, 345133088958, 159281053699, 211775193112, 322718400729, 79832875027, 179697615059, 186223099933, 356739973337, 74443260096, 54851272707, 213621342347]
  | 7 => [153759186947, 333447168070, 361371271340, 277651914814, 348537094147, 24365170841, 88949587986, 62805835840, 115966476316, 297681813507, 304703078403, 369123983465, 18975555746, 184851628035, 339408257042, 308308803800, 204362875040, 297668837464, 1778122899, 88561418342, 100575412242, 109655883919, 293726257170, 7375552530, 143410397393, 201360801795, 294085591116, 342945890307, 27635417262, 33998438517, 177431970001, 124019933187, 130294874130, 146003656773, 366662910023, 34313338898, 47924838403, 137950724179, 145540710403, 20361248771, 210788417600, 227464183826, 15511978008, 56517918800, 117854306505, 223532351576, 255780519968, 147275186205, 250509852782, 38233047130, 166936641587, 254857117774, 304292495384, 334891319299, 114050334784, 178253004803, 256650379441, 57086115920, 179655409693, 223513346051, 358165053621, 65853915158, 101749162024, 111337734339]
  | _ => []
def Sd1_0_cpT_L6_g1 : Nat → List Nat
  | 0 => [238749090010, 323405152325, 106264527005, 188871802883, 268454592723, 205962346606, 214649798727, 258111897618, 46685028355, 211466911958, 151890231299, 154609123331, 235267031093, 263227375619, 322267054201, 6700335175, 236549177566, 259179872296, 281557860406, 303237038151, 103072858188, 194480963654, 195959783486, 317842849934, 26195787893, 90516488243, 252530524231, 284418310147, 94066573315, 116812415141, 155276148739, 194004582403, 336493609029, 19843907643, 256243859683, 314644824222, 102455115973, 23184932932, 123045412927, 44195709090, 131376742403, 307776192574, 180568326165, 191656427662, 253470638083, 307853066243, 19212271779, 102606241804, 120478826672, 157773529279, 204508495956, 221420060745, 295945109723, 9405989019, 112278372381, 156136308858, 163371483139, 34548809749, 326871416908, 19451674789, 40675704989, 170166648906, 235047354473, 253437870083]
  | 1 => [346809237507, 36620927134, 100921049255, 116185825438, 184413257804, 170844291075, 212088520728, 282491093167, 304380968978, 324904353795, 73410412562, 264538357945, 144089874615, 200487469074, 314637811723, 166950010893, 174898282715, 307348963449, 132902158339, 158837178408, 232957149187, 113043112115, 99811786820, 183334141970, 81988354242, 279471325392, 366687551549, 150330802179, 167475150921, 202276864003, 263933329478, 287492734979, 125416636619, 211560693822, 349057187868, 80399171664, 171648024579, 189376299060, 130955214851, 265849864210, 329341141024, 722141187, 340813742083, 148082458627, 344699371584, 98978824276, 87484268615, 95994445926, 125125460010, 247127605391, 3461677206, 170589880323, 279259250841, 301455573207, 28818276510, 153254756390, 348214919171, 59817918467, 201539911698, 160314818584, 371041435731, 290804859002, 320259227828, 120987385859]
  | 2 => [326131515463, 111267086354, 138469310558, 217557893186, 195150020646, 299518918801, 45666074714, 104611971214, 275899482130, 54399271014, 131024617671, 167280771075, 244586381315, 106038362130, 138213916714, 39267991576, 165046190279, 202184720489, 298406903826, 298801365167, 169552838826, 196556292166, 209944838159, 359987150866, 301611286667, 343926046904, 332372049923, 356631379971, 28211413043, 132258398271, 148904018065, 198149472259, 342054862993, 78644969660, 132770037822, 220656893955, 107941724222, 325920882750, 36644847685, 182847275059, 212995866627, 158018961459, 128792395794, 163847471175, 313970196553, 187665743945, 340265730218, 15587147791, 200767307839, 150525706385, 230662996070, 268744654851, 134066602012, 119119609952, 320981434464, 344659001347, 373366128845, 292778409987, 367244673042, 33000521731, 202886217896, 367166423043, 60119646387, 104523169795]
  | 3 => [16254173222, 130604924980, 200942485507, 350127783939, 84810727435, 186115489894, 272456417300, 169818980491, 40968323090, 356891361304, 19267322020, 180334624858, 330008231954, 156050849875, 22610903200, 45390823609, 54877945880, 102175801504, 165509791747, 234478501964, 335045853226, 355530440707, 232831516861, 33901969411, 202964995, 42771021895, 112074489868, 187936669714, 30719148035, 227516350690, 281946030141, 63615139950, 372456620193, 113431674956, 174657699916, 322066907246, 76003672106, 148380450819, 152799805459, 287250972870, 112644915353, 246409461940, 325974360244, 356490215452, 228023468044, 360936898728, 42878435416, 110186659843, 263195328515, 340367179897, 24758976684, 360286584954, 307024560131, 54356672692, 129672937657, 140658999379, 175012708365, 251839840274, 347199111230, 66741862514, 110318190595, 81010098179, 120737759250, 207260090512]
  | 4 => [53559230467, 184038981854, 264418230290, 274160943107, 137762045955, 12269191171, 13252558851, 14808252576, 183360684253, 220320497716, 77457981458, 373389590672, 30483546173, 209864753155, 201619800067, 256696189107, 16387866627, 91610939567, 191796543491, 143371403282, 234732650567, 127310299253, 321472299125, 6151143486, 38919405647, 137508159550, 182463692803, 85153022062, 52095025296, 253147480169, 349797285891, 356734337235, 299332730883, 284829810846, 370943787011, 270146601122, 343642538219, 353500790813, 354219327582, 323789979827, 331395432480, 36984717352, 177947017234, 253379412008, 3603890270, 27592229010, 179091996723, 202314743922, 206783905973, 49951473686, 66991292487, 169879535699, 265325183054, 283623292999, 312642961437, 133182259271, 248677859343, 324536238296, 147512950802, 335493595270, 4172087390, 210750603267, 151739695122, 242062000317]
  | 5 => [249816350810, 65265991700, 127064277016, 179759022102, 365487128719, 24233902251, 80320725150, 192162496665, 320215121944, 275054723194, 249344884774, 368449552402, 115543441521, 347433467925, 130521432233, 20160446529, 89703776259, 215572414482, 258446393418, 237843578883, 10100998168, 116914126912, 5560664215, 227840360451, 242817892474, 81402724370, 159520784453, 219264712929, 229636898819, 345745063977, 32360562691, 38620037123, 87814307911, 103910146066, 369791336510, 19789578258, 362361913466, 369597087846, 19842859141, 264197046352, 281535184914, 304730144933, 343761944656, 221237477379, 175497281701, 227700572239, 76042272829, 160245219392, 177880367107, 46043431087, 72144257104, 315399798897, 178311528467, 184421384216, 249491423283, 107229216786, 176151658609, 193499103235, 159461474307, 207741583363, 271247343619, 156854649007, 112616538115, 153834356807]
  | 6 => [200180432938, 319268716634, 60935634947, 266976165993, 229130961028, 296904949941, 30911430659, 87151673525, 200748630058, 33687273487, 111967141956, 276883636227, 38414647299, 323487924275, 153996230659, 297580494902, 341413527603, 151718133763, 181445722191, 88687050755, 181553004665, 245878423590, 125448028282, 256394395728, 262332088338, 302220050534, 354508472391, 34354298918, 149543911635, 2193358899, 91130888262, 324154949654, 364867616771, 76673974335, 140431130831, 278901817428, 321134264323, 226562605221, 299558436867, 306127503525, 343167795422, 15639183470, 32130859011, 79930589187, 220366700595, 315343175683, 341684781240, 107238064327, 351318638662, 50062491651, 174017347587, 188451455070, 361868099663, 95106695264, 104118878287, 235196579843, 196524769283, 220980707331, 251891679322, 365762052114, 24747442328, 295926038641, 347520106499, 94333304937]
  | 7 => [230271811654, 256110886927, 354773237944, 39670448149, 72046739459, 106323378179, 163845046290, 38009110531, 151833804803, 220595552401, 52177600701, 102328631314, 37948031154, 285242163276, 295479476242, 65306165350, 138711859219, 173463175186, 301025787987, 302290370614, 333095764171, 51255967818, 60455452846, 40221737031, 145235443715, 256777912358, 362127753385, 105353838595, 149684748291, 257756233731, 304736960703, 253030694930, 253326983227, 297618112515, 350887280709, 106597056710, 261233442819, 329737437410, 336892264652, 14977794138, 21153710248, 105828188346, 127749980178, 136382906371, 241080926377, 13687128223, 220548759628, 275054526529, 275102498985, 336830529588, 29651566654, 114394857490, 168431583393, 131983867922, 307545702418, 358713655348, 115922763936, 163632971991, 169006268521, 170787864719, 180121501736, 198953402371, 79389065312, 114129960963]
  | _ => []
def Sd1_0_cpT_L6_g2 : Nat → List Nat
  | 0 => [4669702227, 260991549458, 270564458547, 288672579806, 291683237954, 86054535347, 104340062248, 26342064146, 49750474939, 48182984742, 246556196885, 18789892167, 176805052419, 48595730618, 101935415388, 335551266829, 207320121362, 24655364165, 271231483926, 77299318826, 355782426642, 318118952963, 339721322676, 169143369731, 110371274755, 250370457776, 304264052754, 25223561285, 58319896647, 207206088842, 302892843011, 260827906051, 35983523843, 360476049411, 93230137403, 188986032249, 214735978654, 37349294225, 83835683011, 125069033589, 240178823180, 296327053542, 341811986435, 81833033731, 174562869288, 187737833475, 206377779203, 230500139153, 55934189690, 98535080012, 117354004508, 241639882830, 331179884615, 103669301251, 291685924940, 263614169106, 309764685887, 37915197478, 165179228163, 201110323221, 220464349243, 358330073091, 326248300562, 19123273731]
  | 1 => [121844465834, 314540687363, 124956049426, 20136329382, 222613471334, 260643946558, 321298497539, 139338252371, 138157490293, 316989833295, 339104170151, 54924476600, 189626122405, 112515219459, 275965608002, 88946049208, 101766332521, 230041256089, 51405848764, 325801934876, 93119774723, 110848049204, 59082145795, 287024283666, 57914359872, 82593447954, 131828547668, 146940297234, 70940885054, 203439603730, 107858952305, 168769159171, 256616890386, 36711235727, 7416578202, 121018122291, 136913092810, 226707701838, 235695571022, 23045210115, 152300748975, 203293458435, 323654582393, 339191463987, 34810560515, 69190287363, 70088130677, 253944266825, 182811688981, 337352065209, 347786182739, 39352467535, 111720923257, 193715568643, 350239064067, 365173276675, 186668023826, 197242257411, 285584785637, 292842111154, 326876332056, 78247886900, 175897641180, 247101063239]
  | 2 => [13598851090, 43246420028, 145299275961, 315349532846, 31253921967, 238734213123, 331256627218, 357894586392, 2317484180, 199745142797, 236121882676, 85857075270, 94774100031, 250676183055, 205829505048, 225059930115, 116219904003, 215699816451, 318815797251, 334989426805, 339991920643, 119621222403, 260809359568, 353433616541, 72585904146, 142128644099, 373570011154, 81075699825, 236434882665, 357508907088, 23593418755, 174878032025, 244336558156, 176095625397, 311278043164, 140779978910, 47023783960, 220763390030, 267795693787, 368388210841, 28488695829, 156837609680, 30548819986, 191887376489, 244036927506, 282793607383, 78136344579, 211283017822, 254341677231, 367969894620, 23309713553, 257688272899, 64554926083, 255207669922, 17915314179, 51180142654, 158713643152, 25994920007, 140446269458, 173742293063, 3848601743, 19230228574, 58422329489, 219899428882]
  | 3 => [247172366339, 304741875790, 318842142735, 44009259011, 94512152654, 200532754617, 200725954720, 251573174417, 58063978547, 166286917635, 12694126748, 233427697682, 312685494350, 55001153673, 208819978323, 275426312243, 317197713471, 72263204915, 228786700291, 327186776067, 271427108923, 275341312228, 74551853059, 357176180797, 204879298739, 181713567886, 335613722627, 22423863367, 52664467476, 137966911491, 241676320957, 80159703233, 197184913495, 277748318211, 45416710172, 111103049910, 213239791767, 268795969740, 70408536067, 84718649457, 145480810499, 312796446723, 314108543069, 22344564905, 274638241795, 332469501970, 133845811381, 139356995635, 195784671392, 203480367198, 222142267468, 337611915422, 359966900242, 159400329234, 161685438467, 31658409987, 256288096284, 373501395006, 188829532225, 35575627953, 356352196611, 62188290236, 103521452035, 285607198738]
  | 4 => [297982099488, 126227775666, 323215425632, 348155478109, 37920112643, 269801947279, 296197816396, 320690127039, 108602785855, 225065238560, 271369502865, 314262355971, 148735197358, 135875199016, 208049275066, 331651285010, 203884724242, 11223236650, 103024492562, 143320809562, 372266172419, 42662428733, 112931700739, 121041584330, 278272344147, 28722200579, 215806771242, 283402240180, 177800413368, 6471090205, 16974675983, 285447356546, 48358293522, 204551749685, 239366438915, 135494500376, 177836195902, 278143893637, 305916608617, 319468929154, 113681498272, 37751029798, 176350298130, 251717288057, 308164231335, 123611643974, 136658419730, 7362445436, 183527932101, 329809264658, 104054521859, 17641701414, 188911058972, 24576720914, 373282439358, 102054166589, 365700907026, 139639652414, 176953360387, 69040341010, 114811338814, 328778449030, 116319453326, 268488867843]
  | 5 => [277295005699, 362800021638, 356000137418, 12135890947, 91351285843, 106581786805, 217252823182, 57313656895, 68580343942, 73031024658, 120389894147, 285255794747, 288411222122, 337480057012, 126769954976, 140879527939, 297403023363, 225422606351, 132222353426, 159664046244, 305492787218, 3283681283, 210895306835, 108811976755, 299126751463, 169997762578, 320964067512, 46810595430, 200124006517, 212542488664, 257957429350, 38264963251, 54811361423, 184078041157, 201559310388, 226089631782, 317513007175, 133210898503, 44055789690, 126757109763, 173690060879, 200692203637, 296499347507, 13653770398, 93336240179, 249859735555, 309508243459, 4404215811, 35465723925, 261746524224, 359146717224, 81794957315, 259101556934, 23430692867, 136759869458, 2197028925, 363040669780, 50376998915, 337628495875, 40117469208, 297166372886, 94003265574, 177747001347, 269076922386]
  | 6 => [39204749493, 43027071129, 364466798595, 179110674576, 228832837800, 249122259054, 334628978767, 23073914883, 43112202425, 112612933691, 160430030899, 183379689526, 338522931218, 127435210831, 323601891488, 365997129910, 2334130237, 220684353609, 120812077074, 150602711058, 277234974863, 161097056278, 204790956050, 143319498770, 49540169746, 45058162691, 307991937129, 265542238211, 304883433649, 157308944387, 10158800899, 232334491717, 311899390021, 114395185262, 158297751673, 172779700381, 298558619710, 13650428061, 126477926403, 183194484739, 206801272989, 270251458723, 87123427366, 177866145872, 22272671762, 40281702469, 63682641996, 154083655712, 287116493011, 368266182659, 170739105795, 227226025987, 183836606641, 221030187011, 372665024590, 215409557706, 356702355526, 189385801952, 255473877056, 200192426045, 294069600259, 93068787715, 315799240722, 182734880771]
  | 7 => [203142660099, 354349285537, 355267641424, 360472248344, 68640047247, 248113922242, 51870236675, 176437919766, 94330355788, 245021081603, 369588764694, 287481200716, 365791674400, 291688546307, 307970637980, 165405851651, 348785147922, 33371455554, 71078051945, 216259625070, 230426214403, 42934993080, 58160840889, 146808438938, 177349066922, 59021000722, 109304479772, 103307345944, 155908767759, 224531841093, 312038654166, 313589904, 371073351895]
  | _ => []
def Sd1_0_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L6_g0 (c % 8)
  | 1 => Sd1_0_cpT_L6_g1 (c % 8)
  | 2 => Sd1_0_cpT_L6_g2 (c % 8)
  | _ => []
def Sd1_0_cpT_L7_g0 : Nat → List Nat
  | 0 => [186008535215, 274181980222, 501527609584, 524020678718, 531495387311, 196990402578, 272799563929, 285943464075, 466355355740, 170568253585, 202607427811, 149125071050, 373693874401, 533266366482, 52868874479, 131039887422, 583547945022, 579346759819, 4178772143, 618158030986, 102377980144, 418003746834, 517826084940, 296257650830, 334326071517, 418809774320, 515982164187, 487861649426, 638686003375, 19466813502, 140876316785, 33910095968, 135149453426, 628759134410, 629587050514, 86459351259, 176750264556, 183893622998, 385905918150, 500541882566, 585997287649, 623245721745, 161531363399, 261574819984, 357343428835, 373884846168, 639716950040, 26991067139, 142537654343, 166888210450, 600364286173, 194875490375, 505314410558, 98288926858, 315325808830, 75580964904, 335883599933, 400528375826, 424833056989, 516296278019, 531151454279, 20053098733, 61304668387, 324077027404]
  | 1 => [421451595995, 314486161514, 564427620355, 72393949236, 355934666940, 454261801011, 467405701172, 63238045714, 193861124172, 477287219314, 513867251902, 636571091158, 47447605475, 207680307313, 218987561176, 344168595595, 260905894026, 289770438740, 395152457949, 164979212349, 18447401066, 392688238813, 555895095410, 203547279448, 42713350196, 94304534546, 164773298179, 498000461912, 507204993243, 382220239046, 40249131060, 50772181032, 303731769362, 582311608545, 172124733501, 616526971022, 4590338154, 486194085891, 610123972648, 648527151107, 272742809739, 506039304195, 342309339377, 426494329072, 595847676131, 437503983634, 157369106665, 362416308337, 637271605319, 47259385859, 82087510034, 238711537752, 303309651971, 392845328472, 25829965937, 85694152920, 592936697935, 258557346029, 377626951907, 216872648931, 409224019971, 454623363143, 581990612995, 34119942147]
  | 2 => [66377547889, 552990408810, 70253871192, 538293436577, 40336621805, 89945014433, 244700282883, 483233562766, 552209416306, 311187406944, 475738996955, 585315188776, 618593779774, 52520484977, 503519314139, 22436511934, 7760314558, 562657951815, 380062990497, 547581329496, 646792347719, 384364904689, 46113751280, 219266613467, 505563709638, 562834505916, 83579240675, 156646834179, 219151073455, 362827153448, 442972307689, 261718671400, 456304033795, 590766276684, 632976048146, 251542569048, 454205046836, 514144403672, 451633938511, 234439114814, 405000028321, 302974763206, 489880813586, 600920555633, 203710791825, 98267300030, 245420982290, 301431652571, 480135151830, 493279051966, 555898700013, 237685506136, 380009316566, 616690483262, 249665486914, 437776875599, 258417164528, 372369326142, 382699831409, 581696946194, 538262831320, 285991370950, 142844821742, 155988721885]
  | 3 => [48631250947, 68586700990, 555102568466, 636423897307, 55410032842, 188716154883, 450421784778, 564412743776, 66122481854, 398297071758, 217036161238, 281790447832, 449392017629, 421531746492, 626862784731, 384085852387, 461434912846, 514838822983, 538456948798, 171431952476, 234066542663, 372841644248, 294135791678, 96952909876, 215318790147, 25729433802, 299316740286, 472416780306, 262300303363, 567864852568, 23265214666, 46795522285, 407674683580, 309276835858, 635127922890, 38949683436, 241690148926, 620737527900, 358984581336, 518704070674, 331055497234, 341228585066, 522632560702, 203486789650, 254731485424, 269403226196, 48273293315, 335553691666, 262558318737, 270573633539, 652476284946, 485208031294, 642520449103, 226621587644, 267418140905, 229567430659, 565006696451, 197998215366, 89674481880, 398089584865, 364492357698, 265356574804, 193977647144, 442314588178]
  | 4 => [227716366339, 74234200152, 480078397630, 487213891726, 389158731889, 198250332236, 572851028205, 288505200838, 144887054573, 488596570337, 83816611919, 142788067549, 650361372675, 134124732649, 116019691673, 309037236275, 12491685891, 494413938929, 41798992097, 395899961482, 420092575828, 437221130442, 612936843267, 367987392626, 546317598873, 87559569635, 127001559058, 257624637511, 442007290083, 258824601798, 319297290459, 378074956016, 458915971297, 256360382662, 408980357281, 463277522962, 124053815380, 275646513155, 456451752161, 127385010238, 593249828956, 307255771215, 382054236298, 574323753048, 570079576126, 77501104318, 445993320587, 474472972349, 568697159833, 110196752468, 122826260670, 458494378098, 53714419900, 35114975298, 267581653054, 361120530673, 409804275931, 5024317656, 472214732861, 11696799858, 23260495934, 112976920594, 96899366930, 649921036526]
  | 5 => [60659138578, 122229489752, 322320859215, 48209264658, 368082223175, 428813779058, 460811534412, 63077023815, 79968993482, 349862232160, 590455046223, 660902903811, 68802641981, 426349559922, 587813945560, 15224864995, 297481928755, 380123676891, 658596823124, 51413450828, 377659457755, 514335703043, 104100134991, 58321207515, 308463796295, 355806871768, 381600989202, 144836657170, 572373663832, 84799717482, 440376098900, 573956882648, 148998717676, 644739760199, 438895968317, 42880925894, 494577451086, 30859853912, 127552454794, 99334488104, 115155664962, 250256293966, 558516600920, 209173217283, 455860617282, 292218667196, 64370049027, 145881563361, 630800711683, 243528564952, 576858030218, 594560483331, 585699033315, 70509461744, 386159607870, 549767872739, 246285271267, 73997942972, 459086561283, 662928556222, 278361604099, 369380819134, 1730347100, 56206295230]
  | 6 => [465059577859, 608596787218, 15383527520, 25307840728, 15705309420, 26855211227, 451068166206, 571841970403, 54635528411, 377627082844, 6516965521, 19660865734, 255190368296, 503698948167, 624661233682, 635450425542, 3157852178, 206608335070, 219752235233, 593156505676, 122602127412, 203428003946, 375766777927, 154975469656, 513207369799, 39195246790, 138105061609, 161016447216, 542884298896, 556028199152, 313064161478, 513155530977, 65260617944, 368188850194, 452174938178, 534269591771, 231557038104, 583389413521, 43796332782, 537241977069, 452266033223, 49820336216, 131335848176, 370216009768, 110559035471, 128871629040, 280607653891, 518829310150, 655543304195, 149162229913, 506957463713, 462800027790, 608598228995, 52520616126, 89379045592, 176506142959, 189650042994, 323355279574, 446834999380, 549606654189, 456352006206, 127816040623, 140959940827, 251358150769]
  | 7 => [281999310851, 373941403740, 477036806380, 334337146883, 347407777994, 624776577243, 219996618968, 231442808971, 365100859633, 284397535272, 497071882467, 15273885757, 483053338738, 63145705699, 177978999003, 382555258904, 519081427020, 434363236571, 479591923715, 546830876862, 609336295622, 204556337240, 263181565970, 532154679486, 500277116989, 384566493345, 595095978203, 162538717382, 333322780675, 511383502919, 617536028814, 653328908478, 80456843452, 592631759067, 247741284428, 570779173080, 31766741208, 217776848914, 575518408770, 175525724163, 294773981420, 579655696582, 623922053138, 436523171928, 660720975948, 316038578397, 321497268366, 577191477446, 636614541391, 35761029196, 47311224835, 438742417646, 6460211398, 304234954755, 206551580897, 622661664958, 217881706723, 610471641290, 115284312126, 255544852498, 330624466995, 86303309875, 542827544816, 652188450955]
  | _ => []
def Sd1_0_cpT_L7_g1 : Nat → List Nat
  | 0 => [175864086718, 307640205454, 539302494369, 636244525289, 259294298353, 70289457192, 261066653714, 328428159038, 376834555975, 127760597214, 458500866264, 497284874332, 106751787104, 261377687555, 412905046068, 592981065918, 582487441426, 243263733921, 460995952865, 590516846782, 356334305507, 622387462377, 443060584536, 240280142040, 472296783934, 444643803154, 19685638380, 37050777662, 459162255436, 606512349372, 19043975405, 176449388658, 229406671009, 557822247128, 621347274804, 224839860312, 127759286491, 167206584416, 313477038186, 323635642444, 513593180305, 637819551886, 638531272780, 418677129234, 604832464936, 456385954019, 648502771851, 185575407856, 514151153667, 309307834371, 333747585162, 424445411389, 223040897251, 233574236200, 296108490755, 520124170243, 465886969874, 25696337923, 103066108000, 238165229795, 264046575634, 120444223506, 267952914498, 587803328583]
  | 1 => [659127861484, 559586017441, 570864697406, 553586983149, 519470973142, 180183629930, 219703738371, 268882870474, 342788341935, 355932242139, 436151255102, 132404543713, 113691197673, 361407185009, 549348245566, 6757023747, 582700171360, 414651252739, 327348060305, 340491960518, 634892255407, 649335537883, 81768349835, 356497817814, 358459899970, 498934415599, 645874122770, 189719380060, 507205713938, 586953064681, 84833271870, 112176660694, 109848494156, 330061906058, 578812837940, 633895256262, 377644384259, 246739042520, 19207487726, 310573531154, 337063903303, 438778396862, 268427198697, 91129577614, 328779300930, 347723727084, 517825102060, 546572206168, 644023976002, 97678983171, 228113776753, 340673429718, 353817329854, 193771929662, 231298760792, 309034418260, 326315081794, 226409578592, 340686995697, 494976696323, 607384699101, 320283672642, 470517153810, 101488066781]
  | 2 => [280226365532, 311612145682, 662094217278, 644278452366, 252538650695, 503968039148, 628221804547, 634591117396, 643526557792, 647220625598, 615771930642, 641062338656, 133226823698, 49254432839, 579191111756, 250545766492, 117786542156, 244624130275, 248081547356, 21374566538, 192184189070, 413278797912, 175777447954, 323059318787, 495422996721, 531928645708, 613370167375, 406281060355, 530766233603, 539619229923, 566044917921, 361570697278, 117249540158, 191264522243, 268212961468, 453405376650, 585008152579, 324705124430, 342731587803, 538607943698, 49828462814, 199384236273, 506931445993, 522233708765, 169138978878, 54137061437, 327291306182, 386104426640, 131111911427, 160250855486, 297326870666, 113950654625, 288710721769, 312884920381, 169794601012, 185527173361, 227021226211, 397086294087, 452532699139, 645999689926, 276992622833, 546735718545, 583267975356, 179710722246]
  | 3 => [100093591555, 302414561425, 379802091745, 464280748171, 502505930974, 534577873112, 260223205447, 250599702599, 184163958890, 340616675518, 19726270703, 629016297670, 292425433286, 662037463132, 3245867084, 30708137987, 351173083139, 414518280306, 654236647500, 316523020463, 407502127107, 576251822164, 76471664702, 89615564866, 252438577170, 328233910368, 518548029661, 366984101891, 515706519793, 470258483339, 554787733643, 150007775468, 318293999634, 302545567971, 166108921908, 107990155403, 383018860610, 9351069792, 60050636862, 144861691966, 349699899506, 391218921534, 404362821728, 574535565374, 208009298141, 472403738863, 553683386444, 109355794546, 529173119213, 82807488591, 301009797339, 423713636527, 465069211786, 525107134603, 232094105713, 312518311939, 522642915467, 11382030428, 145839882378, 419083452500, 488109047879, 510826381510, 576858292286, 167241253066]
  | 4 => [304785326172, 204200476675, 295169622249, 23412998206, 193168998440, 236346867850, 618214719566, 631358619786, 52705296572, 388512022764, 417259126872, 641891500253, 108938461400, 195667951806, 518947733507, 617350496335, 385684602883, 405664366654, 525581746395, 4015194328, 256172163075, 285790044244, 387870359789, 430679588940, 161343209534, 171673714801, 583936376916, 289452392500, 93498179672, 170291298540, 331470274578, 94693359677, 125966942211, 181657403395, 206666268810, 374654959634, 510141464774, 204202049674, 330842570940, 374013296877, 501068529667, 506477871246, 557174161644, 152810684618, 476090466366, 76414910530, 522165420273, 152844369991, 538691895357, 253890199614, 83109675070, 379379384338, 492061655146, 82971001054, 501688172562, 591727689731, 410306150627, 587248304316, 106823549155, 391162167392, 25680085180, 295859322942, 319624839171, 226235187433]
  | 5 => [229919097022, 419246964880, 538558202072, 52221968624, 209273356350, 325597855747, 174925807760, 191982272702, 428244336801, 70071156977, 165251580129, 311606444094, 360468709537, 408653201484]
  | _ => []
def Sd1_0_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L7_g0 (c % 8)
  | 1 => Sd1_0_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_0_cpT_L8 : Nat → List Nat
  | 0 => [4727354425406, 7283529482280, 8518157336616, 12413320036392, 7087375319101, 7861116731432, 11628876988456, 11633499111486, 2897678630952, 3289371574312, 13959296843837, 15499847729213, 3495210647613, 4334182203453, 1775851339837, 3425555382333, 7973627625512, 11657400483880, 15128313462846, 10696669659198, 15126709403709, 1258925850685, 5028382441533, 10469702434877, 18399120654376, 6983193526333, 12230748209192, 1530275692605]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 3 => Sd1_0_cpT_L3
  | 4 => Sd1_0_cpT_L4
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | 7 => Sd1_0_cpT_L7
  | 8 => Sd1_0_cpT_L8
  | _ => fun _ => []
def Sd1_0_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 4, 6, 6, 6, 10, 12]
  | _ => []
def Sd1_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 4, 9, 11, 14, 15, 19, 19, 22, 22, 24, 24, 28, 31, 31, 35, 37, 39, 42, 43, 43, 47, 49, 51, 51, 53, 55, 56, 60, 61, 64, 69, 71, 71, 72, 73, 75, 76, 81, 85, 85, 85, 86, 92, 92, 96, 96, 98, 100, 100, 100, 100, 105, 106, 109, 111, 113, 114, 114, 117, 119]
  | 1 => [123, 129, 132, 136, 137, 138, 139, 141, 144, 144, 147, 148]
  | _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 7, 10, 13, 17, 19, 21, 24, 26, 29, 30, 31, 32, 35, 35, 40, 43, 46, 48, 49, 54, 54, 55, 56, 57, 58, 59, 59, 59, 60, 64, 69, 69, 75, 75, 75, 79, 82, 88, 88, 90, 98, 102, 102, 103, 103, 104, 105, 107, 107, 110, 112, 115, 117, 119, 120, 123, 125, 129, 129, 131, 133]
  | 1 => [134, 137, 139, 140, 141, 142, 142, 144, 144, 146, 152, 154, 156, 159, 161, 162, 164, 164, 164, 166, 166, 170, 171, 175, 176, 178, 180, 185, 187, 190, 195, 196, 196, 199, 203, 205, 207, 209, 209, 211, 213, 217, 219, 219, 221, 222, 223, 227, 229, 231, 232, 235, 237, 238, 239, 242, 246, 248, 250, 252, 253, 254, 254, 256]
  | 2 => [259, 263, 265, 267, 268, 270, 275, 277, 279, 281, 284, 285, 291, 292, 294, 297, 300, 303, 308, 313, 314, 318, 321, 322, 325, 329, 334, 336, 336, 342, 343, 347, 347, 348, 350, 351, 352, 355, 358, 360, 360, 361, 365, 366, 368, 368, 369, 369, 372, 374, 374, 376, 379, 381, 383, 384, 385, 385, 386, 386, 389, 391, 392, 394]
  | 3 => [396, 397, 399, 400, 405, 406, 406, 407, 408, 409, 411, 415, 417, 419, 419, 423, 427, 428, 432, 433, 434, 435, 437, 441, 447, 448, 450, 452, 453, 454, 455, 458, 458, 458, 459, 462, 465, 467, 469, 471, 471, 473, 475, 477, 479, 483, 484, 485, 487, 489, 493, 494, 497, 499, 500, 502, 507, 509, 511, 512, 513, 515, 518, 519]
  | 4 => [520, 520, 521, 521, 523, 526, 527, 528, 529, 531, 535, 537, 537, 539, 540, 543, 545, 548, 550, 553, 555, 556, 559, 562, 565, 568, 570, 572, 573, 575, 576, 578, 579, 581, 585, 586, 589, 590, 593, 593, 593, 593, 596, 600, 602, 604, 607, 610, 611, 612, 614, 615, 616, 616]
  | _ => []
def Sd1_0_cbT_L6_g0 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 7, 9, 13, 17, 20, 23, 23, 25, 26, 28, 29, 29, 31, 35, 36, 38, 39, 39, 42, 44, 46, 50, 53, 54, 55, 58, 60, 65, 66, 69, 71, 74, 78, 79, 81, 82, 84, 84, 85, 88, 91, 94, 96, 102, 102, 106, 109, 110, 114, 115, 115, 117, 119, 121, 123, 125, 129, 130, 131, 131]
  | 1 => [132, 133, 136, 137, 138, 142, 144, 147, 150, 152, 152, 154, 156, 158, 160, 162, 164, 164, 168, 173, 173, 173, 175, 175, 176, 180, 182, 187, 190, 192, 194, 198, 200, 201, 201, 203, 203, 206, 207, 208, 208, 210, 212, 214, 214, 216, 219, 219, 221, 222, 224, 227, 229, 230, 233, 236, 238, 238, 241, 245, 245, 248, 252, 255]
  | 2 => [257, 260, 262, 265, 265, 267, 269, 269, 271, 272, 273, 275, 276, 278, 279, 281, 281, 281, 284, 288, 289, 289, 290, 295, 295, 297, 299, 300, 300, 300, 302, 303, 303, 304, 305, 307, 310, 314, 317, 320, 320, 321, 325, 325, 327, 328, 329, 332, 334, 338, 339, 340, 341, 343, 345, 345, 347, 349, 351, 354, 356, 357, 359, 361]
  | 3 => [364, 364, 365, 369, 370, 371, 375, 376, 377, 378, 380, 383, 383, 386, 386, 387, 388, 390, 393, 395, 397, 400, 401, 402, 405, 409, 412, 413, 417, 417, 418, 421, 423, 424, 427, 429, 433, 436, 438, 441, 443, 445, 446, 448, 450, 451, 453, 455, 458, 460, 463, 464, 464, 466, 469, 471, 471, 473, 476, 479, 483, 487, 490, 491]
  | 4 => [494, 495, 497, 499, 502, 505, 509, 512, 514, 514, 517, 518, 520, 520, 522, 527, 530, 530, 530, 532, 532, 536, 538, 540, 545, 545, 548, 549, 551, 554, 555, 558, 558, 565, 569, 569, 571, 577, 581, 586, 587, 588, 591, 592, 594, 597, 597, 598, 598, 598, 600, 603, 603, 608, 609, 611, 612, 614, 617, 619, 621, 622, 626, 628]
  | 5 => [630, 633, 634, 635, 637, 638, 639, 641, 644, 645, 646, 647, 649, 653, 655, 660, 661, 664, 666, 666, 668, 672, 673, 674, 676, 678, 678, 681, 682, 685, 685, 687, 689, 692, 693, 693, 697, 697, 699, 702, 704, 708, 711, 712, 714, 714, 717, 718, 726, 726, 727, 727, 727, 728, 730, 730, 732, 735, 737, 740, 741, 744, 745, 748]
  | 6 => [750, 754, 756, 757, 763, 765, 768, 772, 773, 774, 775, 777, 778, 779, 780, 782, 784, 787, 789, 790, 791, 795, 796, 799, 799, 800, 801, 802, 803, 805, 807, 807, 809, 811, 812, 817, 817, 823, 824, 826, 828, 830, 831, 833, 837, 841, 841, 842, 844, 846, 846, 847, 851, 852, 854, 854, 854, 857, 859, 862, 862, 867, 870, 875]
  | 7 => [876, 878, 879, 881, 884, 887, 888, 890, 892, 893, 894, 898, 898, 900, 901, 902, 902, 905, 908, 910, 913, 915, 917, 918, 918, 919, 923, 925, 929, 933, 937, 943, 944, 945, 945, 949, 949, 952, 954, 956, 957, 958, 958, 959, 961, 961, 961, 963, 967, 969, 970, 972, 975, 981, 982, 983, 987, 989, 990, 991, 994, 995, 997, 999]
  | _ => []
def Sd1_0_cbT_L6_g1 : Nat → List Nat
  | 0 => [999, 999, 1004, 1005, 1005, 1010, 1013, 1016, 1019, 1020, 1022, 1024, 1028, 1029, 1029, 1031, 1033, 1035, 1037, 1040, 1041, 1043, 1045, 1047, 1048, 1050, 1051, 1055, 1056, 1058, 1061, 1061, 1067, 1072, 1077, 1079, 1081, 1084, 1086, 1087, 1087, 1088, 1089, 1090, 1091, 1093, 1095, 1096, 1097, 1099, 1101, 1103, 1106, 1106, 1108, 1110, 1112, 1116, 1116, 1118, 1121, 1122, 1125, 1127]
  | 1 => [1129, 1132, 1136, 1139, 1144, 1149, 1149, 1152, 1156, 1156, 1156, 1160, 1160, 1162, 1163, 1166, 1168, 1170, 1173, 1174, 1176, 1177, 1179, 1182, 1185, 1185, 1187, 1188, 1192, 1193, 1194, 1194, 1196, 1198, 1202, 1204, 1206, 1209, 1212, 1219, 1224, 1224, 1226, 1229, 1233, 1236, 1237, 1238, 1240, 1241, 1243, 1245, 1246, 1247, 1250, 1251, 1254, 1259, 1260, 1262, 1263, 1269, 1271, 1274]
  | 2 => [1275, 1277, 1281, 1284, 1288, 1292, 1293, 1294, 1295, 1296, 1297, 1301, 1305, 1305, 1305, 1307, 1308, 1309, 1312, 1315, 1320, 1321, 1325, 1327, 1330, 1330, 1331, 1333, 1335, 1337, 1339, 1342, 1343, 1346, 1347, 1351, 1358, 1361, 1362, 1365, 1367, 1367, 1368, 1369, 1371, 1373, 1375, 1380, 1381, 1382, 1382, 1387, 1391, 1393, 1395, 1395, 1397, 1399, 1401, 1403, 1405, 1407, 1408, 1410]
  | 3 => [1411, 1414, 1415, 1418, 1419, 1419, 1421, 1423, 1423, 1424, 1426, 1427, 1429, 1431, 1432, 1433, 1435, 1437, 1437, 1438, 1441, 1445, 1447, 1450, 1452, 1455, 1458, 1460, 1462, 1463, 1465, 1465, 1467, 1469, 1471, 1474, 1476, 1478, 1480, 1483, 1485, 1487, 1489, 1493, 1494, 1497, 1499, 1503, 1505, 1505]
  | _ => []
def Sd1_0_cbT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cbT_L6_g0 (c % 8)
  | 1 => Sd1_0_cbT_L6_g1 (c % 8)
  | _ => []
def Sd1_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 5, 6, 9, 11, 12, 14, 14, 17, 17, 18, 20, 23, 27, 29, 31, 33, 35, 35, 40, 42, 47, 51, 53, 53, 55, 57, 61, 63, 65, 65, 65, 67, 71, 75, 76, 80, 83, 84, 86, 87, 87, 88, 93, 94, 98, 100, 104, 106, 109, 110, 111, 111, 113, 118, 121, 123, 127, 128, 128, 130]
  | 1 => [132, 132, 133, 135, 137, 141, 141, 143, 144, 146, 149, 150, 150, 151, 154, 159, 163, 166, 167, 169, 172, 173, 173, 178, 179, 182, 184, 188, 189, 190, 192, 192, 192, 196, 200, 202, 203, 205, 207, 208, 211, 214, 215, 217, 220, 222, 225, 227, 230, 232, 234, 235, 238, 240, 243, 244, 245, 247, 249, 250, 252, 253, 254, 255]
  | 2 => [256, 257, 258, 258, 259, 259, 260, 261, 263, 264, 266, 269, 270, 272, 274, 279, 281, 285, 285, 288, 289, 292, 295, 297, 298, 300, 301, 302, 303, 305, 308, 309, 309, 313, 315, 317, 318, 320, 322, 323, 327, 332, 335, 339, 339, 342, 343, 347, 349, 349, 352, 354, 355, 356, 357, 359, 363, 365, 365, 366, 366, 369, 372, 373]
  | 3 => [376, 377, 380, 382, 386, 388, 390, 392, 394, 400, 404, 405, 407, 409, 414, 414, 415, 416, 419, 419, 420, 422, 424, 425, 427, 428, 433, 435, 437, 439, 444, 445, 445, 451, 454, 457, 459, 461, 461, 465, 469, 472, 473, 474, 475, 480, 482, 483, 484, 487, 491, 493, 497, 500, 502, 504, 506, 509, 509, 512, 516, 517, 521, 523]
  | 4 => [524, 528, 529, 532, 534, 535, 537, 538, 542, 542, 542, 547, 548, 548, 549, 552, 555, 555, 555, 557, 559, 561, 564, 568, 569, 569, 571, 572, 572, 573, 577, 579, 580, 581, 587, 588, 590, 591, 593, 594, 597, 598, 598, 599, 603, 606, 608, 612, 613, 613, 614, 616, 618, 619, 625, 629, 633, 637, 639, 643, 644, 644, 650, 650]
  | 5 => [652, 653, 654, 655, 655, 656, 656, 659, 660, 662, 667, 671, 672, 672, 677, 679, 680, 683, 683, 684, 685, 688, 690, 691, 694, 698, 699, 699, 699, 700, 703, 704, 708, 710, 711, 712, 714, 715, 716, 716, 718, 720, 723, 726, 731, 733, 735, 736, 737, 738, 739, 741, 748, 751, 753, 755, 758, 760, 761, 765, 765, 765, 766, 766]
  | 6 => [767, 768, 769, 769, 771, 771, 771, 772, 772, 776, 776, 780, 784, 787, 792, 795, 795, 796, 799, 805, 805, 806, 811, 813, 813, 815, 815, 817, 818, 818, 821, 824, 826, 828, 831, 835, 838, 841, 842, 844, 846]
  | _ => []
def Sd1_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 1, 4, 4, 8, 12, 14, 14, 14, 16, 19, 21, 25, 27, 27, 28]
  | _ => []
def Sd1_0_cbT : Nat → Nat → List Nat
  | 3 => Sd1_0_cbT_L3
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
  | 0 => checkCutEntry dom_d3_0 roots_d3_0 8 s ws hint
  | 1 => checkCutEntry dom_d9_8 roots_d9_8 8 s ws hint
  | 2 => checkCutEntry dom_d17_0 roots_d17_0 7 s ws hint
  | 3 => checkCutEntry dom_d29_0 roots_d29_0 4 s ws hint
  | 4 => checkCutEntry dom_d19_0 roots_d19_0 5 s ws hint
  | 5 => checkCutEntry dom_d5_4 roots_d5_4 6 s ws hint
  | 6 => checkCutEntry dom_d37_4 roots_d37_4 5 s ws hint
  | 7 => checkCutEntry dom_d65_0 roots_d65_0 6 s ws hint
  | 8 => checkCutEntry dom_d11_0 roots_d11_0 5 s ws hint
  | 9 => checkCutEntry dom_d35_0 roots_d35_0 5 s ws hint
  | 10 => checkCutEntry dom_d67_0 roots_d67_0 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d29_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_0 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z2 : ∀ i, 0 ≤ i → i < 2 → Sd1_0_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 2) 2 0 = true)
theorem Sd1_0_z3_0 : span (Sd1_0_Z 3) 4 0 = true := by decide +kernel
theorem Sd1_0_z3_1 : span (Sd1_0_Z 3) 4 4 = true := by decide +kernel
theorem Sd1_0_z3_2 : span (Sd1_0_Z 3) 4 8 = true := by decide +kernel
theorem Sd1_0_z3_3 : span (Sd1_0_Z 3) 3 12 = true := by decide +kernel
theorem Sd1_0_z3 : ∀ i, 0 ≤ i → i < 15 → Sd1_0_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_0_z3_0 i (by omega) (by omega) else span_ok Sd1_0_z3_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_0_z3_2 i (by omega) (by omega) else span_ok Sd1_0_z3_3 i (by omega) (by omega)))
theorem Sd1_0_z4_0 : span (Sd1_0_Z 4) 4 0 = true := by decide +kernel
theorem Sd1_0_z4_1 : span (Sd1_0_Z 4) 4 4 = true := by decide +kernel
theorem Sd1_0_z4_2 : span (Sd1_0_Z 4) 4 8 = true := by decide +kernel
theorem Sd1_0_z4_3 : span (Sd1_0_Z 4) 4 12 = true := by decide +kernel
theorem Sd1_0_z4_4 : span (Sd1_0_Z 4) 4 16 = true := by decide +kernel
theorem Sd1_0_z4_5 : span (Sd1_0_Z 4) 4 20 = true := by decide +kernel
theorem Sd1_0_z4_6 : span (Sd1_0_Z 4) 4 24 = true := by decide +kernel
theorem Sd1_0_z4_7 : span (Sd1_0_Z 4) 4 28 = true := by decide +kernel
theorem Sd1_0_z4_8 : span (Sd1_0_Z 4) 4 32 = true := by decide +kernel
theorem Sd1_0_z4_9 : span (Sd1_0_Z 4) 4 36 = true := by decide +kernel
theorem Sd1_0_z4_10 : span (Sd1_0_Z 4) 4 40 = true := by decide +kernel
theorem Sd1_0_z4_11 : span (Sd1_0_Z 4) 4 44 = true := by decide +kernel
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 48 → Sd1_0_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 24 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd1_0_z4_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd1_0_z4_1 i (by omega) (by omega) else span_ok Sd1_0_z4_2 i (by omega) (by omega))) else (if h2 : i < 16 then span_ok Sd1_0_z4_3 i (by omega) (by omega) else (if h3 : i < 20 then span_ok Sd1_0_z4_4 i (by omega) (by omega) else span_ok Sd1_0_z4_5 i (by omega) (by omega)))) else (if h1 : i < 36 then (if h2 : i < 28 then span_ok Sd1_0_z4_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd1_0_z4_7 i (by omega) (by omega) else span_ok Sd1_0_z4_8 i (by omega) (by omega))) else (if h2 : i < 40 then span_ok Sd1_0_z4_9 i (by omega) (by omega) else (if h3 : i < 44 then span_ok Sd1_0_z4_10 i (by omega) (by omega) else span_ok Sd1_0_z4_11 i (by omega) (by omega)))))
theorem Sd1_0_z5_0 : span (Sd1_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_0_z5_1 : span (Sd1_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_0_z5_2 : span (Sd1_0_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_0_z5_3 : span (Sd1_0_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_0_z5_4 : span (Sd1_0_Z 5) 4 16 = true := by decide +kernel
theorem Sd1_0_z5_5 : span (Sd1_0_Z 5) 4 20 = true := by decide +kernel
theorem Sd1_0_z5_6 : span (Sd1_0_Z 5) 4 24 = true := by decide +kernel
theorem Sd1_0_z5_7 : span (Sd1_0_Z 5) 4 28 = true := by decide +kernel
theorem Sd1_0_z5_8 : span (Sd1_0_Z 5) 4 32 = true := by decide +kernel
theorem Sd1_0_z5_9 : span (Sd1_0_Z 5) 4 36 = true := by decide +kernel
theorem Sd1_0_z5_10 : span (Sd1_0_Z 5) 4 40 = true := by decide +kernel
theorem Sd1_0_z5_11 : span (Sd1_0_Z 5) 4 44 = true := by decide +kernel
theorem Sd1_0_z5_12 : span (Sd1_0_Z 5) 4 48 = true := by decide +kernel
theorem Sd1_0_z5_13 : span (Sd1_0_Z 5) 4 52 = true := by decide +kernel
theorem Sd1_0_z5_14 : span (Sd1_0_Z 5) 4 56 = true := by decide +kernel
theorem Sd1_0_z5_15 : span (Sd1_0_Z 5) 4 60 = true := by decide +kernel
theorem Sd1_0_z5_16 : span (Sd1_0_Z 5) 4 64 = true := by decide +kernel
theorem Sd1_0_z5_17 : span (Sd1_0_Z 5) 4 68 = true := by decide +kernel
theorem Sd1_0_z5_18 : span (Sd1_0_Z 5) 4 72 = true := by decide +kernel
theorem Sd1_0_z5_19 : span (Sd1_0_Z 5) 4 76 = true := by decide +kernel
theorem Sd1_0_z5_20 : span (Sd1_0_Z 5) 4 80 = true := by decide +kernel
theorem Sd1_0_z5_21 : span (Sd1_0_Z 5) 4 84 = true := by decide +kernel
theorem Sd1_0_z5_22 : span (Sd1_0_Z 5) 4 88 = true := by decide +kernel
theorem Sd1_0_z5_23 : span (Sd1_0_Z 5) 4 92 = true := by decide +kernel
theorem Sd1_0_z5_24 : span (Sd1_0_Z 5) 4 96 = true := by decide +kernel
theorem Sd1_0_z5_25 : span (Sd1_0_Z 5) 4 100 = true := by decide +kernel
theorem Sd1_0_z5_26 : span (Sd1_0_Z 5) 1 104 = true := by decide +kernel
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 105 → Sd1_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 52 then (if h1 : i < 24 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok Sd1_0_z5_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok Sd1_0_z5_1 i (by omega) (by omega) else span_ok Sd1_0_z5_2 i (by omega) (by omega))) else (if h3 : i < 16 then span_ok Sd1_0_z5_3 i (by omega) (by omega) else (if h4 : i < 20 then span_ok Sd1_0_z5_4 i (by omega) (by omega) else span_ok Sd1_0_z5_5 i (by omega) (by omega)))) else (if h2 : i < 36 then (if h3 : i < 28 then span_ok Sd1_0_z5_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok Sd1_0_z5_7 i (by omega) (by omega) else span_ok Sd1_0_z5_8 i (by omega) (by omega))) else (if h3 : i < 44 then (if h4 : i < 40 then span_ok Sd1_0_z5_9 i (by omega) (by omega) else span_ok Sd1_0_z5_10 i (by omega) (by omega)) else (if h4 : i < 48 then span_ok Sd1_0_z5_11 i (by omega) (by omega) else span_ok Sd1_0_z5_12 i (by omega) (by omega))))) else (if h1 : i < 80 then (if h2 : i < 64 then (if h3 : i < 56 then span_ok Sd1_0_z5_13 i (by omega) (by omega) else (if h4 : i < 60 then span_ok Sd1_0_z5_14 i (by omega) (by omega) else span_ok Sd1_0_z5_15 i (by omega) (by omega))) else (if h3 : i < 72 then (if h4 : i < 68 then span_ok Sd1_0_z5_16 i (by omega) (by omega) else span_ok Sd1_0_z5_17 i (by omega) (by omega)) else (if h4 : i < 76 then span_ok Sd1_0_z5_18 i (by omega) (by omega) else span_ok Sd1_0_z5_19 i (by omega) (by omega)))) else (if h2 : i < 92 then (if h3 : i < 84 then span_ok Sd1_0_z5_20 i (by omega) (by omega) else (if h4 : i < 88 then span_ok Sd1_0_z5_21 i (by omega) (by omega) else span_ok Sd1_0_z5_22 i (by omega) (by omega))) else (if h3 : i < 100 then (if h4 : i < 96 then span_ok Sd1_0_z5_23 i (by omega) (by omega) else span_ok Sd1_0_z5_24 i (by omega) (by omega)) else (if h4 : i < 104 then span_ok Sd1_0_z5_25 i (by omega) (by omega) else span_ok Sd1_0_z5_26 i (by omega) (by omega))))))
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
theorem Sd1_0_z6_18 : span (Sd1_0_Z 6) 4 72 = true := by decide +kernel
theorem Sd1_0_z6_19 : span (Sd1_0_Z 6) 4 76 = true := by decide +kernel
theorem Sd1_0_z6_20 : span (Sd1_0_Z 6) 4 80 = true := by decide +kernel
theorem Sd1_0_z6_21 : span (Sd1_0_Z 6) 4 84 = true := by decide +kernel
theorem Sd1_0_z6_22 : span (Sd1_0_Z 6) 4 88 = true := by decide +kernel
theorem Sd1_0_z6_23 : span (Sd1_0_Z 6) 4 92 = true := by decide +kernel
theorem Sd1_0_z6_24 : span (Sd1_0_Z 6) 4 96 = true := by decide +kernel
theorem Sd1_0_z6_25 : span (Sd1_0_Z 6) 4 100 = true := by decide +kernel
theorem Sd1_0_z6_26 : span (Sd1_0_Z 6) 4 104 = true := by decide +kernel
theorem Sd1_0_z6_27 : span (Sd1_0_Z 6) 4 108 = true := by decide +kernel
theorem Sd1_0_z6_28 : span (Sd1_0_Z 6) 4 112 = true := by decide +kernel
theorem Sd1_0_z6_29 : span (Sd1_0_Z 6) 4 116 = true := by decide +kernel
theorem Sd1_0_z6_30 : span (Sd1_0_Z 6) 4 120 = true := by decide +kernel
theorem Sd1_0_z6_31 : span (Sd1_0_Z 6) 4 124 = true := by decide +kernel
theorem Sd1_0_z6_32 : span (Sd1_0_Z 6) 4 128 = true := by decide +kernel
theorem Sd1_0_z6_33 : span (Sd1_0_Z 6) 4 132 = true := by decide +kernel
theorem Sd1_0_z6_34 : span (Sd1_0_Z 6) 4 136 = true := by decide +kernel
theorem Sd1_0_z6_35 : span (Sd1_0_Z 6) 4 140 = true := by decide +kernel
theorem Sd1_0_z6_36 : span (Sd1_0_Z 6) 4 144 = true := by decide +kernel
theorem Sd1_0_z6_37 : span (Sd1_0_Z 6) 4 148 = true := by decide +kernel
theorem Sd1_0_z6_38 : span (Sd1_0_Z 6) 4 152 = true := by decide +kernel
theorem Sd1_0_z6_39 : span (Sd1_0_Z 6) 4 156 = true := by decide +kernel
theorem Sd1_0_z6_40 : span (Sd1_0_Z 6) 4 160 = true := by decide +kernel
theorem Sd1_0_z6_41 : span (Sd1_0_Z 6) 4 164 = true := by decide +kernel
theorem Sd1_0_z6_42 : span (Sd1_0_Z 6) 4 168 = true := by decide +kernel
theorem Sd1_0_z6_43 : span (Sd1_0_Z 6) 4 172 = true := by decide +kernel
theorem Sd1_0_z6_44 : span (Sd1_0_Z 6) 4 176 = true := by decide +kernel
theorem Sd1_0_z6_45 : span (Sd1_0_Z 6) 4 180 = true := by decide +kernel
theorem Sd1_0_z6_46 : span (Sd1_0_Z 6) 4 184 = true := by decide +kernel
theorem Sd1_0_z6_47 : span (Sd1_0_Z 6) 4 188 = true := by decide +kernel
theorem Sd1_0_z6_48 : span (Sd1_0_Z 6) 4 192 = true := by decide +kernel
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 196 → Sd1_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 96 then (if h1 : i < 48 then (if h2 : i < 24 then (if h3 : i < 12 then (if h4 : i < 4 then span_ok Sd1_0_z6_0 i (by omega) (by omega) else (if h5 : i < 8 then span_ok Sd1_0_z6_1 i (by omega) (by omega) else span_ok Sd1_0_z6_2 i (by omega) (by omega))) else (if h4 : i < 16 then span_ok Sd1_0_z6_3 i (by omega) (by omega) else (if h5 : i < 20 then span_ok Sd1_0_z6_4 i (by omega) (by omega) else span_ok Sd1_0_z6_5 i (by omega) (by omega)))) else (if h3 : i < 36 then (if h4 : i < 28 then span_ok Sd1_0_z6_6 i (by omega) (by omega) else (if h5 : i < 32 then span_ok Sd1_0_z6_7 i (by omega) (by omega) else span_ok Sd1_0_z6_8 i (by omega) (by omega))) else (if h4 : i < 40 then span_ok Sd1_0_z6_9 i (by omega) (by omega) else (if h5 : i < 44 then span_ok Sd1_0_z6_10 i (by omega) (by omega) else span_ok Sd1_0_z6_11 i (by omega) (by omega))))) else (if h2 : i < 72 then (if h3 : i < 60 then (if h4 : i < 52 then span_ok Sd1_0_z6_12 i (by omega) (by omega) else (if h5 : i < 56 then span_ok Sd1_0_z6_13 i (by omega) (by omega) else span_ok Sd1_0_z6_14 i (by omega) (by omega))) else (if h4 : i < 64 then span_ok Sd1_0_z6_15 i (by omega) (by omega) else (if h5 : i < 68 then span_ok Sd1_0_z6_16 i (by omega) (by omega) else span_ok Sd1_0_z6_17 i (by omega) (by omega)))) else (if h3 : i < 84 then (if h4 : i < 76 then span_ok Sd1_0_z6_18 i (by omega) (by omega) else (if h5 : i < 80 then span_ok Sd1_0_z6_19 i (by omega) (by omega) else span_ok Sd1_0_z6_20 i (by omega) (by omega))) else (if h4 : i < 88 then span_ok Sd1_0_z6_21 i (by omega) (by omega) else (if h5 : i < 92 then span_ok Sd1_0_z6_22 i (by omega) (by omega) else span_ok Sd1_0_z6_23 i (by omega) (by omega)))))) else (if h1 : i < 144 then (if h2 : i < 120 then (if h3 : i < 108 then (if h4 : i < 100 then span_ok Sd1_0_z6_24 i (by omega) (by omega) else (if h5 : i < 104 then span_ok Sd1_0_z6_25 i (by omega) (by omega) else span_ok Sd1_0_z6_26 i (by omega) (by omega))) else (if h4 : i < 112 then span_ok Sd1_0_z6_27 i (by omega) (by omega) else (if h5 : i < 116 then span_ok Sd1_0_z6_28 i (by omega) (by omega) else span_ok Sd1_0_z6_29 i (by omega) (by omega)))) else (if h3 : i < 132 then (if h4 : i < 124 then span_ok Sd1_0_z6_30 i (by omega) (by omega) else (if h5 : i < 128 then span_ok Sd1_0_z6_31 i (by omega) (by omega) else span_ok Sd1_0_z6_32 i (by omega) (by omega))) else (if h4 : i < 136 then span_ok Sd1_0_z6_33 i (by omega) (by omega) else (if h5 : i < 140 then span_ok Sd1_0_z6_34 i (by omega) (by omega) else span_ok Sd1_0_z6_35 i (by omega) (by omega))))) else (if h2 : i < 168 then (if h3 : i < 156 then (if h4 : i < 148 then span_ok Sd1_0_z6_36 i (by omega) (by omega) else (if h5 : i < 152 then span_ok Sd1_0_z6_37 i (by omega) (by omega) else span_ok Sd1_0_z6_38 i (by omega) (by omega))) else (if h4 : i < 160 then span_ok Sd1_0_z6_39 i (by omega) (by omega) else (if h5 : i < 164 then span_ok Sd1_0_z6_40 i (by omega) (by omega) else span_ok Sd1_0_z6_41 i (by omega) (by omega)))) else (if h3 : i < 180 then (if h4 : i < 172 then span_ok Sd1_0_z6_42 i (by omega) (by omega) else (if h5 : i < 176 then span_ok Sd1_0_z6_43 i (by omega) (by omega) else span_ok Sd1_0_z6_44 i (by omega) (by omega))) else (if h4 : i < 188 then (if h5 : i < 184 then span_ok Sd1_0_z6_45 i (by omega) (by omega) else span_ok Sd1_0_z6_46 i (by omega) (by omega)) else (if h5 : i < 192 then span_ok Sd1_0_z6_47 i (by omega) (by omega) else span_ok Sd1_0_z6_48 i (by omega) (by omega)))))))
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
theorem Sd1_0_z7_22 : span (Sd1_0_Z 7) 4 88 = true := by decide +kernel
theorem Sd1_0_z7_23 : span (Sd1_0_Z 7) 4 92 = true := by decide +kernel
theorem Sd1_0_z7_24 : span (Sd1_0_Z 7) 4 96 = true := by decide +kernel
theorem Sd1_0_z7_25 : span (Sd1_0_Z 7) 4 100 = true := by decide +kernel
theorem Sd1_0_z7_26 : span (Sd1_0_Z 7) 4 104 = true := by decide +kernel
theorem Sd1_0_z7_27 : span (Sd1_0_Z 7) 4 108 = true := by decide +kernel
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 112 → Sd1_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 56 then (if h1 : i < 28 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok Sd1_0_z7_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok Sd1_0_z7_1 i (by omega) (by omega) else span_ok Sd1_0_z7_2 i (by omega) (by omega))) else (if h3 : i < 20 then (if h4 : i < 16 then span_ok Sd1_0_z7_3 i (by omega) (by omega) else span_ok Sd1_0_z7_4 i (by omega) (by omega)) else (if h4 : i < 24 then span_ok Sd1_0_z7_5 i (by omega) (by omega) else span_ok Sd1_0_z7_6 i (by omega) (by omega)))) else (if h2 : i < 40 then (if h3 : i < 32 then span_ok Sd1_0_z7_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_0_z7_8 i (by omega) (by omega) else span_ok Sd1_0_z7_9 i (by omega) (by omega))) else (if h3 : i < 48 then (if h4 : i < 44 then span_ok Sd1_0_z7_10 i (by omega) (by omega) else span_ok Sd1_0_z7_11 i (by omega) (by omega)) else (if h4 : i < 52 then span_ok Sd1_0_z7_12 i (by omega) (by omega) else span_ok Sd1_0_z7_13 i (by omega) (by omega))))) else (if h1 : i < 84 then (if h2 : i < 68 then (if h3 : i < 60 then span_ok Sd1_0_z7_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok Sd1_0_z7_15 i (by omega) (by omega) else span_ok Sd1_0_z7_16 i (by omega) (by omega))) else (if h3 : i < 76 then (if h4 : i < 72 then span_ok Sd1_0_z7_17 i (by omega) (by omega) else span_ok Sd1_0_z7_18 i (by omega) (by omega)) else (if h4 : i < 80 then span_ok Sd1_0_z7_19 i (by omega) (by omega) else span_ok Sd1_0_z7_20 i (by omega) (by omega)))) else (if h2 : i < 96 then (if h3 : i < 88 then span_ok Sd1_0_z7_21 i (by omega) (by omega) else (if h4 : i < 92 then span_ok Sd1_0_z7_22 i (by omega) (by omega) else span_ok Sd1_0_z7_23 i (by omega) (by omega))) else (if h3 : i < 104 then (if h4 : i < 100 then span_ok Sd1_0_z7_24 i (by omega) (by omega) else span_ok Sd1_0_z7_25 i (by omega) (by omega)) else (if h4 : i < 108 then span_ok Sd1_0_z7_26 i (by omega) (by omega) else span_ok Sd1_0_z7_27 i (by omega) (by omega))))))
theorem Sd1_0_z8_0 : span (Sd1_0_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_0_z8_1 : span (Sd1_0_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_0_z8_2 : span (Sd1_0_Z 8) 4 8 = true := by decide +kernel
theorem Sd1_0_z8_3 : span (Sd1_0_Z 8) 4 12 = true := by decide +kernel
theorem Sd1_0_z8_4 : span (Sd1_0_Z 8) 2 16 = true := by decide +kernel
theorem Sd1_0_z8 : ∀ i, 0 ≤ i → i < 18 → Sd1_0_Z 8 i = true := fun i _ hi =>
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
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 24, 25)] (by decide +kernel) (by decide +kernel) low_d1_0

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 15]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112124__k11_aux

theorem PEqualNP.Outside.V_meta_112124__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458427413471997540171776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458427413471997540171776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112124__k11_aux.upper, PEqualNP.Outside.V_meta_112124__k11_aux.lower⟩
