import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113209__k12_aux

def tabT : ℕ := 0xfffffffffeeef000 * 2 ^ 64 + 0xffccf000c0000000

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

def dom_d15_6 : Nat := (18014673391583296 * 18446744073709551616 + 18014673391583296)
set_option maxRecDepth 100000 in
def roots_d15_6 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_6_pairsG : List (Nat × Nat) := [(22, 54), (22, 86), (38, 54), (38, 102), (70, 86), (70, 102)]
set_option maxRecDepth 100000 in
def Sd15_6_r1sG : List Nat := [22, 22, 38, 38, 70, 70]
set_option maxRecDepth 100000 in
def Sd15_6_r2sG : List Nat := [54, 86, 54, 102, 86, 102]
def Sd15_6_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_6_pool6G : List Nat := []
def Sd15_6_xsM : List Nat := roots_d15_6.map (· &&& dom_d15_6)
def Sd15_6_goalM : Nat := goalT &&& dom_d15_6
def Sd15_6_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_6_dictT : Nat → List Nat
  | 0 => [(18014398513676288 * 18446744073709551616 + 18014398513676288), (18014673387388928 * 18446744073709551616 + 18014673387388928), (18014673391583296 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_6_wireAt (i : Nat) : Nat := (Sd15_6_dictT (i / 64)).getD (i % 64) 0
def Sd15_6_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_6_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_6_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_6_stT_L2
  | 3 => Sd15_6_stT_L3
  | _ => fun _ => []
def Sd15_6_SS (s j : Nat) : List Nat := ((Sd15_6_stT s (j / 64)).getD (j % 64) []).map Sd15_6_wireAt
def Sd15_6_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_6_SS s j).map (fun w => (w, projBit Sd15_6_r1sG w, projBit Sd15_6_r2sG w))
theorem Sd15_6_SD_eq (s j : Nat) :
    Sd15_6_SD s j = (Sd15_6_SS s j).map (fun w => (w, projBit Sd15_6_r1sG w, projBit Sd15_6_r2sG w)) := rfl
def Sd15_6_htAt (s i : Nat) : Nat := hk 0 (Sd15_6_SS s i)
def Sd15_6_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_6_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_6_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_6_btT : Nat → Nat → List Nat
  | 2 => Sd15_6_btT_L2
  | 3 => Sd15_6_btT_L3
  | _ => fun _ => []
def Sd15_6_btAt (s b : Nat) : Nat := (Sd15_6_btT s (b / 64)).getD (b % 64) 0
def Sd15_6_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_6_htAt s) (Sd15_6_NN s) h1 4 (Sd15_6_btAt s (h1 % Sd15_6_BM s))
def Sd15_6_idx (s : Nat) (zs : List Nat) : Nat := Sd15_6_idxH s (hk 0 zs)
def Sd15_6_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_6_CM : Nat → Nat
  | _ => 1
def Sd15_6_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_6_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_6_cbAt (s b : Nat) : Nat := (Sd15_6_cbT s (b / 64)).getD (b % 64) 0
def Sd15_6_cpAt (s i : Nat) : Nat := (Sd15_6_cpT s (i / 64)).getD (i % 64) 0
def Sd15_6_cvAt (k : Nat) : Nat :=
  let e := (Sd15_6_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_6_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_6_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_6_cpAt s) (fun k => Sd15_6_checkCutByIdx s ws (Sd15_6_cvAt k)) (h1 / Sd15_6_CM s) 12
    (Sd15_6_cbAt s (h1 % Sd15_6_CM s)) (Sd15_6_cbAt s (h1 % Sd15_6_CM s + 1))
def Sd15_6_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_6_cutHitH s (hk 0 ws) ws
theorem Sd15_6_cutHitH_sound {u ys} (h : Sd15_6_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_6 Sd15_6_goalM u ys := by
  unfold Sd15_6_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_6_checkCutByIdx u ys (Sd15_6_cvAt k) = true := hk1
  unfold Sd15_6_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_6_cutHit_sound {u ys} (h : Sd15_6_cutHit u ys = true) : ¬ RunD dom_d15_6 Sd15_6_goalM u ys := Sd15_6_cutHitH_sound h
def Sd15_6_symsG : List (List (Nat × Nat)) := []
theorem Sd15_6_symsG_ok : Sd15_6_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_6 == dom_d15_6) && (applyMoves ms Sd15_6_goalM == Sd15_6_goalM)) = true := by decide +kernel
def Sd15_6_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_6_xsG : List Nat := [(18014398513676288 * 18446744073709551616 + 18014398513676288), (18014673387388928 * 18446744073709551616 + 18014673387388928), (18014673391583296 * 18446744073709551616 + 0)]
def Sd15_6_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_6_symsG cz (hk 0 cz)
def Sd15_6_oriC (zs : List Nat) : List Nat := capply dom_d15_6 Sd15_6_goalM (csel (ckeys Sd15_6_xsG Sd15_6_goalM zs) Sd15_6_netG) zs
def Sd15_6_ori (zs : List Nat) : List Nat := Sd15_6_oriP (Sd15_6_oriC zs)
theorem Sd15_6_ori_ok {u ys} (h : RunD dom_d15_6 Sd15_6_goalM u ys) : RunD dom_d15_6 Sd15_6_goalM u (Sd15_6_ori ys) :=
  pickMin_runD 0 (Sd15_6_oriC ys) (capply_runD (csel (ckeys Sd15_6_xsG Sd15_6_goalM ys) Sd15_6_netG) ys h) Sd15_6_symsG (Sd15_6_oriC ys) (hk 0 (Sd15_6_oriC ys)) Sd15_6_symsG_ok (capply_runD (csel (ckeys Sd15_6_xsG Sd15_6_goalM ys) Sd15_6_netG) ys h)
def Sd15_6_Z (s : Nat) := bar dom_d15_6 Sd15_6_goalM Sd15_6_pairsG Sd15_6_r1sG Sd15_6_r2sG Sd15_6_mpG Sd15_6_SD Sd15_6_SS Sd15_6_NN Sd15_6_htAt Sd15_6_idxH Sd15_6_ori 0 Sd15_6_pool6G Sd15_6_cutHitH s
theorem Sd15_6_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_6_Z 0 i = true := by omega
theorem Sd15_6_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_6_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_6_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_6_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_6_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_6_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_6_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_6_Z 3) 1 0 = true)
theorem Sd15_6_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_6_NN s, Sd15_6_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_6_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_6_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_6_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_6_z3 i (Nat.zero_le i) hi
def Sd15_6_RootG (s : Nat) : Bool :=
  scr dom_d15_6 Sd15_6_goalM s Sd15_6_pool6G Sd15_6_xsM || Sd15_6_cutHit s (Sd15_6_ori Sd15_6_xsM) || found Sd15_6_SS Sd15_6_NN Sd15_6_idx s (Sd15_6_ori Sd15_6_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_6_rootChecked : span Sd15_6_RootG 2 2 = true := by decide +kernel
theorem Sd15_6_proper_failG : ∀ zs ∈ Sd15_6_xsM.sublists, zs ≠ Sd15_6_xsM → unorientedCov Sd15_6_pairsG zs = false := by decide +kernel
theorem Sd15_6_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_6 Sd15_6_goalM s Sd15_6_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_6_rootChecked s hmin (by omega)
  unfold Sd15_6_RootG at hr
  rw [scr_no Sd15_6_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_6_cutHit_sound hcut (Sd15_6_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_6_SD_eq (by decide +kernel) Sd15_6_ori_ok Sd15_6_cutHitH_sound Sd15_6_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_6_ori_ok h))
theorem Sd15_6_noCircuit : Lower dom_d15_6 roots_d15_6 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_6_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_6_proper_failG Sd15_6_noRunFull
theorem low_d15_6 : Lower dom_d15_6 roots_d15_6 goalT 4 := Sd15_6_noCircuit

def dom_d39_6 : Nat := (1077952576 * 18446744073709551616 + 1077952576)
set_option maxRecDepth 100000 in
def roots_d39_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_6 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d39_6 : Lower dom_d15_6 roots_d15_6 (applyMoves isoMv_d39_6 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_6
theorem low_d39_6 : Lower dom_d39_6 roots_d39_6 goalT 4 :=
  lower_iso isoMv_d39_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_6

def dom_d71_6 : Nat := 4629771061636907072
set_option maxRecDepth 100000 in
def roots_d71_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d71_6 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), ((4278255360 * 18446744073709551616 + 4278255360), 24), (18374966859414961920, 56)]
theorem lowT_d71_6 : Lower dom_d15_6 roots_d15_6 (applyMoves isoMv_d71_6 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_6
theorem low_d71_6 : Lower dom_d71_6 roots_d71_6 goalT 4 :=
  lower_iso isoMv_d71_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d71_6

def dom_d7_6 : Nat := (4629771061636907072 * 18446744073709551616 + 4629771061636907072)
set_option maxRecDepth 100000 in
def roots_d7_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd7_6_pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (14, 78), (22, 30), (22, 54), (22, 86), (38, 46), (38, 54), (38, 102), (70, 78), (70, 86), (70, 102)]
set_option maxRecDepth 100000 in
def Sd7_6_r1sG : List Nat := [14, 14, 14, 22, 22, 22, 38, 38, 38, 70, 70, 70]
set_option maxRecDepth 100000 in
def Sd7_6_r2sG : List Nat := [30, 46, 78, 30, 54, 86, 46, 54, 102, 78, 86, 102]
def Sd7_6_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd7_6_pool6G : List Nat := []
def Sd7_6_xsM : List Nat := roots_d7_6.map (· &&& dom_d7_6)
def Sd7_6_goalM : Nat := goalT &&& dom_d7_6
def Sd7_6_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd7_6_dictT : Nat → List Nat
  | 0 => [(4611756388245323776 * 18446744073709551616 + 4611756388245323776), (4629771061636890624 * 18446744073709551616 + 4629771061636890624), (4629771061636907072 * 18446744073709551616 + 4629700418014806016), (4629771061636907072 * 18446744073709551616 + 4629771060558954496), (4629700418014806016 * 18446744073709551616 + 4629700418014806016), (4629771060558954496 * 18446744073709551616 + 4629771060558954496), (70643622101056 * 18446744073709551616 + 70643622101056), (18014673391583296 * 18446744073709551616 + 18014673391583296), (4629771061636907072 * 18446744073709551616 + 0), (4629771061636907072 * 18446744073709551616 + 4629771061636890624), 1077952576]
  | _ => []
def Sd7_6_wireAt (i : Nat) : Nat := (Sd7_6_dictT (i / 64)).getD (i % 64) 0
def Sd7_6_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd7_6_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 2, 3], [6, 7, 5, 8], [0, 4, 5, 8, 9], [10, 0, 4, 5, 8]]
  | _ => []
def Sd7_6_stT_L5 : Nat → List (List Nat)
  | 0 => [[7, 4, 5, 8], [0, 4, 5, 8], [0, 4, 5, 8, 3]]
  | _ => []
def Sd7_6_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 8]]
  | _ => []
def Sd7_6_stT : Nat → Nat → List (List Nat)
  | 3 => Sd7_6_stT_L3
  | 4 => Sd7_6_stT_L4
  | 5 => Sd7_6_stT_L5
  | 6 => Sd7_6_stT_L6
  | _ => fun _ => []
def Sd7_6_SS (s j : Nat) : List Nat := ((Sd7_6_stT s (j / 64)).getD (j % 64) []).map Sd7_6_wireAt
def Sd7_6_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd7_6_SS s j).map (fun w => (w, projBit Sd7_6_r1sG w, projBit Sd7_6_r2sG w))
theorem Sd7_6_SD_eq (s j : Nat) :
    Sd7_6_SD s j = (Sd7_6_SS s j).map (fun w => (w, projBit Sd7_6_r1sG w, projBit Sd7_6_r2sG w)) := rfl
def Sd7_6_htAt (s i : Nat) : Nat := hk 0 (Sd7_6_SS s i)
def Sd7_6_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd7_6_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd7_6_btT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 3, 4, 4]
  | _ => []
def Sd7_6_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2]
  | _ => []
def Sd7_6_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd7_6_btT : Nat → Nat → List Nat
  | 3 => Sd7_6_btT_L3
  | 4 => Sd7_6_btT_L4
  | 5 => Sd7_6_btT_L5
  | 6 => Sd7_6_btT_L6
  | _ => fun _ => []
def Sd7_6_btAt (s b : Nat) : Nat := (Sd7_6_btT s (b / 64)).getD (b % 64) 0
def Sd7_6_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd7_6_htAt s) (Sd7_6_NN s) h1 4 (Sd7_6_btAt s (h1 % Sd7_6_BM s))
def Sd7_6_idx (s : Nat) (zs : List Nat) : Nat := Sd7_6_idxH s (hk 0 zs)
def Sd7_6_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0), (2, 0)]
  | _ => []
def Sd7_6_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd7_6_cpT_L2 : Nat → List Nat
  | 0 => [95597159448576]
  | _ => []
def Sd7_6_cpT_L3 : Nat → List Nat
  | 0 => [54802328387585, 59104486883330, 38766832517121, 17459863814144]
  | _ => []
def Sd7_6_cpT_L4 : Nat → List Nat
  | 0 => [16717080100865, 51987350880256, 29947114225666, 32881397006337, 29386455187457, 5697706262528, 15999432654848, 46471772962816]
  | _ => []
def Sd7_6_cpT_L5 : Nat → List Nat
  | 0 => [73466138066945, 116179432505344]
  | _ => []
def Sd7_6_cpT : Nat → Nat → List Nat
  | 2 => Sd7_6_cpT_L2
  | 3 => Sd7_6_cpT_L3
  | 4 => Sd7_6_cpT_L4
  | 5 => Sd7_6_cpT_L5
  | _ => fun _ => []
def Sd7_6_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd7_6_cbT_L3 : Nat → List Nat
  | 0 => [0, 2, 3, 4]
  | _ => []
def Sd7_6_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 2, 4, 5, 8]
  | _ => []
def Sd7_6_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2]
  | _ => []
def Sd7_6_cbT : Nat → Nat → List Nat
  | 2 => Sd7_6_cbT_L2
  | 3 => Sd7_6_cbT_L3
  | 4 => Sd7_6_cbT_L4
  | 5 => Sd7_6_cbT_L5
  | _ => fun _ => []
def Sd7_6_cbAt (s b : Nat) : Nat := (Sd7_6_cbT s (b / 64)).getD (b % 64) 0
def Sd7_6_cpAt (s i : Nat) : Nat := (Sd7_6_cpT s (i / 64)).getD (i % 64) 0
def Sd7_6_cvAt (k : Nat) : Nat :=
  let e := (Sd7_6_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd7_6_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d15_6 roots_d15_6 4 s ws hint
  | 1 => checkCutEntry dom_d39_6 roots_d39_6 4 s ws hint
  | 2 => checkCutEntry dom_d71_6 roots_d71_6 4 s ws hint
  | _ => false
def Sd7_6_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd7_6_cpAt s) (fun k => Sd7_6_checkCutByIdx s ws (Sd7_6_cvAt k)) (h1 / Sd7_6_CM s) 12
    (Sd7_6_cbAt s (h1 % Sd7_6_CM s)) (Sd7_6_cbAt s (h1 % Sd7_6_CM s + 1))
def Sd7_6_cutHit (s : Nat) (ws : List Nat) : Bool := Sd7_6_cutHitH s (hk 0 ws) ws
theorem Sd7_6_cutHitH_sound {u ys} (h : Sd7_6_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d7_6 Sd7_6_goalM u ys := by
  unfold Sd7_6_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd7_6_checkCutByIdx u ys (Sd7_6_cvAt k) = true := hk1
  unfold Sd7_6_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d71_6 _ hc
  · contradiction
theorem Sd7_6_cutHit_sound {u ys} (h : Sd7_6_cutHit u ys = true) : ¬ RunD dom_d7_6 Sd7_6_goalM u ys := Sd7_6_cutHitH_sound h
def Sd7_6_symsG : List (List (Nat × Nat)) := []
theorem Sd7_6_symsG_ok : Sd7_6_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d7_6 == dom_d7_6) && (applyMoves ms Sd7_6_goalM == Sd7_6_goalM)) = true := by decide +kernel
def Sd7_6_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (2, 3, 18446744069414584320, 32), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd7_6_xsG : List Nat := [(4611756388245323776 * 18446744073709551616 + 4611756388245323776), (4629700418014806016 * 18446744073709551616 + 4629700418014806016), (4629771060558954496 * 18446744073709551616 + 4629771060558954496), (4629771061636907072 * 18446744073709551616 + 0)]
def Sd7_6_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd7_6_symsG cz (hk 0 cz)
def Sd7_6_oriC (zs : List Nat) : List Nat := capply dom_d7_6 Sd7_6_goalM (csel (ckeys Sd7_6_xsG Sd7_6_goalM zs) Sd7_6_netG) zs
def Sd7_6_ori (zs : List Nat) : List Nat := Sd7_6_oriP (Sd7_6_oriC zs)
theorem Sd7_6_ori_ok {u ys} (h : RunD dom_d7_6 Sd7_6_goalM u ys) : RunD dom_d7_6 Sd7_6_goalM u (Sd7_6_ori ys) :=
  pickMin_runD 0 (Sd7_6_oriC ys) (capply_runD (csel (ckeys Sd7_6_xsG Sd7_6_goalM ys) Sd7_6_netG) ys h) Sd7_6_symsG (Sd7_6_oriC ys) (hk 0 (Sd7_6_oriC ys)) Sd7_6_symsG_ok (capply_runD (csel (ckeys Sd7_6_xsG Sd7_6_goalM ys) Sd7_6_netG) ys h)
def Sd7_6_Z (s : Nat) := bar dom_d7_6 Sd7_6_goalM Sd7_6_pairsG Sd7_6_r1sG Sd7_6_r2sG Sd7_6_mpG Sd7_6_SD Sd7_6_SS Sd7_6_NN Sd7_6_htAt Sd7_6_idxH Sd7_6_ori 0 Sd7_6_pool6G Sd7_6_cutHitH s
theorem Sd7_6_z0 : ∀ i, 0 ≤ i → i < 0 → Sd7_6_Z 0 i = true := by omega
theorem Sd7_6_z1 : ∀ i, 0 ≤ i → i < 0 → Sd7_6_Z 1 i = true := by omega
theorem Sd7_6_z2 : ∀ i, 0 ≤ i → i < 0 → Sd7_6_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_6_z3 : ∀ i, 0 ≤ i → i < 1 → Sd7_6_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd7_6_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_6_z4 : ∀ i, 0 ≤ i → i < 4 → Sd7_6_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd7_6_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_6_z5 : ∀ i, 0 ≤ i → i < 3 → Sd7_6_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd7_6_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_6_z6 : ∀ i, 0 ≤ i → i < 1 → Sd7_6_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd7_6_Z 6) 1 0 = true)
theorem Sd7_6_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd7_6_NN s, Sd7_6_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd7_6_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z6 i (Nat.zero_le i) hi
def Sd7_6_RootG (s : Nat) : Bool :=
  scr dom_d7_6 Sd7_6_goalM s Sd7_6_pool6G Sd7_6_xsM || Sd7_6_cutHit s (Sd7_6_ori Sd7_6_xsM) || found Sd7_6_SS Sd7_6_NN Sd7_6_idx s (Sd7_6_ori Sd7_6_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_6_rootChecked : span Sd7_6_RootG 4 3 = true := by decide +kernel
theorem Sd7_6_proper_failG : ∀ zs ∈ Sd7_6_xsM.sublists, zs ≠ Sd7_6_xsM → unorientedCov Sd7_6_pairsG zs = false := by decide +kernel
theorem Sd7_6_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d7_6 Sd7_6_goalM s Sd7_6_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd7_6_rootChecked s hmin (by omega)
  unfold Sd7_6_RootG at hr
  rw [scr_no Sd7_6_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd7_6_cutHit_sound hcut (Sd7_6_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd7_6_SD_eq (by decide +kernel) Sd7_6_ori_ok Sd7_6_cutHitH_sound Sd7_6_checked s hs _ hf.1 (Run.perm hf.2 (Sd7_6_ori_ok h))
theorem Sd7_6_noCircuit : Lower dom_d7_6 roots_d7_6 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd7_6_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd7_6_proper_failG Sd7_6_noRunFull
theorem low_d7_6 : Lower dom_d7_6 roots_d7_6 goalT 7 := Sd7_6_noCircuit

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 26, 30)] (by decide +kernel) (by decide +kernel) low_d7_6

def dom_d11_10 : Nat := (4899991162510656512 * 18446744073709551616 + 4899991162510656512)
set_option maxRecDepth 100000 in
def roots_d11_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d11_10 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d11_10 : Lower dom_d7_6 roots_d7_6 (applyMoves isoMv_d11_10 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d7_6
theorem low_d11_10 : Lower dom_d11_10 roots_d11_10 goalT 7 :=
  lower_iso isoMv_d11_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d11_10

def dom_d21_20 : Nat := (5787125522518507520 * 18446744073709551616 + 5787125522518507520)
set_option maxRecDepth 100000 in
def roots_d21_20 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d21_20 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d21_20 : Lower dom_d7_6 roots_d7_6 (applyMoves isoMv_d21_20 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d7_6
theorem low_d21_20 : Lower dom_d21_20 roots_d21_20 goalT 7 :=
  lower_iso isoMv_d21_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d21_20

def dom_d17_16 : Nat := (6148820867675914240 * 18446744073709551616 + 6148820867675914240)
set_option maxRecDepth 100000 in
def roots_d17_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_16 : Lower dom_d17_16 roots_d17_16 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5787125522518507520 * 18446744073709551616 + 5787125522518507520), 26, 30)] (by decide +kernel) (by decide +kernel) low_d21_20

def dom_d67_2 : Nat := 4919131752989213764
set_option maxRecDepth 100000 in
def roots_d67_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_2 : Lower dom_d67_2 roots_d67_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4629771061636907072, 26, 30)] (by decide +kernel) (by decide +kernel) low_d71_6

def dom_d69_4 : Nat := 5787213827046133840
set_option maxRecDepth 100000 in
def roots_d69_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_4 : Lower dom_d69_4 roots_d69_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4629771061636907072, 28, 30)] (by decide +kernel) (by decide +kernel) low_d71_6

def dom_d75_10 : Nat := 4899991162510656512
set_option maxRecDepth 100000 in
def roots_d75_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_10 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28), (17361641481138401520, 60), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d75_10 : Lower dom_d15_6 roots_d15_6 (applyMoves isoMv_d75_10 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_6
theorem low_d75_10 : Lower dom_d75_10 roots_d75_10 goalT 4 :=
  lower_iso isoMv_d75_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_10

def dom_d73_8 : Nat := 6124988953138320640
set_option maxRecDepth 100000 in
def roots_d73_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d73_8 : Lower dom_d73_8 roots_d73_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4899991162510656512, 28, 30)] (by decide +kernel) (by decide +kernel) low_d75_10

def dom_d85_20 : Nat := 5787125522518507520
set_option maxRecDepth 100000 in
def roots_d85_20 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def isoMv_d85_20 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4278255360 * 18446744073709551616 + 4278255360), 24), (18374966859414961920, 56)]
theorem lowT_d85_20 : Lower dom_d15_6 roots_d15_6 (applyMoves isoMv_d85_20 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_6
theorem low_d85_20 : Lower dom_d85_20 roots_d85_20 goalT 4 :=
  lower_iso isoMv_d85_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d85_20

def dom_d81_16 : Nat := 6148820867675914240
set_option maxRecDepth 100000 in
def roots_d81_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d81_16 : Lower dom_d81_16 roots_d81_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(5787125522518507520, 26, 30)] (by decide +kernel) (by decide +kernel) low_d85_20

def dom_d97_32 : Nat := 6148914689804861440
set_option maxRecDepth 100000 in
def roots_d97_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd97_32_pairsG : List (Nat × Nat) := [(34, 50), (36, 44), (38, 46), (38, 54), (40, 44), (40, 56), (42, 46), (42, 58), (48, 50), (48, 56), (52, 54), (52, 60)]
set_option maxRecDepth 100000 in
def Sd97_32_r1sG : List Nat := [34, 36, 38, 38, 40, 40, 42, 42, 48, 48, 52, 52]
set_option maxRecDepth 100000 in
def Sd97_32_r2sG : List Nat := [50, 44, 46, 54, 44, 56, 46, 58, 50, 56, 54, 60]
def Sd97_32_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd97_32_pool6G : List Nat := []
def Sd97_32_xsM : List Nat := roots_d97_32.map (· &&& dom_d97_32)
def Sd97_32_goalM : Nat := goalT &&& dom_d97_32
def Sd97_32_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd97_32_dictT : Nat → List Nat
  | 0 => [4919131751843889152, 5787213825698693120, 6124988951712235520, 6148820866244280320]
  | _ => []
def Sd97_32_wireAt (i : Nat) : Nat := (Sd97_32_dictT (i / 64)).getD (i % 64) 0
def Sd97_32_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd97_32_stT : Nat → Nat → List (List Nat)
  | 3 => Sd97_32_stT_L3
  | _ => fun _ => []
def Sd97_32_SS (s j : Nat) : List Nat := ((Sd97_32_stT s (j / 64)).getD (j % 64) []).map Sd97_32_wireAt
def Sd97_32_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd97_32_SS s j).map (fun w => (w, projBit Sd97_32_r1sG w, projBit Sd97_32_r2sG w))
theorem Sd97_32_SD_eq (s j : Nat) :
    Sd97_32_SD s j = (Sd97_32_SS s j).map (fun w => (w, projBit Sd97_32_r1sG w, projBit Sd97_32_r2sG w)) := rfl
def Sd97_32_htAt (s i : Nat) : Nat := hk 0 (Sd97_32_SS s i)
def Sd97_32_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd97_32_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd97_32_btT : Nat → Nat → List Nat
  | 3 => Sd97_32_btT_L3
  | _ => fun _ => []
def Sd97_32_btAt (s b : Nat) : Nat := (Sd97_32_btT s (b / 64)).getD (b % 64) 0
def Sd97_32_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd97_32_htAt s) (Sd97_32_NN s) h1 4 (Sd97_32_btAt s (h1 % Sd97_32_BM s))
def Sd97_32_idx (s : Nat) (zs : List Nat) : Nat := Sd97_32_idxH s (hk 0 zs)
def Sd97_32_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd97_32_CM : Nat → Nat
  | _ => 1
def Sd97_32_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd97_32_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd97_32_cbAt (s b : Nat) : Nat := (Sd97_32_cbT s (b / 64)).getD (b % 64) 0
def Sd97_32_cpAt (s i : Nat) : Nat := (Sd97_32_cpT s (i / 64)).getD (i % 64) 0
def Sd97_32_cvAt (k : Nat) : Nat :=
  let e := (Sd97_32_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd97_32_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd97_32_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd97_32_cpAt s) (fun k => Sd97_32_checkCutByIdx s ws (Sd97_32_cvAt k)) (h1 / Sd97_32_CM s) 12
    (Sd97_32_cbAt s (h1 % Sd97_32_CM s)) (Sd97_32_cbAt s (h1 % Sd97_32_CM s + 1))
def Sd97_32_cutHit (s : Nat) (ws : List Nat) : Bool := Sd97_32_cutHitH s (hk 0 ws) ws
theorem Sd97_32_cutHitH_sound {u ys} (h : Sd97_32_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d97_32 Sd97_32_goalM u ys := by
  unfold Sd97_32_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd97_32_checkCutByIdx u ys (Sd97_32_cvAt k) = true := hk1
  unfold Sd97_32_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd97_32_cutHit_sound {u ys} (h : Sd97_32_cutHit u ys = true) : ¬ RunD dom_d97_32 Sd97_32_goalM u ys := Sd97_32_cutHitH_sound h
def Sd97_32_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
theorem Sd97_32_symsG_ok : Sd97_32_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d97_32 == dom_d97_32) && (applyMoves ms Sd97_32_goalM == Sd97_32_goalM)) = true := by decide +kernel
def Sd97_32_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd97_32_xsG : List Nat := []
def Sd97_32_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd97_32_symsG cz (hk 0 cz)
def Sd97_32_oriC (zs : List Nat) : List Nat := capply dom_d97_32 Sd97_32_goalM (csel (ckeys Sd97_32_xsG Sd97_32_goalM zs) Sd97_32_netG) zs
def Sd97_32_ori (zs : List Nat) : List Nat := Sd97_32_oriP (Sd97_32_oriC zs)
theorem Sd97_32_ori_ok {u ys} (h : RunD dom_d97_32 Sd97_32_goalM u ys) : RunD dom_d97_32 Sd97_32_goalM u (Sd97_32_ori ys) :=
  pickMin_runD 0 (Sd97_32_oriC ys) (capply_runD (csel (ckeys Sd97_32_xsG Sd97_32_goalM ys) Sd97_32_netG) ys h) Sd97_32_symsG (Sd97_32_oriC ys) (hk 0 (Sd97_32_oriC ys)) Sd97_32_symsG_ok (capply_runD (csel (ckeys Sd97_32_xsG Sd97_32_goalM ys) Sd97_32_netG) ys h)
def Sd97_32_Z (s : Nat) := bar dom_d97_32 Sd97_32_goalM Sd97_32_pairsG Sd97_32_r1sG Sd97_32_r2sG Sd97_32_mpG Sd97_32_SD Sd97_32_SS Sd97_32_NN Sd97_32_htAt Sd97_32_idxH Sd97_32_ori 0 Sd97_32_pool6G Sd97_32_cutHitH s
theorem Sd97_32_z0 : ∀ i, 0 ≤ i → i < 0 → Sd97_32_Z 0 i = true := by omega
theorem Sd97_32_z1 : ∀ i, 0 ≤ i → i < 0 → Sd97_32_Z 1 i = true := by omega
theorem Sd97_32_z2 : ∀ i, 0 ≤ i → i < 0 → Sd97_32_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd97_32_z3 : ∀ i, 0 ≤ i → i < 1 → Sd97_32_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd97_32_Z 3) 1 0 = true)
theorem Sd97_32_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd97_32_NN s, Sd97_32_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd97_32_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_32_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_32_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_32_z3 i (Nat.zero_le i) hi
def Sd97_32_RootG (s : Nat) : Bool :=
  scr dom_d97_32 Sd97_32_goalM s Sd97_32_pool6G Sd97_32_xsM || Sd97_32_cutHit s (Sd97_32_ori Sd97_32_xsM) || found Sd97_32_SS Sd97_32_NN Sd97_32_idx s (Sd97_32_ori Sd97_32_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd97_32_rootChecked : span Sd97_32_RootG 1 3 = true := by decide +kernel
theorem Sd97_32_proper_failG : ∀ zs ∈ Sd97_32_xsM.sublists, zs ≠ Sd97_32_xsM → unorientedCov Sd97_32_pairsG zs = false := by decide +kernel
theorem Sd97_32_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d97_32 Sd97_32_goalM s Sd97_32_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd97_32_rootChecked s hmin (by omega)
  unfold Sd97_32_RootG at hr
  rw [scr_no Sd97_32_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd97_32_cutHit_sound hcut (Sd97_32_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd97_32_SD_eq (by decide +kernel) Sd97_32_ori_ok Sd97_32_cutHitH_sound Sd97_32_checked s hs _ hf.1 (Run.perm hf.2 (Sd97_32_ori_ok h))
theorem Sd97_32_noCircuit : Lower dom_d97_32 roots_d97_32 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd97_32_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd97_32_proper_failG Sd97_32_noRunFull
theorem low_d97_32 : Lower dom_d97_32 roots_d97_32 goalT 4 := Sd97_32_noCircuit

def dom_d65_0 : Nat := 6148914691236517205
set_option maxRecDepth 100000 in
def roots_d65_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd65_0_pairsG : List (Nat × Nat) := [(12, 44), (14, 30), (14, 46), (18, 50), (22, 30), (22, 54), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (34, 50), (36, 44), (38, 46), (38, 54), (40, 44), (40, 56), (42, 46), (42, 58), (48, 50), (48, 56), (52, 54), (52, 60)]
set_option maxRecDepth 100000 in
def Sd65_0_r1sG : List Nat := [12, 14, 14, 18, 22, 22, 24, 26, 26, 28, 28, 34, 36, 38, 38, 40, 40, 42, 42, 48, 48, 52, 52]
set_option maxRecDepth 100000 in
def Sd65_0_r2sG : List Nat := [44, 30, 46, 50, 30, 54, 56, 30, 58, 30, 60, 50, 44, 46, 54, 44, 56, 46, 58, 50, 56, 54, 60]
def Sd65_0_mpG : Nat := 2 ^ 23 - 1
set_option maxRecDepth 100000 in
def Sd65_0_pool6G : List Nat := []
def Sd65_0_xsM : List Nat := roots_d65_0.map (· &&& dom_d65_0)
def Sd65_0_goalM : Nat := goalT &&& dom_d65_0
def Sd65_0_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def Sd65_0_dictT : Nat → List Nat
  | 0 => [1431655765, 4919131752989213764, 5787213827046133840, 6124988953138320640, 6148820867675914240, 6148914689804861440]
  | _ => []
def Sd65_0_wireAt (i : Nat) : Nat := (Sd65_0_dictT (i / 64)).getD (i % 64) 0
def Sd65_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd65_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd65_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd65_0_stT_L5
  | 6 => Sd65_0_stT_L6
  | _ => fun _ => []
def Sd65_0_SS (s j : Nat) : List Nat := ((Sd65_0_stT s (j / 64)).getD (j % 64) []).map Sd65_0_wireAt
def Sd65_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd65_0_SS s j).map (fun w => (w, projBit Sd65_0_r1sG w, projBit Sd65_0_r2sG w))
theorem Sd65_0_SD_eq (s j : Nat) :
    Sd65_0_SD s j = (Sd65_0_SS s j).map (fun w => (w, projBit Sd65_0_r1sG w, projBit Sd65_0_r2sG w)) := rfl
def Sd65_0_htAt (s i : Nat) : Nat := hk 0 (Sd65_0_SS s i)
def Sd65_0_BM : Nat → Nat
  | 5 => 2
  | 6 => 2
  | _ => 1
def Sd65_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd65_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd65_0_btT : Nat → Nat → List Nat
  | 5 => Sd65_0_btT_L5
  | 6 => Sd65_0_btT_L6
  | _ => fun _ => []
def Sd65_0_btAt (s b : Nat) : Nat := (Sd65_0_btT s (b / 64)).getD (b % 64) 0
def Sd65_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd65_0_htAt s) (Sd65_0_NN s) h1 4 (Sd65_0_btAt s (h1 % Sd65_0_BM s))
def Sd65_0_idx (s : Nat) (zs : List Nat) : Nat := Sd65_0_idxH s (hk 0 zs)
def Sd65_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (1, 0), (3, 0), (4, 0)]
  | _ => []
def Sd65_0_CM : Nat → Nat
  | 4 => 1
  | 5 => 10
  | _ => 1
def Sd65_0_cpT_L4 : Nat → List Nat
  | 0 => [13851656060928]
  | _ => []
def Sd65_0_cpT_L5 : Nat → List Nat
  | 0 => [8194155085824, 6913208811520, 10467142926338, 18130693849092, 2053481758722, 13758940708867, 22994654724097, 207304458241, 217736740864, 3597473349633, 14222229110785, 17425315069952, 25664523206658, 10711149772801, 1385165553664, 2883144515586, 26342039879680, 2885193826305, 4545779531776]
  | _ => []
def Sd65_0_cpT : Nat → Nat → List Nat
  | 4 => Sd65_0_cpT_L4
  | 5 => Sd65_0_cpT_L5
  | _ => fun _ => []
def Sd65_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd65_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 4, 7, 7, 12, 13, 14, 17, 19]
  | _ => []
def Sd65_0_cbT : Nat → Nat → List Nat
  | 4 => Sd65_0_cbT_L4
  | 5 => Sd65_0_cbT_L5
  | _ => fun _ => []
def Sd65_0_cbAt (s b : Nat) : Nat := (Sd65_0_cbT s (b / 64)).getD (b % 64) 0
def Sd65_0_cpAt (s i : Nat) : Nat := (Sd65_0_cpT s (i / 64)).getD (i % 64) 0
def Sd65_0_cvAt (k : Nat) : Nat :=
  let e := (Sd65_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd65_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d67_2 roots_d67_2 5 s ws hint
  | 1 => checkCutEntry dom_d69_4 roots_d69_4 5 s ws hint
  | 2 => checkCutEntry dom_d73_8 roots_d73_8 5 s ws hint
  | 3 => checkCutEntry dom_d81_16 roots_d81_16 5 s ws hint
  | 4 => checkCutEntry dom_d97_32 roots_d97_32 4 s ws hint
  | _ => false
def Sd65_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd65_0_cpAt s) (fun k => Sd65_0_checkCutByIdx s ws (Sd65_0_cvAt k)) (h1 / Sd65_0_CM s) 12
    (Sd65_0_cbAt s (h1 % Sd65_0_CM s)) (Sd65_0_cbAt s (h1 % Sd65_0_CM s + 1))
def Sd65_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd65_0_cutHitH s (hk 0 ws) ws
theorem Sd65_0_cutHitH_sound {u ys} (h : Sd65_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d65_0 Sd65_0_goalM u ys := by
  unfold Sd65_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd65_0_checkCutByIdx u ys (Sd65_0_cvAt k) = true := hk1
  unfold Sd65_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_32 _ hc
  · contradiction
theorem Sd65_0_cutHit_sound {u ys} (h : Sd65_0_cutHit u ys = true) : ¬ RunD dom_d65_0 Sd65_0_goalM u ys := Sd65_0_cutHitH_sound h
def Sd65_0_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
theorem Sd65_0_symsG_ok : Sd65_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d65_0 == dom_d65_0) && (applyMoves ms Sd65_0_goalM == Sd65_0_goalM)) = true := by decide +kernel
def Sd65_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd65_0_xsG : List Nat := []
def Sd65_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd65_0_symsG cz (hk 0 cz)
def Sd65_0_oriC (zs : List Nat) : List Nat := capply dom_d65_0 Sd65_0_goalM (csel (ckeys Sd65_0_xsG Sd65_0_goalM zs) Sd65_0_netG) zs
def Sd65_0_ori (zs : List Nat) : List Nat := Sd65_0_oriP (Sd65_0_oriC zs)
theorem Sd65_0_ori_ok {u ys} (h : RunD dom_d65_0 Sd65_0_goalM u ys) : RunD dom_d65_0 Sd65_0_goalM u (Sd65_0_ori ys) :=
  pickMin_runD 0 (Sd65_0_oriC ys) (capply_runD (csel (ckeys Sd65_0_xsG Sd65_0_goalM ys) Sd65_0_netG) ys h) Sd65_0_symsG (Sd65_0_oriC ys) (hk 0 (Sd65_0_oriC ys)) Sd65_0_symsG_ok (capply_runD (csel (ckeys Sd65_0_xsG Sd65_0_goalM ys) Sd65_0_netG) ys h)
def Sd65_0_Z (s : Nat) := bar dom_d65_0 Sd65_0_goalM Sd65_0_pairsG Sd65_0_r1sG Sd65_0_r2sG Sd65_0_mpG Sd65_0_SD Sd65_0_SS Sd65_0_NN Sd65_0_htAt Sd65_0_idxH Sd65_0_ori 0 Sd65_0_pool6G Sd65_0_cutHitH s
theorem Sd65_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 0 i = true := by omega
theorem Sd65_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 1 i = true := by omega
theorem Sd65_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 2 i = true := by omega
theorem Sd65_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 3 i = true := by omega
theorem Sd65_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd65_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_0_z5 : ∀ i, 0 ≤ i → i < 1 → Sd65_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd65_0_Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd65_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd65_0_Z 6) 1 0 = true)
theorem Sd65_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd65_0_NN s, Sd65_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd65_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_0_z6 i (Nat.zero_le i) hi
def Sd65_0_RootG (s : Nat) : Bool :=
  scr dom_d65_0 Sd65_0_goalM s Sd65_0_pool6G Sd65_0_xsM || Sd65_0_cutHit s (Sd65_0_ori Sd65_0_xsM) || found Sd65_0_SS Sd65_0_NN Sd65_0_idx s (Sd65_0_ori Sd65_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_0_rootChecked : span Sd65_0_RootG 3 4 = true := by decide +kernel
theorem Sd65_0_proper_failG : ∀ zs ∈ Sd65_0_xsM.sublists, zs ≠ Sd65_0_xsM → unorientedCov Sd65_0_pairsG zs = false := by decide +kernel
theorem Sd65_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d65_0 Sd65_0_goalM s Sd65_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd65_0_rootChecked s hmin (by omega)
  unfold Sd65_0_RootG at hr
  rw [scr_no Sd65_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd65_0_cutHit_sound hcut (Sd65_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd65_0_SD_eq (by decide +kernel) Sd65_0_ori_ok Sd65_0_cutHitH_sound Sd65_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd65_0_ori_ok h))
theorem Sd65_0_noCircuit : Lower dom_d65_0 roots_d65_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd65_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd65_0_proper_failG Sd65_0_noRunFull
theorem low_d65_0 : Lower dom_d65_0 roots_d65_0 goalT 7 := Sd65_0_noCircuit

def dom_d15_2 : Nat := (1125917086973956 * 18446744073709551616 + 1125917086973956)
set_option maxRecDepth 100000 in
def roots_d15_2 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_2_pairsG : List (Nat × Nat) := [(18, 50), (18, 82), (34, 50), (34, 98), (66, 82), (66, 98)]
set_option maxRecDepth 100000 in
def Sd15_2_r1sG : List Nat := [18, 18, 34, 34, 66, 66]
set_option maxRecDepth 100000 in
def Sd15_2_r2sG : List Nat := [50, 82, 50, 98, 82, 98]
def Sd15_2_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_2_pool6G : List Nat := []
def Sd15_2_xsM : List Nat := roots_d15_2.map (· &&& dom_d15_2)
def Sd15_2_goalM : Nat := goalT &&& dom_d15_2
def Sd15_2_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_2_dictT : Nat → List Nat
  | 0 => [(1125899907104768 * 18446744073709551616 + 1125899907104768), (1125917086711808 * 18446744073709551616 + 1125917086711808), (1125917086973956 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_2_wireAt (i : Nat) : Nat := (Sd15_2_dictT (i / 64)).getD (i % 64) 0
def Sd15_2_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_2_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_2_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_2_stT_L2
  | 3 => Sd15_2_stT_L3
  | _ => fun _ => []
def Sd15_2_SS (s j : Nat) : List Nat := ((Sd15_2_stT s (j / 64)).getD (j % 64) []).map Sd15_2_wireAt
def Sd15_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_2_SS s j).map (fun w => (w, projBit Sd15_2_r1sG w, projBit Sd15_2_r2sG w))
theorem Sd15_2_SD_eq (s j : Nat) :
    Sd15_2_SD s j = (Sd15_2_SS s j).map (fun w => (w, projBit Sd15_2_r1sG w, projBit Sd15_2_r2sG w)) := rfl
def Sd15_2_htAt (s i : Nat) : Nat := hk 0 (Sd15_2_SS s i)
def Sd15_2_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_2_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_2_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_2_btT : Nat → Nat → List Nat
  | 2 => Sd15_2_btT_L2
  | 3 => Sd15_2_btT_L3
  | _ => fun _ => []
def Sd15_2_btAt (s b : Nat) : Nat := (Sd15_2_btT s (b / 64)).getD (b % 64) 0
def Sd15_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_2_htAt s) (Sd15_2_NN s) h1 4 (Sd15_2_btAt s (h1 % Sd15_2_BM s))
def Sd15_2_idx (s : Nat) (zs : List Nat) : Nat := Sd15_2_idxH s (hk 0 zs)
def Sd15_2_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_2_CM : Nat → Nat
  | _ => 1
def Sd15_2_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_2_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_2_cbAt (s b : Nat) : Nat := (Sd15_2_cbT s (b / 64)).getD (b % 64) 0
def Sd15_2_cpAt (s i : Nat) : Nat := (Sd15_2_cpT s (i / 64)).getD (i % 64) 0
def Sd15_2_cvAt (k : Nat) : Nat :=
  let e := (Sd15_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_2_cpAt s) (fun k => Sd15_2_checkCutByIdx s ws (Sd15_2_cvAt k)) (h1 / Sd15_2_CM s) 12
    (Sd15_2_cbAt s (h1 % Sd15_2_CM s)) (Sd15_2_cbAt s (h1 % Sd15_2_CM s + 1))
def Sd15_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_2_cutHitH s (hk 0 ws) ws
theorem Sd15_2_cutHitH_sound {u ys} (h : Sd15_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_2 Sd15_2_goalM u ys := by
  unfold Sd15_2_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_2_checkCutByIdx u ys (Sd15_2_cvAt k) = true := hk1
  unfold Sd15_2_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_2_cutHit_sound {u ys} (h : Sd15_2_cutHit u ys = true) : ¬ RunD dom_d15_2 Sd15_2_goalM u ys := Sd15_2_cutHitH_sound h
def Sd15_2_symsG : List (List (Nat × Nat)) := []
theorem Sd15_2_symsG_ok : Sd15_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_2 == dom_d15_2) && (applyMoves ms Sd15_2_goalM == Sd15_2_goalM)) = true := by decide +kernel
def Sd15_2_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_2_xsG : List Nat := [(1125899907104768 * 18446744073709551616 + 1125899907104768), (1125917086711808 * 18446744073709551616 + 1125917086711808), (1125917086973956 * 18446744073709551616 + 0)]
def Sd15_2_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_2_symsG cz (hk 0 cz)
def Sd15_2_oriC (zs : List Nat) : List Nat := capply dom_d15_2 Sd15_2_goalM (csel (ckeys Sd15_2_xsG Sd15_2_goalM zs) Sd15_2_netG) zs
def Sd15_2_ori (zs : List Nat) : List Nat := Sd15_2_oriP (Sd15_2_oriC zs)
theorem Sd15_2_ori_ok {u ys} (h : RunD dom_d15_2 Sd15_2_goalM u ys) : RunD dom_d15_2 Sd15_2_goalM u (Sd15_2_ori ys) :=
  pickMin_runD 0 (Sd15_2_oriC ys) (capply_runD (csel (ckeys Sd15_2_xsG Sd15_2_goalM ys) Sd15_2_netG) ys h) Sd15_2_symsG (Sd15_2_oriC ys) (hk 0 (Sd15_2_oriC ys)) Sd15_2_symsG_ok (capply_runD (csel (ckeys Sd15_2_xsG Sd15_2_goalM ys) Sd15_2_netG) ys h)
def Sd15_2_Z (s : Nat) := bar dom_d15_2 Sd15_2_goalM Sd15_2_pairsG Sd15_2_r1sG Sd15_2_r2sG Sd15_2_mpG Sd15_2_SD Sd15_2_SS Sd15_2_NN Sd15_2_htAt Sd15_2_idxH Sd15_2_ori 0 Sd15_2_pool6G Sd15_2_cutHitH s
theorem Sd15_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_2_Z 0 i = true := by omega
theorem Sd15_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_2_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_2_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_2_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_2_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_2_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_2_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_2_Z 3) 1 0 = true)
theorem Sd15_2_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_2_NN s, Sd15_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_2_z3 i (Nat.zero_le i) hi
def Sd15_2_RootG (s : Nat) : Bool :=
  scr dom_d15_2 Sd15_2_goalM s Sd15_2_pool6G Sd15_2_xsM || Sd15_2_cutHit s (Sd15_2_ori Sd15_2_xsM) || found Sd15_2_SS Sd15_2_NN Sd15_2_idx s (Sd15_2_ori Sd15_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_2_rootChecked : span Sd15_2_RootG 2 2 = true := by decide +kernel
theorem Sd15_2_proper_failG : ∀ zs ∈ Sd15_2_xsM.sublists, zs ≠ Sd15_2_xsM → unorientedCov Sd15_2_pairsG zs = false := by decide +kernel
theorem Sd15_2_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_2 Sd15_2_goalM s Sd15_2_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_2_rootChecked s hmin (by omega)
  unfold Sd15_2_RootG at hr
  rw [scr_no Sd15_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_2_cutHit_sound hcut (Sd15_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_2_SD_eq (by decide +kernel) Sd15_2_ori_ok Sd15_2_cutHitH_sound Sd15_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_2_ori_ok h))
theorem Sd15_2_noCircuit : Lower dom_d15_2 roots_d15_2 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_2_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_2_proper_failG Sd15_2_noRunFull
theorem low_d15_2 : Lower dom_d15_2 roots_d15_2 goalT 4 := Sd15_2_noCircuit

def dom_d13_0 : Nat := (1407396358717445 * 18446744073709551616 + 1407396358717445)
set_option maxRecDepth 100000 in
def roots_d13_0 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_0 : Lower dom_d13_0 roots_d13_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1125917086973956 * 18446744073709551616 + 1125917086973956), 48, 50)] (by decide +kernel) (by decide +kernel) low_d15_2

def dom_d29_16 : Nat := (1407374883880960 * 18446744073709551616 + 1407374883880960)
set_option maxRecDepth 100000 in
def roots_d29_16 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d29_16 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d29_16 : Lower dom_d15_2 roots_d15_2 (applyMoves isoMv_d29_16 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_2
theorem low_d29_16 : Lower dom_d29_16 roots_d29_16 goalT 4 :=
  lower_iso isoMv_d29_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d29_16

def dom_d21_16 : Nat := (361695345157406720 * 18446744073709551616 + 361695345157406720)
set_option maxRecDepth 100000 in
def roots_d21_16 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_16 : Lower dom_d21_16 roots_d21_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((360287970273525760 * 18446744073709551616 + 360287970273525760), 48, 56)] (by decide +kernel) (by decide +kernel) low_d29_16

def dom_d15_10 : Nat := (288234774265332736 * 18446744073709551616 + 288234774265332736)
set_option maxRecDepth 100000 in
def roots_d15_10 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_10 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d15_10 : Lower dom_d15_6 roots_d15_6 (applyMoves isoMv_d15_10 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_6
theorem low_d15_10 : Lower dom_d15_10 roots_d15_10 goalT 4 :=
  lower_iso isoMv_d15_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_10

def dom_d13_8 : Nat := (360293467831665920 * 18446744073709551616 + 360293467831665920)
set_option maxRecDepth 100000 in
def roots_d13_8 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_8 : Lower dom_d13_8 roots_d13_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((288234774265332736 * 18446744073709551616 + 288234774265332736), 88, 90)] (by decide +kernel) (by decide +kernel) low_d15_10

def dom_d5_0 : Nat := (361700864190383365 * 18446744073709551616 + 361700864190383365)
set_option maxRecDepth 100000 in
def roots_d5_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_0_pairsG : List (Nat × Nat) := [(18, 50), (18, 82), (24, 56), (26, 58), (26, 90), (32, 96), (34, 50), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 50), (48, 56), (48, 112), (64, 96), (66, 82), (66, 98), (72, 104), (74, 90), (74, 106), (80, 82), (80, 112), (88, 90), (88, 120)]
set_option maxRecDepth 100000 in
def Sd5_0_r1sG : List Nat := [18, 18, 24, 26, 26, 32, 34, 34, 40, 40, 42, 42, 48, 48, 48, 64, 66, 66, 72, 74, 74, 80, 80, 88, 88]
set_option maxRecDepth 100000 in
def Sd5_0_r2sG : List Nat := [50, 82, 56, 58, 90, 96, 50, 98, 56, 104, 58, 106, 50, 56, 112, 96, 82, 98, 104, 90, 106, 82, 112, 90, 120]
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
  | 0 => [(289360691352306692 * 18446744073709551616 + 289360691352306692), (360293467831665920 * 18446744073709551616 + 360293467831665920), (361695345157406720 * 18446744073709551616 + 361695345073192960), (361700864106168320 * 18446744073709551616 + 0), (289360691352306692 * 18446744073709551616 + 289360691284934656), (361695345157406720 * 18446744073709551616 + 361695345157406720), (361700864106168320 * 18446744073709551616 + 361700864106168320), (361700864190383365 * 18446744073709551616 + 0), (361700864190383365 * 18446744073709551616 + 361700864106168320), 361700864190383365, (84215045 * 18446744073709551616 + 84215045)]
  | _ => []
def Sd5_0_wireAt (i : Nat) : Nat := (Sd5_0_dictT (i / 64)).getD (i % 64) 0
def Sd5_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd5_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[4, 1, 5, 6, 7], [0, 1, 5, 3, 8], [0, 1, 2, 6, 7]]
  | _ => []
def Sd5_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 6, 7, 8], [9, 0, 1, 5, 6, 7], [10, 0, 1, 5, 6, 7], [0, 1, 5, 3, 6, 7], [9, 0, 1, 5, 6], [10, 0, 1, 5, 7]]
  | _ => []
def Sd5_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 6, 7]]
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
  | 0 => [0, 1]
  | _ => []
def Sd5_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2]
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
  | 0 => [(2, 0), (3, 0), (0, 0), (1, 0)]
  | _ => []
def Sd5_0_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd5_0_cpT_L4 : Nat → List Nat
  | 0 => [8237672103936, 30035434864643, 59103077531650, 15395957768193, 21424672931841, 70062306754562, 23071483232258]
  | _ => []
def Sd5_0_cpT_L5 : Nat → List Nat
  | 0 => [692973993984, 11071606489088, 12425328852994, 3398812434435, 5816092327936, 5767870808066, 2520118788098, 17533921460224, 4983095099394, 5596979986435, 11333532254210, 12067666001923, 7973547868162, 10627754295298, 16724404994050, 6570915069954, 9423591374848, 9665496023043, 704273514499, 13167627796483, 13211983413251, 14257891049474, 2254494957568, 3752601190403, 1255959429122, 4986632667139, 5621965783040, 9283189538818, 13827961585665, 16482168012802]
  | _ => []
def Sd5_0_cpT : Nat → Nat → List Nat
  | 4 => Sd5_0_cpT_L4
  | 5 => Sd5_0_cpT_L5
  | _ => fun _ => []
def Sd5_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 6, 7]
  | _ => []
def Sd5_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 5, 5, 6, 8, 12, 15, 16, 18, 20, 21, 22, 23, 24, 25, 30]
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
  | 0 => checkCutEntry dom_d13_0 roots_d13_0 5 s ws hint
  | 1 => checkCutEntry dom_d15_2 roots_d15_2 4 s ws hint
  | 2 => checkCutEntry dom_d21_16 roots_d21_16 5 s ws hint
  | 3 => checkCutEntry dom_d13_8 roots_d13_8 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_8 _ hc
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

def isoMv_d3_0 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d3_0 : Lower dom_d5_0 roots_d5_0 (applyMoves isoMv_d3_0 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d5_0
theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 7 :=
  lower_iso isoMv_d3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d3_0

def dom_d35_2 : Nat := (1145324612 * 18446744073709551616 + 1145324612)
set_option maxRecDepth 100000 in
def roots_d35_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_2 : Lower dom_d35_2 roots_d35_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1077952576 * 18446744073709551616 + 1077952576), 26, 30)] (by decide +kernel) (by decide +kernel) low_d39_6

def dom_d33_0 : Nat := (1431655765 * 18446744073709551616 + 1431655765)
set_option maxRecDepth 100000 in
def roots_d33_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_0 : Lower dom_d33_0 roots_d33_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1145324612 * 18446744073709551616 + 1145324612), 28, 30)] (by decide +kernel) (by decide +kernel) low_d35_2

def dom_d23_4 : Nat := (17660905525264 * 18446744073709551616 + 17660905525264)
set_option maxRecDepth 100000 in
def roots_d23_4 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_4 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d23_4 : Lower dom_d15_2 roots_d15_2 (applyMoves isoMv_d23_4 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_2
theorem low_d23_4 : Lower dom_d23_4 roots_d23_4 goalT 4 :=
  lower_iso isoMv_d23_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_4

def dom_d19_0 : Nat := (18764712120593 * 18446744073709551616 + 18764712120593)
set_option maxRecDepth 100000 in
def roots_d19_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_0 : Lower dom_d19_0 roots_d19_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((17660905525264 * 18446744073709551616 + 17660905525264), 40, 44)] (by decide +kernel) (by decide +kernel) low_d23_4

def dom_d57_24 : Nat := (1426063360 * 18446744073709551616 + 1426063360)
set_option maxRecDepth 100000 in
def roots_d57_24 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

def isoMv_d57_24 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
theorem lowT_d57_24 : Lower dom_d15_6 roots_d15_6 (applyMoves isoMv_d57_24 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_6
theorem low_d57_24 : Lower dom_d57_24 roots_d57_24 goalT 4 :=
  lower_iso isoMv_d57_24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d57_24

def dom_d25_24 : Nat := (6124895494649937920 * 18446744073709551616 + 6124895494649937920)
set_option maxRecDepth 100000 in
def roots_d25_24 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_24 : Lower dom_d25_24 roots_d25_24 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((6124895493223874560 * 18446744073709551616 + 6124895493223874560), 24, 56)] (by decide +kernel) (by decide +kernel) low_d57_24

def dom_d37_4 : Nat := (1347440720 * 18446744073709551616 + 1347440720)
set_option maxRecDepth 100000 in
def roots_d37_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_4 : Lower dom_d37_4 roots_d37_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1077952576 * 18446744073709551616 + 1077952576), 28, 30)] (by decide +kernel) (by decide +kernel) low_d39_6

def dom_d33_32 : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
set_option maxRecDepth 100000 in
def roots_d33_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_32 : Lower dom_d33_32 roots_d33_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((6148914689804861440 * 18446744073709551616 + 0), 32, 96)] (by decide +kernel) (by decide +kernel) low_d97_32

def dom_d27_8 : Nat := (18691697676544 * 18446744073709551616 + 18691697676544)
set_option maxRecDepth 100000 in
def roots_d27_8 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d27_8 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
theorem lowT_d27_8 : Lower dom_d15_2 roots_d15_2 (applyMoves isoMv_d27_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_2
theorem low_d27_8 : Lower dom_d27_8 roots_d27_8 goalT 4 :=
  lower_iso isoMv_d27_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d27_8

def dom_d23_20 : Nat := (1157425104503701504 * 18446744073709551616 + 1157425104503701504)
set_option maxRecDepth 100000 in
def roots_d23_20 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_20 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d23_20 : Lower dom_d15_6 roots_d15_6 (applyMoves isoMv_d23_20 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_6
theorem low_d23_20 : Lower dom_d23_20 roots_d23_20 goalT 4 :=
  lower_iso isoMv_d23_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_20

def dom_d19_16 : Nat := (1229764173535182848 * 18446744073709551616 + 1229764173535182848)
set_option maxRecDepth 100000 in
def roots_d19_16 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_16 : Lower dom_d19_16 roots_d19_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157425104503701504 * 18446744073709551616 + 1157425104503701504), 88, 92)] (by decide +kernel) (by decide +kernel) low_d23_20

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (18, 50), (18, 82), (22, 30), (22, 54), (22, 86), (24, 56), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 96), (34, 50), (34, 98), (36, 44), (36, 100), (38, 46), (38, 54), (38, 102), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 50), (48, 56), (48, 112), (52, 54), (52, 60), (52, 116), (64, 96), (66, 82), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 104), (74, 78), (74, 90), (74, 106), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [12, 12, 14, 14, 14, 18, 18, 22, 22, 22, 24, 26, 26, 26, 28, 28, 28, 32, 34, 34, 36, 36, 38, 38, 38, 40, 40, 40, 42, 42, 42, 48, 48, 48, 52, 52, 52, 64, 66, 66, 68, 68, 70, 70, 70, 72, 72, 74, 74, 74, 80, 80, 84, 84, 84, 88, 88, 88]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [44, 76, 30, 46, 78, 50, 82, 30, 54, 86, 56, 30, 58, 90, 30, 60, 92, 96, 50, 98, 44, 100, 46, 54, 102, 44, 56, 104, 46, 58, 106, 50, 56, 112, 54, 60, 116, 96, 82, 98, 76, 100, 78, 86, 102, 76, 104, 78, 90, 106, 82, 112, 86, 92, 116, 90, 92, 120]
def Sd1_0_mpG : Nat := 2 ^ 58 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 3 => 3
  | 4 => 15
  | 5 => 80
  | 6 => 196
  | 7 => 238
  | 8 => 102
  | 9 => 16
  | 10 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(4919131752989213764 * 18446744073709551616 + 4919131752917647360), (6124988953138320640 * 18446744073709551616 + 6124988951712235520), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148914691147059200 * 18446744073709551616 + 5764695485306654720), (6144129251542323200 * 18446744073709551616 + 5764695485306654720), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (6148914691236517205 * 18446744073709551616 + 6144129251273867264), (4919131752989213764 * 18446744073709551616 + 4919131752989213764), (6148820867675914240 * 18446744073709551616 + 6148820867586457600), (5764695485306654720 * 18446744073709551616 + 5764695485306654720), (6144129251273867264 * 18446744073709551616 + 0), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148908828516700160 * 18446744073709551616 + 6148908828516700160), (6148908828588265472 * 18446744073709551616 + 4919056694140731392), (6148914691236517205 * 18446744073709551616 + 0), (5787213827046133840 * 18446744073709551616 + 5787213827046133840), (6124988953138320640 * 18446744073709551616 + 6124988952853086208), (6148914690950168576 * 18446744073709551616 + 4919056694140731392), (6148914691236517205 * 18446744073709551616 + 6148914689804861440), 6148914691236517205, (4919056694140731392 * 18446744073709551616 + 4919056694140731392), (6148914691236517205 * 18446744073709551616 + 6124895493223874560), 24019198012642645, (6072066159946256384 * 18446744073709551616 + 6072066159946256384), (6124895494649937920 * 18446744073709551616 + 6124895494649937920), (6148914690950168576 * 18446744073709551616 + 6148914690950168576), (6148914691147059200 * 18446744073709551616 + 6148914691147059200), (6148914691236517205 * 18446744073709551616 + 5764695485306654720), (5787213827046133840 * 18446744073709551616 + 5787213826776629248), (6148914691236517205 * 18446744073709551616 + 4919056694140731392), (6148820866244280320 * 18446744073709551616 + 6148820866244280320), (6148914690950168576 * 18446744073709551616 + 0), (6148914691236517205 * 18446744073709551616 + 6148914691147059200), (6124988951712235520 * 18446744073709551616 + 6124988951712235520), (6148914691147059200 * 18446744073709551616 + 0), (6148820867675914240 * 18446744073709551616 + 6148820866244280320), (6148914689804861440 * 18446744073709551616 + 0), (384219205929862485 * 18446744073709551616 + 384219205929862485), (1229857997095785813 * 18446744073709551616 + 1229857997095785813), 1431655765, (76848531290260821 * 18446744073709551616 + 76848531290260821), (6148914691236517205 * 18446744073709551616 + 6148914690950168576), (6148914691218624512 * 18446744073709551616 + 6148914691218624512), (1431655765 * 18446744073709551616 + 1431655765), (4785439962649941 * 18446744073709551616 + 4785439962649941), (286348629 * 18446744073709551616 + 1229857997095785813), (6148820867675914240 * 18446744073709551616 + 6124895493223874560), (6148914691236517205 * 18446744073709551616 + 6124988951712235520), (6148914691236517205 * 18446744073709551616 + 6124895494649937920), (6144129251273867264 * 18446744073709551616 + 6144129251273867264), (6124895494649937920 * 18446744073709551616 + 6124895493223874560), (6148914689804861440 * 18446744073709551616 + 4919056692995424256), (6148914691236517205 * 18446744073709551616 + 6072066159946256384), (6148908828516700160 * 18446744073709551616 + 0), (23925738098196565 * 18446744073709551616 + 23925738098196565), (6148914689804861440 * 18446744073709551616 + 1431655765), (6148914691236517205 * 18446744073709551616 + 6148820866244280320), (6148914690950168576 * 18446744073709551616 + 4919056692995424256), (24019196586579285 * 18446744073709551616 + 24019196586579285), (6148914689804861440 * 18446744073709551616 + 5764695483964456960), (6124895493223874560 * 18446744073709551616 + 6124895493223874560), (6148914691236517205 * 18446744073709551616 + 6148908828516700160), (361700864190383365 * 18446744073709551616 + 361700864190383365), 6124895494649937920]
  | 1 => [1229857997095785813, (286348629 * 18446744073709551616 + 286348629), (6124988953054433280 * 18446744073709551616 + 6124988953054433280), 6148820867675914240, (6148820867675914240 * 18446744073709551616 + 6148820867389587456), 93824992236885, (6148914691230946560 * 18446744073709551616 + 6148914689804861440), (6148914691236517205 * 18446744073709551616 + 286348629), (6148914689804861440 * 18446744073709551616 + 6148914690091210069), (4785439677415509 * 18446744073709551616 + 1229857997095785813), 23925739524281685, (6148820867670343680 * 18446744073709551616 + 6148820866244280320), (5764695485306654720 * 18446744073709551616 + 5764695485396112725), (6148914691236517205 * 18446744073709551616 + 6148820867389587456), (93823560602965 * 18446744073709551616 + 93823560602965), 6124988953138320640, (365077790805 * 18446744073709551616 + 93824992236885), 6148914690950168576, (6148820867586457600 * 18446744073709551616 + 6148820867586457600), (6148908828606156800 * 18446744073709551616 + 5764695485306654720), (89458005 * 18446744073709551616 + 89458005), 6124988951712235520, (6148914691236517205 * 18446744073709551616 + 6124988953054433280), (23925738098196565 * 18446744073709551616 + 23925739524281685), (5570645 * 18446744073709551616 + 1431655765), (6148820867389587456 * 18446744073709551616 + 6148820867389587456), (6148914691235403008 * 18446744073709551616 + 6148914690950168576), 89458005, (1229782938247303441 * 18446744073709551616 + 1229782938247303441), (6124988953138320640 * 18446744073709551616 + 6124895493223874560), (5862719817045 * 18446744073709551616 + 5862719817045), (23925739524281685 * 18446744073709551616 + 23925739524281685), (1431655765 * 18446744073709551616 + 1342197760), (6148914326158726400 * 18446744073709551616 + 6148820866244280320), (1431655765 * 18446744073709551616 + 0), 4919131752989213764, (6148914691236517205 * 18446744073709551616 + 1431655765), (6148914691236517205 * 18446744073709551616 + 5787213825698693120), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (6148914689804883285 * 18446744073709551616 + 93823560602965), (1431633920 * 18446744073709551616 + 1431633920), 6148914689804861440, (6148820867675914240 * 18446744073709551616 + 5764607524376412160), (93824992236885 * 18446744073709551616 + 93824992236885), 1229782939392628053, (6124988953138320640 * 18446744073709551616 + 0), (6148914690950186052 * 18446744073709551616 + 6148914689804861440), (6148914691236517205 * 18446744073709551616 + 4919131751843889152), (4919131751843889152 * 18446744073709551616 + 4919131751843889152), (6148914326164275200 * 18446744073709551616 + 6124988951712235520), (84215045 * 18446744073709551616 + 1431655765), (6148820867675914240 * 18446744073709551616 + 0), 5787213827046133840, (6148914691152302160 * 18446744073709551616 + 6148914689804861440), (4919131752989213764 * 18446744073709551616 + 0), (6144129251559101696 * 18446744073709551616 + 4919056694140731392), (5787213827046133840 * 18446744073709551616 + 5787213825698693120), 384219205929862485, (6148914691230924800 * 18446744073709551616 + 6148914691230924800), (1426085120 * 18446744073709551616 + 1426085120), (1347440720 * 18446744073709551616 + 1347440720), (4919131752989213764 * 18446744073709551616 + 4919131751843889152), (5787213827046133840 * 18446744073709551616 + 0)]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [4, 2, 5, 6], [7, 1, 8, 3]]
  | _ => []
def Sd1_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[9, 10, 2, 5, 6], [11, 12, 13, 5, 14], [15, 16, 2, 17, 18], [19, 20, 9, 5, 21], [22, 20, 9, 5], [23, 24, 25, 26, 14], [20, 24, 26, 27, 18], [28, 11, 2, 17, 18], [23, 24, 5, 29, 27], [20, 15, 16, 30, 31], [7, 1, 2, 3, 32], [0, 9, 33, 2, 34], [22, 20, 9, 5, 21], [20, 28, 11, 35, 36], [7, 9, 1, 8, 36]]
  | _ => []
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[37, 38, 24, 5, 14], [39, 15, 11, 2, 17, 18], [40, 20, 9, 24, 5, 14], [15, 11, 2, 17, 18, 41], [20, 9, 24, 5, 42, 14], [22, 20, 15, 11, 5], [19, 43, 20, 9, 24], [7, 1, 2, 3, 18], [19, 20, 11, 12, 5], [44, 9, 2, 5, 14], [20, 15, 16, 2, 5, 31], [20, 28, 11, 2, 36, 18], [45, 15, 11, 2, 17, 18], [20, 9, 46, 5, 14, 47], [38, 9, 5, 14, 48], [9, 49, 2, 5, 14, 29], [20, 9, 50, 5, 14, 18], [7, 15, 16, 2, 51, 14], [20, 9, 24, 5, 14, 52], [20, 9, 24, 5, 14, 32], [19, 20, 11, 12, 5, 14], [19, 20, 9, 5, 48], [15, 11, 30, 31, 25, 29], [7, 9, 1, 8, 5, 14], [20, 9, 5, 21], [20, 9, 24, 5, 27, 18], [20, 11, 53, 12, 5, 14], [19, 38, 9, 24, 5], [20, 15, 16, 30, 25, 14], [20, 9, 24, 25, 26, 14], [54, 7, 15, 2, 55], [20, 23, 24, 5, 26, 14], [45, 15, 11, 2, 18], [20, 9, 24, 26, 14, 18], [20, 9, 5, 14, 21], [20, 9, 23, 5, 14, 48], [20, 9, 2, 5, 29, 47], [22, 7, 9, 2, 5, 21], [15, 11, 25, 14, 29, 56], [15, 11, 2, 57, 17, 18], [20, 9, 1, 35, 5, 14], [43, 38, 9, 24, 14], [19, 7, 9, 2, 5, 21], [19, 58, 20, 9, 5], [9, 23, 24, 5, 14, 29], [7, 9, 11, 8, 59, 14], [0, 9, 11, 2, 5, 34], [9, 49, 2, 5, 14, 6], [0, 9, 1, 2, 5, 14], [39, 15, 11, 2, 17], [7, 1, 2, 26, 27, 18], [19, 20, 9, 60, 5], [7, 15, 11, 35, 17, 18], [7, 2, 5, 26, 27, 47], [39, 20, 9, 24, 5, 14], [19, 20, 9, 60, 5, 14], [20, 11, 2, 26, 27, 18], [23, 11, 2, 25, 26, 14], [20, 15, 11, 31, 25, 56], [20, 9, 11, 5, 14, 61], [9, 24, 5, 25, 14, 29], [7, 9, 33, 2, 34, 32], [7, 9, 11, 2, 55, 18], [20, 15, 11, 2, 55]]
  | 1 => [[7, 9, 1, 2, 3, 18], [20, 9, 24, 5, 29, 27], [23, 11, 2, 5, 29, 27], [7, 11, 2, 53, 5, 61], [62, 7, 11, 2, 55], [15, 24, 11, 25, 29, 18], [7, 9, 11, 8, 36, 18], [44, 9, 49, 2, 5, 14], [63, 19, 20, 9, 5], [0, 9, 33, 2, 26, 14], [64, 20, 9, 24, 5, 14], [65, 20, 9, 24, 5, 14], [15, 11, 25, 29, 56], [15, 11, 30, 25, 29, 18], [7, 66, 2, 26, 27, 18], [20, 15, 11, 35, 36, 41]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[15, 11, 2, 51, 25, 14, 29], [22, 7, 15, 11, 2, 5], [67, 43, 20, 15, 11, 14], [64, 20, 15, 11, 30, 5, 14], [58, 20, 9, 5, 14], [7, 9, 50, 2, 5, 14, 18], [20, 9, 11, 2, 25, 26, 14], [7, 9, 2, 5, 26, 14, 47], [20, 15, 16, 2, 5, 25, 14], [67, 19, 20, 9, 11, 5], [20, 15, 11, 68, 5, 14, 41], [69, 20, 15, 11, 5, 14, 56], [7, 9, 1, 35, 2, 5, 14], [20, 9, 5, 14, 48], [20, 15, 11, 2, 25, 70, 14], [19, 38, 15, 11, 30, 5], [67, 19, 43, 20, 15, 11], [37, 7, 2, 5, 14, 48], [19, 20, 15, 11, 30, 25], [20, 11, 12, 5, 14], [20, 15, 11, 2, 5, 14, 71], [20, 15, 24, 11, 25, 14, 18], [20, 15, 11, 2, 5, 72, 14], [73, 20, 15, 11, 2, 5, 14], [19, 7, 11, 2, 12, 5, 14], [7, 9, 11, 2, 59, 27, 18], [74, 7, 9, 33, 2, 5, 14], [7, 15, 11, 2, 17, 18], [20, 15, 11, 75, 5, 70, 14], [7, 15, 11, 2, 51, 14, 41], [15, 11, 2, 17, 18], [20, 9, 24, 5, 14, 29], [7, 76, 15, 11, 2, 5, 14], [39, 7, 9, 11, 2, 36, 18], [64, 20, 15, 24, 11, 5, 14], [20, 15, 11, 2, 5, 29, 47], [19, 7, 9, 2, 5, 47], [40, 20, 9, 11, 2, 5, 14], [15, 11, 30, 25, 14, 29], [19, 20, 9, 11, 30, 5], [20, 15, 11, 5, 14, 56, 77], [45, 7, 15, 11, 2, 5, 14], [45, 15, 11, 2, 5, 14], [19, 20, 9, 24, 5, 14], [37, 20, 24, 5, 14], [19, 43, 78, 7, 9, 11], [19, 7, 15, 11, 2, 5, 21], [22, 7, 15, 11, 2, 5, 14], [20, 9, 11, 2, 5, 14, 52], [79, 19, 78, 7, 9, 5], [20, 9, 23, 24, 5, 14], [20, 15, 11, 2, 17, 18], [20, 15, 11, 2, 51, 14, 41], [39, 7, 9, 11, 2, 36], [64, 20, 9, 11, 2, 5, 14], [39, 7, 15, 11, 2, 55], [19, 38, 15, 24, 11, 5], [80, 7, 15, 11, 2, 5, 14], [39, 62, 7, 11, 2, 36], [81, 20, 15, 11, 2, 5, 14], [74, 7, 15, 11, 2, 5, 14], [69, 20, 15, 11, 5, 14], [7, 9, 33, 2, 5, 14, 32], [9, 11, 2, 5, 25, 14, 29]]
  | 1 => [[19, 7, 9, 60, 2, 5], [20, 15, 11, 46, 5, 14, 47], [43, 54, 38, 15, 2, 14], [20, 9, 11, 2, 5, 42, 14], [7, 15, 11, 8, 5, 14, 27], [45, 20, 15, 11, 2, 5, 14], [38, 15, 11, 2, 36, 18], [20, 15, 11, 5, 29, 56], [20, 9, 11, 82, 5, 26, 14], [19, 20, 15, 11, 30, 25, 14], [19, 37, 20, 11, 2, 5], [20, 28, 11, 2, 5, 14, 41], [43, 7, 9, 1, 2, 14], [20, 15, 11, 30, 31, 25, 14], [7, 9, 1, 2, 5, 27, 18], [15, 11, 2, 25, 29, 18], [74, 20, 15, 11, 2, 5, 14], [0, 9, 11, 2, 5, 14, 18], [7, 9, 33, 2, 26, 14, 32], [39, 7, 9, 1, 2, 5, 14], [15, 11, 2, 5, 25, 29, 18], [43, 20, 9, 24, 14], [7, 11, 2, 83, 5, 26, 14], [19, 43, 38, 15, 11, 2], [7, 9, 11, 2, 34, 26, 18], [0, 9, 11, 2, 5, 26, 14], [37, 38, 11, 2, 5, 14], [84, 7, 9, 33, 2, 5, 14], [44, 20, 15, 11, 2, 5, 14], [20, 9, 11, 35, 5, 14, 18], [85, 19, 7, 9, 2, 5], [20, 9, 11, 2, 5, 27, 18], [7, 15, 11, 2, 55, 5], [7, 9, 2, 5, 26, 14, 86], [87, 7, 15, 11, 2, 36, 18], [0, 9, 11, 2, 5, 14, 27], [39, 20, 9, 11, 2, 5, 14], [7, 9, 66, 2, 26, 14, 18], [20, 9, 33, 2, 5, 14, 29], [20, 15, 11, 5, 14, 77], [44, 15, 11, 49, 2, 5, 14], [9, 23, 11, 2, 5, 14, 29], [15, 11, 10, 49, 2, 5, 14], [39, 78, 7, 15, 11, 36], [88, 20, 15, 11, 2, 5, 14], [45, 15, 11, 2, 5, 17, 14], [19, 58, 7, 9, 2, 5], [20, 15, 11, 30, 5, 29, 18], [38, 9, 33, 2, 5, 14], [43, 38, 15, 11, 30, 14], [19, 43, 20, 9, 11, 2], [84, 7, 9, 33, 2, 26, 14], [7, 9, 15, 1, 2, 36, 18], [20, 9, 11, 12, 5, 14], [7, 15, 11, 2, 55, 18], [7, 15, 11, 25, 14, 56], [39, 20, 15, 24, 11, 5, 14], [7, 15, 11, 2, 59, 27, 18], [7, 9, 11, 8, 5, 14, 18], [20, 9, 11, 2, 5, 14, 41], [65, 20, 15, 11, 89, 5, 14], [20, 15, 11, 2, 5, 90, 14], [19, 7, 11, 2, 12, 5], [78, 7, 9, 5, 14, 47]]
  | 2 => [[7, 9, 11, 2, 5, 34, 32], [7, 11, 2, 12, 5, 14, 61], [7, 15, 11, 2, 55], [7, 33, 2, 5, 26, 14, 27], [7, 9, 11, 2, 5, 14, 61], [39, 7, 9, 33, 2, 5, 14], [20, 15, 11, 5, 14, 21], [84, 7, 9, 24, 2, 5, 14], [63, 19, 7, 9, 2, 5], [43, 7, 9, 2, 14, 47], [38, 15, 11, 5, 14, 56], [7, 9, 2, 5, 21], [19, 43, 20, 15, 24, 11], [65, 7, 15, 11, 30, 14], [91, 7, 9, 11, 2, 5, 14], [7, 9, 66, 2, 5, 14, 32], [7, 9, 76, 11, 2, 5, 14], [20, 15, 11, 25, 14, 56], [15, 11, 49, 2, 5, 14, 29], [20, 23, 11, 2, 5, 26, 14], [19, 43, 78, 54, 7, 15], [20, 15, 24, 11, 5, 14, 41], [19, 7, 15, 33, 2, 26], [20, 9, 24, 5, 14, 18], [19, 20, 9, 33, 2, 5, 14], [78, 92, 15, 11, 36, 18], [20, 15, 24, 11, 5, 29, 18], [19, 43, 7, 9, 33, 2], [20, 9, 60, 5, 14], [20, 9, 24, 5, 26, 14], [43, 38, 15, 24, 11, 14], [20, 15, 16, 2, 5, 14, 41], [20, 15, 93, 11, 5, 14, 56], [67, 43, 20, 15, 11, 5, 14], [20, 15, 11, 35, 5, 14, 41], [19, 7, 9, 60, 2, 5, 14], [94, 7, 11, 2, 5, 14], [19, 95, 7, 9, 2, 5], [19, 7, 9, 2, 5, 48], [65, 20, 15, 11, 30, 14], [20, 9, 11, 5, 14, 56], [20, 15, 11, 35, 36, 18], [7, 9, 1, 2, 26, 14, 18], [20, 15, 11, 5, 14, 29, 56], [96, 7, 9, 11, 2, 5, 14], [43, 38, 9, 11, 2, 14], [19, 43, 78, 92, 15, 11], [19, 54, 38, 15, 2, 5], [22, 7, 15, 11, 2, 5, 21], [7, 9, 11, 8, 5, 14, 27], [7, 66, 2, 5, 26, 14, 27], [79, 19, 37, 7, 2, 5], [7, 9, 24, 35, 5, 14, 18], [7, 15, 1, 2, 5, 27, 18], [7, 24, 2, 5, 26, 14, 27], [20, 9, 11, 2, 5, 29, 27], [15, 11, 2, 25, 14, 29, 18], [20, 15, 11, 30, 25, 14, 18], [20, 9, 11, 2, 26, 14, 18], [19, 7, 9, 1, 2, 5], [65, 20, 9, 11, 2, 5, 14], [20, 15, 11, 2, 36, 18, 41], [19, 78, 7, 9, 33, 5], [15, 11, 2, 5, 31, 25, 29]]
  | 3 => [[20, 15, 11, 97, 5, 14], [0, 15, 11, 2, 5, 14, 27], [19, 20, 9, 24, 5], [7, 15, 24, 1, 35, 5, 14]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[19, 43, 7, 9, 11, 2], [19, 78, 7, 9, 11, 5], [64, 7, 15, 11, 2, 5, 14], [98, 43, 78, 7, 15, 11, 14], [19, 7, 15, 11, 2, 5, 25], [99, 19, 43, 7, 15, 11, 2], [39, 7, 15, 11, 2, 36], [19, 43, 7, 15, 11, 2, 100], [43, 7, 15, 11, 2, 14, 101], [79, 7, 9, 2, 5, 14], [7, 9, 15, 11, 2, 36, 18], [19, 7, 9, 33, 2, 5, 14], [19, 92, 15, 11, 30, 2, 5], [39, 7, 15, 11, 2, 5, 100], [19, 43, 7, 9, 11, 2, 5, 14], [7, 9, 11, 82, 2, 5, 26, 14], [39, 62, 7, 11, 2, 5, 14], [7, 15, 11, 2, 5, 17, 14], [39, 7, 15, 11, 30, 2, 5, 14], [19, 43, 7, 102, 15, 11, 2], [7, 15, 11, 5, 103, 14], [19, 7, 15, 11, 2, 5, 56], [7, 9, 11, 2, 5, 14, 27, 32], [7, 15, 11, 75, 2, 5, 70, 14], [19, 43, 7, 15, 11, 2, 5], [43, 7, 9, 33, 2, 14], [78, 7, 9, 33, 5, 14], [19, 104, 7, 15, 11, 2, 5], [7, 15, 11, 2, 5, 21], [19, 38, 15, 11, 2, 5], [79, 43, 7, 15, 11, 2, 5, 14], [20, 9, 11, 2, 5, 26, 14], [7, 9, 2, 5, 14, 47], [105, 19, 62, 7, 11, 2, 5], [19, 43, 7, 9, 11, 2, 14], [7, 9, 15, 2, 5, 14, 47], [7, 9, 11, 106, 2, 5, 14, 27], [43, 20, 9, 11, 2, 14], [19, 107, 7, 15, 11, 2, 5, 14], [20, 15, 11, 2, 5, 14, 18, 41], [98, 7, 15, 11, 2, 100], [7, 9, 33, 2, 26, 14], [20, 15, 11, 2, 5, 31, 25, 14], [108, 7, 15, 11, 2, 5, 14], [43, 62, 7, 109, 11, 2, 14], [43, 20, 15, 11, 2, 5, 14, 29], [7, 9, 1, 2, 5, 14, 18], [43, 78, 7, 15, 11, 14, 18], [19, 43, 7, 15, 11, 2], [78, 7, 9, 11, 5, 26, 14], [19, 43, 20, 15, 11, 2, 5], [39, 7, 9, 11, 2, 5, 14], [67, 19, 54, 7, 15, 2, 5], [67, 43, 7, 15, 11, 2, 14], [43, 78, 7, 9, 11, 14], [43, 7, 15, 11, 2, 25, 14], [19, 62, 7, 11, 2, 5, 18], [20, 15, 11, 2, 5, 70, 14], [43, 7, 15, 11, 2, 110, 14], [20, 15, 11, 30, 5, 14, 29], [19, 7, 15, 11, 2, 5, 48], [74, 7, 15, 33, 11, 2, 5, 14], [98, 43, 62, 7, 11, 2, 14], [39, 7, 15, 11, 35, 2, 5, 14]]
  | 1 => [[78, 7, 15, 11, 5, 70, 14], [108, 7, 15, 11, 2, 5, 14, 111], [20, 15, 11, 30, 5, 25, 14], [43, 38, 15, 11, 2, 5, 14], [20, 9, 23, 11, 2, 5, 14], [78, 54, 7, 15, 5, 14, 18], [19, 7, 15, 60, 11, 2, 5], [78, 92, 15, 11, 36, 5, 14], [7, 15, 11, 2, 5, 14, 21], [67, 19, 92, 15, 11, 2, 5], [7, 15, 11, 2, 5, 14, 27, 32], [39, 7, 102, 15, 11, 2, 5, 14], [43, 7, 15, 11, 2, 14, 56], [7, 15, 1, 11, 35, 2, 5, 14], [20, 15, 11, 2, 36, 18], [19, 78, 112, 7, 15, 11, 5], [19, 7, 9, 11, 2, 5, 18], [78, 7, 15, 11, 5, 14, 47], [43, 38, 15, 11, 2, 14], [54, 20, 15, 2, 5, 14, 29], [98, 43, 7, 9, 11, 2, 14], [78, 7, 15, 11, 5, 14, 111], [78, 92, 15, 11, 5, 14, 18], [7, 15, 11, 2, 113, 5, 14], [20, 15, 11, 30, 5, 14, 56], [7, 15, 33, 2, 26, 14], [87, 7, 15, 11, 2, 5, 14, 18], [20, 15, 11, 2, 5, 14, 41], [114, 7, 15, 11, 2, 5, 14], [74, 7, 15, 11, 2, 5, 14, 47], [43, 7, 15, 11, 2, 5, 14, 27], [39, 7, 15, 11, 2, 5, 14], [7, 15, 50, 11, 2, 5, 14, 18], [7, 9, 1, 2, 5, 14], [43, 7, 9, 11, 115, 2, 14], [19, 78, 54, 7, 15, 5], [88, 7, 15, 11, 2, 5, 14], [65, 20, 15, 11, 2, 5, 14], [20, 15, 11, 2, 25, 14, 18], [19, 43, 62, 7, 11, 2, 14], [19, 20, 7, 15, 11, 30, 5], [19, 20, 15, 11, 2, 5, 29], [43, 62, 7, 11, 2, 14, 18], [54, 38, 15, 2, 5, 14], [19, 7, 9, 15, 33, 2, 5, 14], [38, 15, 109, 11, 2, 5, 14], [116, 19, 54, 7, 15, 2, 5], [19, 7, 15, 60, 11, 2, 5, 14], [19, 7, 9, 24, 2, 5], [64, 20, 15, 11, 2, 5, 14], [7, 9, 33, 2, 5, 14, 18], [7, 9, 11, 2, 5, 27, 18], [19, 20, 15, 11, 2, 5, 25], [58, 7, 9, 2, 5, 14], [67, 19, 20, 15, 11, 5], [43, 7, 15, 11, 2, 14, 27], [37, 7, 11, 30, 2, 5, 14], [7, 11, 2, 12, 5, 14], [20, 15, 11, 49, 2, 5, 14], [19, 20, 9, 11, 2, 5, 14], [67, 19, 43, 7, 15, 11, 2], [92, 15, 11, 2, 5, 14, 56], [63, 19, 7, 15, 11, 2, 5], [62, 7, 11, 2, 5, 70, 14]]
  | 2 => [[20, 9, 11, 2, 5, 14, 18], [7, 15, 11, 2, 5, 14, 29, 18], [39, 43, 7, 15, 11, 2, 14], [19, 78, 7, 9, 11, 5, 14], [54, 7, 15, 2, 5, 117, 14], [85, 19, 7, 15, 11, 2, 5], [43, 7, 9, 11, 2, 14, 18], [20, 15, 109, 11, 30, 5, 14], [7, 15, 11, 2, 51, 5, 14, 29], [43, 78, 118, 7, 15, 11, 14], [7, 9, 15, 1, 2, 5, 14, 18], [20, 15, 11, 119, 2, 5, 14], [105, 19, 43, 7, 15, 11, 2], [105, 19, 78, 7, 15, 11, 5], [19, 7, 15, 11, 35, 2, 5], [7, 120, 15, 11, 2, 36, 18], [15, 11, 2, 5, 17, 14], [19, 7, 9, 24, 2, 5, 14], [19, 43, 78, 7, 15, 11, 5], [43, 78, 54, 7, 15, 14], [19, 7, 9, 11, 30, 2, 5], [43, 78, 92, 15, 11, 5, 14], [104, 43, 92, 15, 11, 2, 14], [43, 20, 15, 11, 2, 14, 29], [19, 43, 7, 15, 24, 11, 2], [20, 9, 24, 5, 14], [7, 15, 11, 2, 5, 27, 18], [43, 7, 9, 24, 2, 14], [19, 38, 15, 11, 2, 5, 14], [121, 7, 15, 11, 2, 5, 14, 27], [43, 20, 15, 11, 2, 25, 14], [7, 9, 11, 2, 5, 14, 56], [39, 19, 7, 15, 11, 2, 5], [38, 15, 11, 2, 5, 14, 18], [19, 107, 7, 15, 11, 2, 5], [19, 43, 78, 7, 15, 11], [38, 15, 24, 11, 5, 14], [79, 19, 7, 9, 15, 2, 5], [7, 9, 11, 2, 5, 26, 14, 32], [43, 78, 92, 15, 11, 14], [7, 9, 66, 2, 5, 26, 14], [65, 20, 15, 11, 2, 5, 25, 14], [64, 20, 15, 11, 2, 5, 14, 29], [19, 7, 15, 11, 2, 5, 122], [78, 7, 15, 11, 36, 18], [43, 7, 15, 11, 2, 14, 18], [19, 123, 43, 7, 15, 11, 2], [39, 7, 120, 15, 11, 2, 5, 14], [20, 15, 109, 11, 2, 5, 25, 14], [7, 15, 11, 35, 2, 36, 18], [19, 7, 9, 11, 30, 2, 5, 14], [7, 9, 11, 2, 5, 3, 14], [7, 15, 11, 46, 2, 5, 14, 47], [7, 15, 11, 2, 26, 14, 18], [39, 19, 43, 7, 15, 11, 2], [43, 7, 15, 11, 35, 2, 14], [20, 9, 11, 30, 5, 14], [19, 43, 20, 7, 15, 11, 2], [19, 58, 7, 15, 11, 2, 5], [39, 7, 15, 24, 11, 2, 5, 14], [67, 19, 7, 9, 11, 2, 5], [19, 43, 62, 7, 11, 2, 5], [19, 43, 78, 7, 15, 11, 14], [39, 7, 15, 11, 2, 36, 18]]
  | 3 => [[37, 20, 11, 2, 5, 14], [19, 7, 15, 11, 2, 5, 101], [19, 78, 92, 15, 11, 5], [15, 11, 2, 5, 25, 14, 29], [39, 78, 7, 15, 11, 5, 14], [7, 9, 11, 30, 2, 5, 14, 27], [95, 7, 9, 2, 5, 14], [54, 20, 15, 2, 5, 14, 18], [19, 43, 62, 7, 11, 2], [7, 9, 2, 5, 14, 48], [19, 78, 54, 7, 15, 5, 14], [43, 7, 15, 11, 2, 70, 14], [7, 15, 24, 11, 35, 5, 14, 18], [19, 43, 7, 15, 11, 30, 2], [19, 7, 15, 11, 2, 5, 100], [105, 19, 7, 9, 11, 2, 5], [7, 9, 11, 35, 2, 5, 14, 18], [19, 7, 9, 33, 2, 5], [124, 43, 54, 7, 15, 2, 14], [20, 15, 11, 2, 5, 14, 29, 18], [38, 15, 11, 2, 36, 5, 14], [7, 15, 11, 2, 5, 14, 41], [62, 7, 11, 2, 36, 18], [19, 58, 7, 15, 11, 2, 5, 14], [20, 15, 24, 11, 5, 14, 29], [7, 9, 60, 2, 5, 14], [19, 20, 15, 11, 2, 5, 25, 14], [20, 9, 11, 2, 5, 14, 29], [39, 7, 15, 11, 2, 36, 5], [38, 15, 11, 30, 5, 14], [43, 78, 7, 15, 109, 11, 14], [7, 9, 24, 2, 5, 14, 18], [19, 20, 9, 11, 2, 5], [65, 7, 15, 11, 2, 5, 14], [20, 15, 11, 2, 5, 25, 14, 18], [74, 7, 15, 11, 2, 5, 14], [20, 15, 11, 2, 51, 5, 14, 29], [20, 15, 24, 11, 5, 25, 14], [39, 20, 7, 15, 11, 2, 5, 14], [19, 7, 15, 11, 2, 5, 29], [19, 78, 92, 15, 11, 5, 14], [19, 54, 7, 15, 30, 2, 5], [19, 43, 7, 15, 11, 2, 18], [19, 78, 7, 15, 11, 5, 18], [19, 124, 43, 7, 15, 11, 2], [39, 7, 9, 11, 2, 5, 14, 18]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[7, 9, 15, 11, 2, 5, 14, 18], [43, 78, 7, 15, 11, 5, 14], [7, 15, 11, 2, 5, 14, 29], [20, 15, 11, 2, 5, 14, 29], [7, 15, 11, 2, 5, 70, 14], [19, 20, 7, 15, 11, 2, 5, 14], [105, 7, 15, 11, 2, 5, 14], [62, 7, 109, 11, 2, 5, 14], [7, 9, 15, 33, 2, 5, 14], [7, 15, 11, 2, 5, 122, 14], [7, 9, 11, 115, 2, 5, 14], [98, 43, 7, 15, 11, 2, 5, 14], [62, 7, 11, 2, 36, 5, 14], [19, 7, 102, 15, 11, 2, 5, 14], [19, 7, 15, 11, 2, 5, 18], [43, 7, 15, 24, 11, 2, 14], [43, 7, 15, 33, 11, 2, 14], [43, 7, 15, 11, 2, 14, 100], [7, 15, 11, 2, 5, 117, 14], [19, 7, 15, 11, 2, 5], [19, 7, 9, 11, 2, 5], [19, 112, 7, 15, 11, 2, 5], [58, 7, 15, 11, 2, 5, 14], [7, 15, 11, 2, 36, 18], [107, 7, 15, 11, 2, 5, 14], [43, 20, 7, 15, 11, 2, 5, 14], [19, 78, 7, 15, 11, 5], [19, 43, 7, 15, 11, 2, 5], [39, 7, 15, 11, 2, 5, 14, 18], [19, 7, 15, 11, 30, 2, 5, 14], [7, 15, 11, 2, 5, 26, 14], [78, 7, 15, 109, 11, 5, 14], [7, 9, 11, 2, 36, 5, 14], [39, 7, 15, 11, 2, 5, 14], [78, 118, 7, 15, 11, 5, 14], [43, 7, 15, 109, 11, 2, 5, 14], [78, 92, 15, 11, 5, 14], [125, 7, 15, 11, 2, 5, 14, 18], [7, 15, 11, 30, 2, 5, 14, 18], [19, 7, 9, 15, 11, 2, 5], [78, 7, 15, 11, 36, 5, 14], [116, 19, 7, 15, 11, 2, 5], [7, 9, 11, 30, 2, 5, 14], [105, 19, 7, 15, 11, 2, 5], [78, 54, 7, 15, 5, 14], [54, 20, 15, 2, 5, 14], [43, 62, 7, 11, 2, 14], [7, 15, 11, 2, 5, 14, 101], [19, 7, 15, 24, 11, 2, 5, 14], [19, 43, 7, 15, 11, 2, 14], [20, 15, 11, 2, 5, 25, 14], [43, 7, 126, 15, 11, 2, 5, 14], [7, 15, 24, 11, 2, 5, 14, 18], [43, 7, 15, 11, 2, 14, 18], [7, 15, 11, 2, 5, 14, 48], [67, 7, 15, 11, 2, 5, 14], [43, 7, 15, 11, 2, 14], [43, 7, 9, 11, 2, 14], [43, 112, 7, 15, 11, 2, 14], [7, 15, 11, 2, 5, 14, 100], [7, 15, 11, 2, 5, 14, 56], [20, 7, 15, 11, 2, 36, 5, 14], [19, 92, 15, 11, 2, 5], [43, 78, 7, 15, 11, 14]]
  | 1 => [[124, 43, 7, 15, 11, 2, 14], [104, 43, 7, 15, 11, 2, 14], [19, 7, 15, 11, 30, 2, 5], [7, 15, 11, 2, 36, 5, 18], [19, 62, 7, 11, 2, 5, 14], [7, 15, 60, 11, 2, 5, 14], [98, 43, 7, 15, 11, 2, 14], [38, 15, 11, 2, 5, 14], [62, 7, 11, 2, 5, 14, 18], [92, 15, 11, 30, 2, 5, 14], [7, 15, 33, 11, 115, 2, 5, 14], [43, 7, 15, 11, 115, 2, 14], [54, 7, 15, 30, 2, 5, 14], [7, 15, 11, 35, 2, 5, 14, 18], [19, 7, 9, 11, 2, 5, 14], [19, 7, 15, 24, 11, 2, 5], [43, 20, 7, 15, 11, 2, 14], [67, 19, 7, 15, 11, 2, 5], [43, 62, 7, 11, 2, 5, 14], [19, 43, 7, 15, 11, 2], [7, 15, 11, 35, 2, 5, 14], [19, 78, 7, 15, 11, 5, 14], [19, 43, 7, 15, 11, 2, 5, 14], [43, 118, 7, 15, 11, 2, 14], [7, 15, 11, 2, 5, 14, 18], [7, 9, 11, 2, 5, 14, 18], [112, 7, 15, 11, 2, 5, 14, 18], [78, 7, 15, 11, 5, 14, 18], [43, 7, 15, 11, 2, 36, 14], [43, 7, 15, 11, 2, 5, 14, 18], [20, 9, 11, 2, 5, 14], [43, 7, 15, 11, 2, 5, 14], [78, 112, 7, 15, 11, 5, 14], [43, 7, 9, 11, 2, 5, 14], [7, 9, 24, 2, 5, 14], [7, 9, 33, 2, 5, 14], [7, 15, 11, 30, 2, 5, 14, 56], [104, 7, 15, 11, 2, 5, 14]]
  | _ => []
def Sd1_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[7, 15, 11, 30, 2, 5, 14], [20, 15, 11, 2, 5, 14], [43, 7, 15, 11, 2, 5, 14], [43, 7, 15, 11, 2, 14], [7, 15, 109, 11, 2, 5, 14], [7, 9, 15, 11, 2, 5, 14], [118, 7, 15, 11, 2, 5, 14], [19, 7, 15, 11, 2, 5], [19, 7, 15, 11, 2, 5, 14], [112, 7, 15, 11, 2, 5, 14], [7, 15, 11, 2, 5, 14, 18], [7, 15, 11, 2, 36, 5, 14], [7, 15, 24, 11, 2, 5, 14], [78, 7, 15, 11, 5, 14], [62, 7, 11, 2, 5, 14], [7, 15, 11, 2, 5, 14]]
  | _ => []
def Sd1_0_stT_L10 : Nat → List (List Nat)
  | 0 => [[7, 15, 11, 2, 5, 14]]
  | _ => []
def Sd1_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd1_0_stT_L3
  | 4 => Sd1_0_stT_L4
  | 5 => Sd1_0_stT_L5
  | 6 => Sd1_0_stT_L6
  | 7 => Sd1_0_stT_L7
  | 8 => Sd1_0_stT_L8
  | 9 => Sd1_0_stT_L9
  | 10 => Sd1_0_stT_L10
  | _ => fun _ => []
def Sd1_0_SS (s j : Nat) : List Nat := ((Sd1_0_stT s (j / 64)).getD (j % 64) []).map Sd1_0_wireAt
def Sd1_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w))
theorem Sd1_0_SD_eq (s j : Nat) :
    Sd1_0_SD s j = (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w)) := rfl
def Sd1_0_htAt (s i : Nat) : Nat := hk 0 (Sd1_0_SS s i)
def Sd1_0_BM : Nat → Nat
  | 3 => 5
  | 4 => 23
  | 5 => 147
  | 6 => 314
  | 7 => 358
  | 8 => 164
  | 9 => 25
  | 10 => 2
  | _ => 1
def Sd1_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 2, 3, 3]
  | _ => []
def Sd1_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3, 4, 4, 4, 4, 5, 7, 8, 8, 8, 8, 9, 10, 11, 11, 13, 14, 14, 14]
  | _ => []
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 5, 5, 5, 7, 9, 11, 12, 12, 13, 15, 15, 16, 16, 17, 19, 19, 21, 21, 21, 22, 23, 24, 24, 24, 26, 27, 27, 27, 29, 30, 30, 30, 30, 31, 33, 33, 35, 35, 36, 36, 36, 36, 36, 36, 36, 37, 37]
  | 1 => [37, 37, 38, 40, 41, 42, 43, 43, 43, 45, 46, 48, 48, 48, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 52, 53, 53, 54, 54, 54, 54, 55, 55, 55, 55, 55, 56, 57, 58, 59, 59, 59, 59, 59, 59, 60, 60, 60, 60, 61, 62, 64, 64, 64, 65, 65, 66, 67, 68, 69]
  | 2 => [69, 69, 69, 71, 74, 74, 74, 74, 75, 75, 76, 76, 76, 76, 76, 77, 78, 78, 80]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 9, 11, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 16, 16, 16, 16, 17, 18, 18, 20, 20, 21, 21, 21, 22, 23, 23, 24, 24, 24, 25, 25, 27, 27, 27, 27, 27, 28]
  | 1 => [31, 31, 31, 31, 31, 31, 32, 33, 33, 33, 33, 33, 33, 35, 35, 35, 38, 39, 40, 40, 40, 41, 42, 44, 47, 47, 48, 49, 51, 51, 51, 51, 51, 51, 52, 53, 53, 53, 54, 55, 56, 57, 57, 58, 59, 59, 60, 62, 63, 63, 63, 65, 65, 65, 65, 66, 69, 70, 71, 71, 71, 71, 71, 71]
  | 2 => [72, 72, 72, 72, 74, 75, 75, 75, 75, 75, 76, 76, 77, 77, 77, 77, 78, 80, 81, 81, 81, 84, 86, 88, 90, 90, 90, 91, 91, 91, 91, 92, 93, 94, 94, 98, 100, 100, 100, 101, 102, 102, 102, 102, 103, 106, 107, 107, 107, 108, 109, 109, 109, 109, 109, 109, 110, 111, 111, 112, 114, 114, 114, 114]
  | 3 => [114, 114, 114, 115, 118, 119, 119, 119, 119, 119, 119, 120, 120, 122, 122, 122, 123, 123, 123, 123, 123, 124, 125, 125, 125, 125, 125, 127, 127, 128, 131, 131, 131, 132, 134, 134, 135, 137, 138, 139, 140, 141, 141, 142, 143, 143, 147, 147, 147, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 151, 152, 154, 156, 159]
  | 4 => [160, 160, 161, 161, 162, 163, 163, 163, 163, 163, 164, 165, 165, 167, 168, 168, 168, 168, 168, 169, 169, 169, 170, 172, 173, 174, 175, 175, 176, 177, 177, 179, 179, 180, 181, 181, 182, 182, 182, 184, 185, 187, 187, 187, 187, 187, 187, 187, 189, 190, 190, 190, 190, 191, 191, 194, 194, 194]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 1, 3, 4, 5, 6, 6, 6, 6, 6, 7, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 14, 14, 14, 15, 16, 17, 17, 17, 17, 18, 19, 19, 20, 23, 24, 25, 26, 27, 28, 28, 28, 29, 29, 30, 30, 30, 31, 31, 33, 34, 36, 36, 36, 38, 40, 40, 40]
  | 1 => [41, 43, 45, 46, 47, 49, 50, 51, 52, 52, 54, 55, 55, 56, 58, 58, 58, 59, 59, 61, 62, 63, 63, 63, 64, 64, 64, 64, 64, 65, 66, 68, 69, 69, 70, 70, 70, 71, 72, 73, 73, 74, 74, 75, 75, 76, 76, 76, 78, 78, 78, 80, 80, 80, 81, 81, 81, 82, 83, 84, 84, 85, 85, 86]
  | 2 => [86, 87, 89, 89, 90, 90, 92, 92, 92, 93, 93, 97, 97, 99, 100, 104, 105, 105, 105, 105, 106, 106, 107, 108, 108, 108, 110, 110, 112, 113, 114, 115, 117, 117, 117, 117, 118, 119, 120, 121, 122, 124, 124, 125, 126, 127, 128, 128, 129, 129, 129, 129, 129, 130, 131, 131, 132, 132, 133, 133, 133, 134, 135, 136]
  | 3 => [136, 136, 137, 138, 139, 139, 139, 139, 139, 139, 139, 139, 140, 140, 141, 143, 143, 144, 144, 145, 147, 147, 148, 149, 149, 149, 150, 150, 152, 152, 153, 154, 154, 154, 154, 155, 155, 156, 156, 157, 159, 159, 160, 160, 161, 161, 163, 164, 166, 166, 167, 167, 167, 168, 169, 169, 170, 170, 170, 172, 172, 172, 172, 172]
  | 4 => [173, 174, 174, 174, 174, 175, 176, 176, 177, 177, 177, 178, 178, 178, 179, 180, 180, 180, 181, 181, 181, 181, 181, 184, 184, 186, 186, 187, 187, 187, 187, 187, 187, 187, 187, 187, 188, 190, 191, 191, 192, 192, 194, 195, 195, 195, 196, 196, 196, 196, 196, 196, 196, 197, 197, 197, 199, 199, 199, 200, 200, 200, 200, 200]
  | 5 => [201, 201, 202, 203, 205, 206, 206, 207, 209, 210, 210, 210, 211, 211, 211, 211, 212, 215, 217, 217, 218, 219, 221, 223, 223, 224, 226, 226, 227, 229, 230, 232, 232, 232, 235, 236, 236, 238]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 6, 7, 8, 9, 9, 9, 9, 11, 12, 13, 13, 13, 13, 13, 15, 15, 18, 19, 19, 20, 22, 23, 23, 24, 25, 25, 26, 28, 28, 29, 31, 31, 31, 33, 34, 35, 35, 37, 37, 39, 41, 42, 42, 42, 42, 43, 43, 43, 44, 44, 45]
  | 1 => [46, 47, 47, 47, 47, 48, 48, 48, 49, 49, 50, 50, 50, 50, 50, 51, 51, 53, 53, 54, 55, 55, 55, 56, 57, 59, 60, 62, 62, 63, 63, 63, 65, 65, 65, 65, 65, 65, 65, 66, 67, 68, 68, 68, 70, 70, 70, 70, 70, 70, 70, 70, 71, 73, 74, 74, 74, 74, 74, 74, 75, 75, 76, 76]
  | 2 => [76, 76, 76, 78, 79, 80, 83, 84, 85, 85, 85, 86, 86, 86, 86, 88, 89, 91, 91, 91, 91, 91, 91, 91, 94, 94, 94, 95, 95, 96, 98, 98, 100, 100, 100, 101]
  | _ => []
def Sd1_0_btT_L9 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 2, 3, 3, 4, 5, 6, 8, 9, 9, 10, 11, 12, 12, 14, 14, 14, 14, 14, 15, 15]
  | _ => []
def Sd1_0_btT_L10 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_btT : Nat → Nat → List Nat
  | 3 => Sd1_0_btT_L3
  | 4 => Sd1_0_btT_L4
  | 5 => Sd1_0_btT_L5
  | 6 => Sd1_0_btT_L6
  | 7 => Sd1_0_btT_L7
  | 8 => Sd1_0_btT_L8
  | 9 => Sd1_0_btT_L9
  | 10 => Sd1_0_btT_L10
  | _ => fun _ => []
def Sd1_0_btAt (s b : Nat) : Nat := (Sd1_0_btT s (b / 64)).getD (b % 64) 0
def Sd1_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_0_htAt s) (Sd1_0_NN s) h1 4 (Sd1_0_btAt s (h1 % Sd1_0_BM s))
def Sd1_0_idx (s : Nat) (zs : List Nat) : Nat := Sd1_0_idxH s (hk 0 zs)
def Sd1_0_hdT_g0 : Nat → List (Nat × Nat)
  | 0 => [(554608644866, 0), (12, 0), (553910791, 0), (1667576677127, 0), (864115249925, 0), (1254371522511872, 0), (825473123076, 0), (310131294983, 0), (310399730439, 0), (554172934, 0), (1379557462789, 0), (2, 0), (843862530, 0), (1156727227136, 0), (1162363400, 0), (20, 0), (915671352064, 0), (262407, 0), (859547894532, 0), (76042754, 0), (554435080, 0), (540936, 0), (1, 0), (1078477314, 0), (1156693672707, 0), (790785, 0), (262410, 0), (928266846976, 0), (1152411292423, 0), (1129087495, 0), (310131557126, 0), (1740300878592, 0), (805847556, 0), (541086210, 0), (1376834055, 0), (262409, 0), (893649415, 0), (302514694, 0), (877150725, 0), (1254371522511879, 0), (1129366023, 0), (826823170, 0), (601849856772, 0), (57601, 0), (1207439983366, 0), (17, 0), (1254371522774022, 0), (864115249922, 0), (877154821, 0), (1254303143052291, 0), (11, 0), (806404612, 0), (822346247, 0), (302252551, 0), (893927939, 0), (1091342850, 0), (1254371271115782, 0), (877150722, 0), (1162084871, 0), (1688744493824, 0), (262400, 0), (864383959809, 0), (864367182593, 0), (524550, 0)]
  | 1 => [(819463, 0), (268509696, 0), (1162625542, 0), (16, 0), (1254371270853632, 0), (1152428069638, 0), (266498, 0), (540935, 0), (1184815097578496, 0), (786696, 0), (827101698, 0), (806126084, 0), (864383959810, 0), (864115249921, 0), (803078, 0), (5, 0), (1740284363526, 0), (872960517, 0), (1379524186882, 0), (1078743554, 0), (21, 0), (1207188062976, 0), (1156189520640, 0), (335602178, 0), (274919924480, 0), (10, 0), (3, 0), (1207188325126, 0), (20738, 0), (554435076, 0), (1129366016, 0), (1207725212419, 0), (1107837444, 0), (864367182597, 0), (9, 0), (540932, 0), (540931, 0), (1162609156, 0), (1380188672, 0), (915382227717, 0), (275230302976, 0), (6, 0), (1104617198339, 0), (545029, 0), (18, 0), (4, 0), (915432276737, 0), (545026, 0), (1376834054, 0), (1162641927, 0), (1162363396, 0), (1078739457, 0), (266497, 0), (1667575841536, 0), (893911558, 0), (1184815097857027, 0), (540933, 0), (928266846983, 0), (826823173, 0), (1379524186885, 0), (807170, 0), (1128530432, 0), (839385606, 0), (1740300878599, 0)]
  | 2 => [(19, 0), (1129366022, 0), (877138434, 0), (1207725495040, 0), (0, 0), (932562342659, 0), (23, 0), (1112031747, 0), (1078755841, 0), (76321285, 0), (864367182594, 0), (553910784, 0), (928267109126, 0), (889266691, 0), (1111753216, 0), (823563, 0), (1207775298310, 0), (1078477317, 0), (57602, 0), (1343279623, 0), (7, 0), (877154818, 0), (843317760, 0), (786692, 0), (843874817, 0), (915667436291, 0), (111937659648, 0), (830322250499, 0), (893649408, 0), (1654401811203, 0), (73984, 0), (1156508287744, 0), (843584001, 0), (1347191299, 0), (843600386, 0), (1128808962, 0), (20737, 0), (826819077, 0), (807169, 0), (24837, 0), (8450, 0), (928015450886, 0), (864383959813, 0), (915650380544, 0), (1381024256, 0), (839123456, 0), (1360056839, 0), (1124860420, 0), (826823169, 0), (73988, 0), (528641, 0), (587743748, 0), (1112281602, 0), (1095504386, 0), (807173, 0), (843846145, 0), (24, 0), (1102087, 0), (928015188736, 0), (540930, 0), (22, 0), (268493312, 0), (112831234816, 0), (864098456322, 0)]
  | 3 => [(1129366019, 0), (1156240130819, 0), (111937643264, 0), (76042753, 0), (805847560, 0), (567523672836, 0), (932277142272, 0), (1343279622, 0), (1162609160, 0), (810029573, 0), (1078727171, 0), (915365434113, 0), (915382227714, 0), (14, 0), (42000897, 0), (1207439721223, 0), (76321281, 0), (1129058819, 0), (877154817, 0), (839684613, 0), (864396514050, 0), (839647748, 0), (843600385, 0), (1392681685762, 0), (803079, 0), (1156739764995, 0), (1667845067523, 0), (528642, 0), (1380729344, 0), (567741809412, 0), (932562371331, 0), (268476928, 0), (24833, 0), (1207775544064, 0), (24834, 0), (1685024936707, 0), (823554, 0), (41218, 0), (1207708156672, 0), (274919908096, 0), (25223685, 0), (1097990, 0), (8, 0), (42000896, 0), (76304897, 0), (1347469827, 0), (528645, 0), (1162641923, 0), (302252544, 0), (57607, 0), (42017283, 0), (92815875, 0), (57605, 0), (810603011, 0), (839401987, 0), (1162609152, 0), (1102080, 0), (1095238145, 0), (1360056838, 0), (822346240, 0), (1162363395, 0), (558383618, 0), (76304898, 0), (541590017, 0)]
  | 4 => [(839684609, 0), (810029570, 0), (1125175808, 0), (1095533058, 0), (8453, 0), (93065731, 0), (567556514563, 0), (1162613251, 0), (1065220, 0), (1107558912, 0), (42000898, 0), (1156470817539, 0), (25223682, 0), (823557, 0), (76321282, 0), (1078739458, 0), (8449, 0), (1079038467, 0), (889487878, 0), (1112293890, 0), (819456, 0), (93377024, 0), (823552, 0), (1085696, 0), (553705987, 0), (1156470539008, 0), (843874818, 0), (819462, 0), (25207298, 0), (1102083, 0), (1740586091264, 0), (57604, 0), (76075521, 0), (803074, 0), (8446466, 0), (88621571, 0), (1684755989251, 0), (24839, 0), (1102086, 0), (577794, 0), (1091342849, 0), (1162117638, 0), (877134337, 0), (843874816, 0), (810041859, 0), (73991, 0), (295174, 0), (76042757, 0), (1162084864, 0), (553722371, 0), (73990, 0), (620814848, 0), (24832, 0), (1128808963, 0), (57606, 0), (8430082, 0), (8430081, 0), (8462851, 0), (76026370, 0), (1095533057, 0), (93360640, 0), (558383617, 0), (839684610, 0), (1129091584, 0)]
  | 5 => [(1095500289, 0), (553656835, 0), (57603, 0), (915432030977, 0), (1162641920, 0), (790786, 0), (608977410, 0), (545025, 0), (76288517, 0), (352395782, 0), (1078755842, 0), (819458, 0), (843846146, 0), (1097988, 0), (76026373, 0), (42017280, 0), (58794499, 0), (8446467, 0), (1091310082, 0), (1125175811, 0), (877150723, 0), (92537344, 0), (25207297, 0), (876872193, 0), (604037634, 0), (8413698, 0), (1157685763, 0), (822608390, 0), (8446465, 0), (877150721, 0), (8446464, 0), (93094400, 0), (25207299, 0), (25207301, 0), (1108087298, 0), (93327875, 0), (843874821, 0), (73987, 0), (620831232, 0), (1097991, 0), (823553, 0), (786689, 0), (24836, 0), (843600389, 0), (558383621, 0), (790787, 0), (42000901, 0), (540929, 0), (67166721, 0), (13, 0), (8452, 0), (790789, 0), (41217, 0), (8451, 0), (1081606, 0), (554193410, 0), (1078477315, 0), (1207724933888, 0), (604242433, 0), (541889026, 0), (41216, 0), (8413697, 0), (877138433, 0), (1065223, 0)]
  | 6 => [(1393562115, 0), (843584002, 0), (608977413, 0), (76075522, 0), (76288513, 0), (93377027, 0), (554193409, 0), (274936701696, 0), (335602177, 0), (1074565633, 0), (274971284224, 0), (41223, 0), (537399809, 0), (1740586369795, 0), (1376834048, 0), (262401, 0), (1162646016, 0), (41220, 0), (893927936, 0), (1112293893, 0), (42000899, 0), (843862533, 0), (1162363392, 0), (41221, 0), (57600, 0), (1078739461, 0), (894435840, 0), (76075525, 0), (1129353728, 0), (8413701, 0), (541889025, 0), (554729988, 0), (620831239, 0), (1124336128, 0), (554222084, 0), (25223681, 0), (933115462400, 0), (1052931, 0), (894452224, 0), (111937626880, 0), (889733632, 0), (1078755845, 0), (803073, 0), (58794496, 0), (1112592896, 0), (1397756419, 0), (92815872, 0), (8446469, 0), (25207296, 0), (843862529, 0), (93098496, 0), (894468608, 0), (8462848, 0), (524546, 0), (577793, 0), (335585793, 0), (608961026, 0), (75760129, 0), (604037633, 0), (889266688, 0), (1081603, 0), (856323, 0), (603996673, 0), (819459, 0)]
  | 7 => [(41219, 0), (1161880064, 0), (856320, 0), (786688, 0), (8448, 0), (15, 0), (577797, 0), (524545, 0), (24838, 0), (786690, 0), (819457, 0), (819460, 0), (876651009, 0), (1048836, 0), (76022273, 0), (1081604, 0), (877134338, 0), (335585794, 0), (352395776, 0), (335602181, 0), (25223680, 0), (76038657, 0), (876651010, 0), (1097984, 0), (75514369, 0), (803072, 0), (608977409, 0), (894435843, 0), (8413696, 0), (1081600, 0), (1343279616, 0), (823555, 0), (1360056832, 0), (1091342853, 0), (872456706, 0), (1065216, 0), (819461, 0), (803075, 0), (620831235, 0), (540928, 0), (76038658, 0), (1065219, 0), (1376834051, 0), (1085699, 0), (1162625536, 0), (1162609155, 0), (620814851, 0), (1124614659, 0), (872456705, 0), (1360056835, 0), (93078016, 0), (894452227, 0), (876651013, 0), (24835, 0), (803077, 0), (1097987, 0), (67150337, 0), (25240067, 0), (608190977, 0), (1162625539, 0), (25240064, 0), (876626433, 0), (894468611, 0), (1065222, 0)]
  | _ => []
def Sd1_0_hdT_g1 : Nat → List (Nat × Nat)
  | 0 => [(352379392, 0), (25223683, 0), (93094403, 0), (1343279619, 0), (608961025, 0), (608436737, 0), (604037637, 0), (16641, 0), (786691, 0), (1048832, 0), (1048835, 0)]
  | _ => []
def Sd1_0_hdT (c : Nat) : List (Nat × Nat) :=
  match c / 8 with
  | 0 => Sd1_0_hdT_g0 (c % 8)
  | 1 => Sd1_0_hdT_g1 (c % 8)
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 3 => 7
  | 4 => 69
  | 5 => 294
  | 6 => 850
  | 7 => 1440
  | 8 => 256
  | 9 => 7
  | _ => 1
def Sd1_0_cpT_L3 : Nat → List Nat
  | 0 => [2679258152961, 8243576700934, 16052507901961, 4231918780418, 14354851627016, 7166254776323, 22247159758858, 7350159409156, 8194790064133, 8611423846407, 865893744640, 28629080342537]
  | _ => []
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [459190501385, 400464019482, 1484482543622, 2210466299917, 3623407452244, 1277707878459, 1676683444292, 1692441772094, 946327060529, 1671072579586, 615450148899, 1353701589053, 943642902576, 1651130040348, 3372072239122, 920555421731, 1699588669446, 2211217604684, 65840873483, 249866420242, 491480612895, 753583980586, 1985369931777, 3327108775956, 2031022047282, 372799701015, 1508173938723, 2407359709204, 258680160276, 609975205922, 780403998763, 361355345921, 736407977986, 194494726161, 380317925400, 649113698326, 1312895074364, 3298272739348, 3512713543700, 36978425857, 1145020481547, 2311039483982, 656489512998, 908447907866, 998070157362, 1033022603316, 151001694221, 702386077737, 1456111943745, 1903820931144, 588580651009, 694001991681, 831057690669, 51623297025, 1228023070740, 1735074643977, 1753181388870, 3716382654549, 604122513441, 906860232751, 962093580301, 1221458919482, 1540947247170, 1857149403187]
  | 1 => [376279007252, 2190644740171, 503035265025, 639283626021, 2212386701313, 205938294785, 3799968514049, 831355486254, 2120037564442, 1571032465475, 2131720732692, 68798578700, 957566484493, 1393684906047, 1842455642113, 464948625436, 1373568368648, 1735545585733, 2230903242816, 1341476700180, 2399874711631, 2902576005138, 2334872305705, 3353689456721, 1072073408565, 1156826202126, 157022421006, 485090525214, 658012307495, 1117136683009, 1450169598016, 399112929281, 1369884983358, 4072792260695, 361637412886, 1783664934983, 3119346090033, 391391281177, 483299491869, 3382038036562, 2108255698983, 2242031779917, 1910135193673, 2056568569930, 3538466373715, 3879450640470, 346342948885, 869074665473, 2755219161125, 1205709373496, 368568172546, 885003386908, 945603280898, 947668516899, 250811121683, 1184509394999, 638792302628, 695609196584, 806359924780, 3728348938260, 2669569048639, 3646023204899, 460520554523, 517812322313]
  | 2 => [2419435175959, 157999104015, 176662249488, 1016954945587, 1206363947065, 3034657783888, 601474465824, 1115466563638]
  | _ => []
def Sd1_0_cpT_L5_g0 : Nat → List Nat
  | 0 => [32635289708, 410840924161, 569464389705, 381606363193, 48265691250, 266350297184, 544404013091, 2672951387, 132832166032, 70243188793, 212763082753, 587984928819, 713320628244, 682547150946, 34248130561, 132824760321, 136284012691, 164845715613, 35177365602, 455991558145, 461680672897, 86500704258, 161413071003, 343769808928, 468511883475, 481519534137, 552680357910, 889799049323, 933920571437, 182402744477, 359511949511, 617725493468, 35892428910, 72767242302, 394613358623, 396562858019, 424478834714, 115347488894, 205062209545, 701787209789, 164893163678, 2593849434, 316179808276, 324438393022, 377722241224, 763385872405, 505793282049, 556623593567, 61135781996, 116016087061, 52655947839, 556224348258, 639704891540, 680348418174, 525129875546, 73483157627, 182374760612, 449468760273, 669254942746, 114235211883, 293529976885, 104409792650, 214836707329, 433556422766]
  | 1 => [81034936340, 85261549703, 181051261091, 3450863708, 4044685406, 467555254290, 43301273712, 55008755801, 343668687045, 529239375873, 257035403443, 477406036087, 238241579105, 141537116280, 73659515004, 234342908055, 482664054879, 586977312985, 205097271319, 308801044667, 414833115265, 605003448420, 8678604801, 92808806536, 711362609377, 736291455069, 33738588161, 162628894876, 74664902783, 469075099663, 512512491598, 306474647738, 422040371201, 432035791013, 241331404813, 99236708363, 112742563860, 549393334364, 4748279903, 265587130458, 698695090197, 769884618980, 69000167546, 155584561281, 709796495450, 763015266432, 762078298339, 24080220261, 39082393710, 284692905985, 523811094623, 567148347454, 52440662131, 195939926185, 81852301425, 143004467349, 255162449944, 41705996349, 290250424345, 506777043158, 405212102710, 377273188397, 106503143475, 167949893692]
  | 2 => [487812694037, 159788499098, 297329164420, 472205230091, 26408976488, 513229651989, 582553436311, 132311744657, 159803637780, 196268327050, 766219911191, 115759513667, 205436878872, 219259011247, 264324775970, 955859402787, 331950587905, 3201957903, 693780414465, 903786528863, 187844460642, 249508724826, 239967928498, 397450281021, 575267012643, 887298326600, 190069932197, 396242452518, 252286664799, 18604949527, 79843360902, 493759103033, 9967501409, 166528942137, 379439284425, 118200533130, 143391195286, 296732000441, 173219643393, 200590688319, 209807016106, 714789093453, 65851228279, 445732487241, 664681971911, 191853428903, 198279626753, 266879107253, 331180671052, 393766895716, 196854808663, 220002123826, 521074573352, 534655402188, 283267366934, 334723219650, 719702786274, 698079313987, 780719947838, 252115484785, 653114736716, 182634872922, 563629260813, 522348134615]
  | 3 => [705576632543, 847173058595, 28085780561, 170118807711, 266926489635, 31702450272, 152348065945, 186260455496, 337915740200, 387072917633, 79749054521, 714318610467, 689333665903, 264277524660, 662342336734, 34536685569, 348471296112, 434587959330, 277997092899, 328582168767, 637861560512, 298613997593, 3528851549, 179206750369, 216196710574, 35010314349, 267254825018, 787675807973, 382202544137, 402663145473, 113731043339, 591519809599, 280223875110, 332998312129, 477959880724, 148803223575, 149474246721, 215992172717, 329511928000, 402359779329, 460186452022, 9515499609, 13423804436, 81534386211, 182185754787, 824412340244, 131072983184, 493784727570, 196495802385, 503113646228, 510779457589, 113375576206, 182156984363, 443664105680, 97467170953, 313740754975, 823939563555, 250867679247, 502390063125, 334001864716, 849600512068, 78075265156, 198607962194, 366200684636]
  | 4 => [611537059882, 346244186172, 214845751406, 425742237899, 769298858034, 110828781625, 321731035173, 37781831702, 399191441419, 65407746069, 203206033534, 257141702755, 735220531351, 438991978703, 561631068161, 569464324167, 632327635057, 709475238112, 15069741155, 118145744996, 343766663169, 456116535392, 67041362040, 235026710539, 451133636668, 324408967357, 504938496076, 654257029177, 195518726168, 321017741500, 344910659782, 107769168011, 221794205872, 898810052628, 38948307055, 302588952641, 540222423171, 623999975497, 352098123839, 264985772033, 565148057724, 627289554964, 56092983413, 66414116927, 76134809728, 176810492017, 328201732163, 427201986617, 67262087179, 491195007040, 594720980993, 16288514070, 190714609830, 286487806136, 29486153834, 414560616486, 505666863261, 765408182418, 71422050349, 741368659988, 536868683914, 443324104767, 278863675575, 611428204762]
  | 5 => [717068369980, 387313565776, 508507324494, 681899130904, 10348462147, 81209786440, 130720661615, 270245167183, 672433176597, 76854263937, 177009655956, 227803660308, 397686145158, 429665616077, 370704449649, 630582214679, 335737782467, 109988282462, 668457107550, 78872576133, 578611118102, 467270828160, 675061694514, 129016004643, 176967712866, 359119454332, 463856468057, 835971383353, 67086581813, 111033581709, 576344031282, 274192597059, 17478189069, 299371200623, 460324339788, 687051702292, 19461963876, 34299510797, 93157982308, 904093499540, 380140191784, 159756058758, 191444811821, 88006000641, 161430044694, 74252746877, 236557762581, 412914942076, 31387418641, 113533124642, 611649585371, 358828146760, 2449539161, 184140103753, 485225988097, 643746431139, 322575138911, 438910648526, 188651405372, 375649468488, 392247640215, 572453355538, 140726435885, 132669112372]
  | 6 => [43273355275, 94922670143, 146796707900, 121748258909, 166814023697, 291450323096, 692495122492, 25900679271, 132352573586, 311501783075, 641024852125, 752629317727, 37927977033, 110010040370, 481181302996, 711892140122, 64155746305, 213547679915, 482700951593, 222994759857, 539420983471, 54791962650, 310537355396, 496433758226, 787987955732, 376719081491, 178289967264, 56888918039, 93183017065, 378565886025, 154455769108, 367660957769, 476390359095, 107327455256, 372776370178, 400152461364, 494716780757, 539782545479, 74307469438, 43896143873, 166514065486, 349297573955, 179228573858, 377562202136, 148842676281, 832930775217, 211177177149, 44056248433, 339776045080, 228601430073, 432634200114, 830977409108, 222720491587, 43960827971, 52804124788, 214385950892, 246665969684, 283654226027, 669572857880, 416447463599, 198063030327, 596935704649, 29580132375, 6965887072]
  | 7 => [637649223681, 847921610982, 25332547641, 284767223907, 337077207057, 727780163609, 38556073985, 74186096701, 120374493210, 385032913098, 10349903970, 71771619448, 800519290954, 235069767681, 51034652674, 108081315980, 223126421530, 72261435449, 292506501187, 321545044115, 560299311320, 85739241534, 145202282647, 148855193752, 101750669352, 573144432658, 543638814721, 469182578845, 659595788446, 136282112067, 180945027134, 138121904276, 381450125313, 710045728839, 100112269357, 411524595713, 29183770659, 438349529111, 950568943634, 355480698929, 365444136971, 305788223583, 328984821802, 487037730964, 694317809684, 720634380290, 126174429210, 299120263279, 428711739596, 265681502234, 515310616599, 822571302913, 77247938690, 32076333163, 516501209259, 541300359320, 621125894240, 24385486950, 188955033620, 195627712680, 336687923396, 448292388899, 491382767695, 117783920783]
  | _ => []
def Sd1_0_cpT_L5_g1 : Nat → List Nat
  | 0 => [328782512223, 122912768001, 462997684274, 631776411712, 333255278665, 481365852304, 464120315905, 128803143770, 181630533770, 58938359817, 60106932250, 67398729849, 262185091073, 286703616021, 440599576641, 32045858838, 293285658656, 872212201516, 272525295767, 317754966038, 375100276756, 715107926061, 91519123567, 580528898161, 187515273269, 325788631051, 612169416769, 35439116312, 77527187587, 107049320560, 111534014577, 639221301274, 787000918111, 873124462632, 72761475167, 117717139473, 560955588681, 837088837633, 319839076378, 518782844929, 474677336, 795254063124, 21847408661, 233177153634, 523304042529, 152485036116, 261210243152, 283657830473, 453283807442, 58734477430, 26781614185, 94013292573, 110833369089, 278216310966, 666254180427, 83022970881, 113207607381, 129804992580, 367543517347, 379468906514, 70806143033, 15079768085, 294006489122, 497170317334]
  | 1 => [656100491485, 302844805172, 901644366, 139745886297, 490205216825, 758819520585, 816454041731, 113357029442, 127869452348, 253669933123]
  | _ => []
def Sd1_0_cpT_L5 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L5_g0 (c % 8)
  | 1 => Sd1_0_cpT_L5_g1 (c % 8)
  | _ => []
def Sd1_0_cpT_L6_g0 : Nat → List Nat
  | 0 => [17625579800, 241780981783, 42599448782, 24479006840, 155362852937, 31058559286, 9264038147, 132563927274, 149155152151, 17598316566, 21528772851, 65033011434, 267112284249, 49550393355, 60055158913, 104463138827, 84968013884, 249071468648, 210526994757, 59464613955, 136284930216, 12752191509, 68649615465, 8762097690, 49928536382, 58300105022, 102285312317, 130647457865, 216611815474, 22511616291, 27529117864, 53190656345, 176930816266, 66404942037, 27245281404, 237848363276, 75988992089, 292650353007, 81990254797, 174269858036, 60161917018, 150526492771, 176998187106, 186665992548, 31946702905, 82698305841, 101887836347, 181358493891, 2041381017, 211805339712, 129744044128, 246230941786, 3160932596, 120535449724, 170894295085, 238440874186, 128492241298, 203738906850, 107620728843, 140033655166, 10856366097, 79144943638, 170702995510, 236451856385]
  | 1 => [11526668436, 36379558209, 100520558656, 5990711545, 15841231122, 293281136868, 10103881813, 88698650770, 52108394769, 118368960905, 195177545879, 17155817724, 91408564600, 104329052182, 51829145700, 137450291515, 176985342209, 187430732106, 448332002, 232973664497, 39070859534, 134770917725, 158476730441, 275844628912, 59667382350, 141048217869, 143205138712, 103732609081, 59575631915, 181633155162, 72229519545, 17714708625, 55584751723, 59036205404, 24569643276, 223431753739, 11542134848, 31787712641, 69517901914, 235741970638, 49829707928, 97716797823, 309333786796, 29013967152, 83078152218, 164751736968, 18710003997, 149205483749, 66490138772, 104449179853, 190803411017, 88537956451, 48739713306, 127167430861, 10024845333, 181001650230, 104188346597, 60256551036, 112188915805, 24042209575, 175800254524, 13582991631, 16121659641, 78718173345]
  | 2 => [114832310295, 199143325716, 272222519457, 304239476771, 76951519418, 278177185835, 21410742283, 119682171276, 123648082245, 71035257019, 85076476188, 92218392639, 107899977913, 127297257493, 134236405817, 25306595565, 28596175081, 33759297842, 58450313455, 129526071441, 307109560363, 171928846507, 120089149463, 18478465091, 73496985866, 186959265891, 67820781579, 110160773446, 28048228423, 48996352065, 178684821755, 254569283585, 53559885980, 21364736064, 54750544177, 148388118747, 301403275581, 42580508818, 54076899556, 111768633653, 150886547608, 172817645700, 265774759947, 2253848812, 205833699476, 49904091466, 80290316289, 101932466561, 10638721090, 157042409707, 23698604183, 84707115333, 86777659491, 16304701686, 32314884398, 34821767414, 156995354801, 201488924673, 104839250172, 122895073679, 17161126166, 79969910806, 5206573306, 118978248881]
  | 3 => [266271981599, 2379612398, 2351628309, 127104188603, 109503185085, 298020766076, 194030469231, 204399902939, 276489633849, 11023089686, 23204069378, 25964773463, 43810095338, 156384690586, 13138723045, 33607975016, 48546447511, 106433085827, 126307926253, 169674145901, 175717548254, 192844202093, 229463752813, 159723487253, 141883277458, 198405193905, 15270674556, 149927231489, 17823236378, 87968514059, 105096609918, 287457607914, 202257203220, 142656405597, 178029133911, 145946181730, 80407888202, 129704329256, 164368285785, 129538654432, 144794714394, 214600712350, 124392046871, 155548647833, 248051859457, 273316708539, 119608115595, 146449039511, 148252066061, 166818087010, 5466161371, 27801223257, 39523123529, 56340709527, 100546707631, 32185516347, 56680513845, 144474308630, 55773233448, 191453724729, 256655818753, 110506410029, 23865393382, 51836485633]
  | 4 => [55146381473, 176150806875, 66821423224, 76202836057, 246237954280, 253380460773, 60354461934, 205185876224, 222387634533, 53554577600, 23876993067, 124580462603, 5392564318, 150059680052, 141336248689, 28667674832, 30990270575, 93927309540, 228014751895, 196122312715, 4887347449, 16432562249, 30618812632, 64883982619, 7579893782, 240646619498, 96472399967, 219657207904, 285256974436, 45848199504, 142433976625, 266761601211, 486736103, 12595036428, 119535632665, 58123288587, 38376046917, 132431544321, 166926942490, 199452066101, 70505988186, 512688289, 18522833124, 22264217855, 55927308513, 26697793682, 204333252902, 249109676033, 287020679190, 159890997378, 274136170701, 306744787297, 19733741855, 152778506392, 166957744289, 198974701635, 246969663766, 84383826292, 96495206500, 28971630649, 39786185034, 88501780855, 141330415882, 142847967602]
  | 5 => [27725988066, 89520931171, 166953353372, 207583903936, 182596468991, 39364395107, 120615338243, 246183362959, 283498643520, 516161682, 31359172732, 27222802733, 111103311970, 96649281557, 236252954646, 16963403887, 110598553971, 183816487167, 154168328324, 169323135210, 11678580809, 98078818415, 111386493041, 92308766820, 206066745476, 37696045165, 6503858243, 7501840441, 27940421633, 135145193493, 182340812895, 55250518105, 65231454430, 190745411605, 215168712915, 221513580783, 7619739904, 14927265979, 34443297086, 68170088809, 189524803585, 222015586514, 63263670293, 123343077547, 22978560125, 30686445625, 115037896860, 140163481751, 71210238189, 288835174687, 38404554825, 30264656181, 49721507992, 41499689213, 85626126673, 238891106367, 216971739147, 268414091695, 20348665946, 56937742669, 170648142120, 201590702153, 211254771982, 98036416751]
  | 6 => [282952269922, 70180012311, 70452773228, 265979691140, 271659630805, 19740295456, 86279586166, 130911240493, 53008793943, 184735825921, 282627014946, 61589159957, 37701550216, 84340768920, 111457075462, 167090978817, 236251512988, 241386324046, 309960835412, 2331312365, 13626900481, 29582032985, 85781905743, 117363507353, 25098780796, 37868601519, 78456946710, 248084758774, 35219832905, 38858916145, 191560089965, 165400412386, 6333530365, 44798640462, 19127271703, 46654554451, 233240330496, 57109643358, 185636880628, 8965521473, 85423751397, 108827639959, 198432719077, 3111911666, 277350252797, 14527955188, 119402922019, 70991872205, 98982428828, 10439164166, 159416058022, 6533873773, 28116844799, 66258731187, 142071955815, 228763042116, 109360119951, 231238074519, 116089618822, 118404219274, 6011289852, 275102957569, 78370898287, 33254474010]
  | 7 => [175680323843, 175278522390, 50810912892, 67122954278, 94086431099, 98780315942, 138215686145, 65284735215, 105730015337, 119856431482, 164936417334, 246143713687, 94187290659, 112141533533, 171906039833, 13454737678, 154960527709, 14213120151, 141963493399, 233938616341, 3676963055, 40210334027, 58012795231, 17776246995, 68882268277, 183676043546, 246867296352, 61843832905, 115303448754, 154098466951, 65840414850, 10575478936, 101854150894, 1323040831, 30673403982, 293198037211, 192197034108, 262336151710, 180986707979, 143328608429, 239790587905, 138680402088, 91227226270, 156179169566, 2390753388, 80466542593, 136226603113, 166678626377, 190821236960, 62251991051, 91597308015, 2055340178, 31720210487, 35459694635, 48903553156, 256068878672, 7440761086, 221618045354, 266861281459, 209583472791, 56284479597, 73656238445, 11344609544, 50945458281]
  | _ => []
def Sd1_0_cpT_L6_g1 : Nat → List Nat
  | 0 => [143601303586, 167036583993, 219123089634, 34673328383, 152543559933, 85578154236, 133976948757, 138477568090, 5436735634, 26890207392, 69803049323, 182356279362, 202099458070, 117658550459, 240894738532, 68858282038, 70237683810, 95422972285, 168031420548, 196911104085, 17694130457, 113134403647, 10012655725, 99806216285, 28741009554, 78033780758, 90891419933, 138906108187, 11587420379, 124716974344, 161254408604, 149013463078, 8377597992, 13294436585, 124456534038, 237577306260, 250118471779, 251675279361, 262578634806, 30806507631, 99465429086, 160714915972, 259044671675, 80566353921, 28088533190, 202099458086, 31136088375, 67246948363, 87927226441, 166515441920, 225665352010, 82014830874, 117575909496, 42835181802, 99257286907, 282484736209, 30553407545, 245678473362, 916193426, 75924701336, 15956246803, 42802806838, 138225123349, 142819983606]
  | 1 => [323481567651, 190193467449, 44809715883, 173324173366, 289858781362, 8328904855, 70466863115, 261124129043, 59141128316, 61146595682, 165776326678, 53031993688, 11336876295, 53094515005, 207925281024, 108632211550, 31047417955, 67575152772, 250238730241, 26251624748, 70162317417, 112795320607, 229700272260, 285678370940, 3543924964, 12237013229, 73941057782, 92305621258, 227338354873, 25629425796, 263758741690, 272023617656, 296462254324, 16804348180, 22272082033, 148651114765, 31954895162, 40690778113, 61996138553, 109020774492, 33988542465, 59952529513, 60512862334, 31464292374, 24430313483, 43809702034, 58188300309, 61423026405, 114085724265, 1589182612, 26621444153, 82138628419, 89360629965, 96052445484, 204011143397, 222366925227, 61428400150, 159619088653, 42940498238, 65719107902, 169207464082, 295452213357, 147413991445, 59671642166]
  | 2 => [305415258236, 7610040331, 37890097174, 40523792716, 124343287917, 197202018543, 235975737521, 128134414693, 6258163946, 71721484526, 208655941860, 118590603543, 90537328884, 131567059064, 147071434795, 298572513440, 76977799246, 124908011531, 278008365248, 196711219215, 285589110805, 49318396245, 1127284970, 2855010455, 38058262850, 84857979253, 187489649058, 106649288793, 256920453155, 20056572120, 53776023776, 79547793777, 160603504680, 90881065096, 277385576625, 68331635050, 105195176195, 135710179580, 161353367651, 22635479188, 27193180181, 50115379419, 113400545428, 229714297061, 261349507313, 170532012373, 200916402311, 6293553260, 97702314135, 105103491327, 188641247554, 202071146726, 12652314735, 56242733308, 100836180041, 151793762547, 197777817711, 42929291426, 151044161943, 9530310657, 154866090223, 205132267574, 207578268020, 109118030075]
  | 3 => [110487928897, 157176758345, 196658593967, 18657116200, 73802383671, 95145361788, 22992126077, 50902663277, 59637039228, 84618903822, 154810384569, 107200839784, 11878072321, 139559895061, 191805391067, 4141350929, 77985546555, 45358514327, 76087951371, 243550257248, 136789754260, 227615834202, 28310110344, 166071828789, 34565062694, 50213814420, 69941526627, 228625023087, 70212386940, 32441827610, 83660112018, 12164005909, 157765402714, 22459842595, 123893973013, 150527869156, 206022443309, 46375501878, 173037060428, 29954670899, 34899820749, 67271721050, 89732153572, 92312502381, 129919418514, 60592619585, 195263463844, 211016089748, 3554869494, 77015875736, 131764060217, 215187456052, 124463677551, 169084191045, 170994761917, 319577325692, 12894404668, 4414898324, 26006913323, 65275953284, 37275435017, 169365209178, 217364955334, 220432171214]
  | 4 => [17535402263, 55475110093, 254729650431, 85934538863, 194779938967, 218198638758, 258686910588, 134938647, 56445501742, 94432460958, 181128069485, 62349508965, 295311769696, 24472453416, 215442653206, 23892197399, 110111883275, 162025177236, 168628388149, 293483905059, 37278187625, 211103973440, 280561385716, 147368575361, 74568433851, 10067050756, 116856717545, 118718791933, 41246326971, 229034623220, 91846082711, 3061776513, 44983320665, 204177539224, 1529741547, 18826789150, 203435016377, 3720216824, 172194594827, 28716171265, 95575539847, 154939294104, 168922906980, 110753480747, 142657519673, 161479524353, 45778403373, 86617489627, 178574917902, 72602615932, 17307402271, 195924853026, 10502078509, 18759876609, 101028921345, 73590964225, 154837778657, 166095683606, 191020531863, 218805633449, 29898637618, 3138781427, 60706783322, 75368431946]
  | 5 => [112740991074, 46124826962, 32800637033, 72716714210, 109874053137, 167303118996, 33710997552, 80120447054, 62696325191, 169581478181, 188092514455, 79875604706, 164775002147, 5778374907, 6484066403, 22274572322, 127062311191, 8251244643, 38216270147, 143189672164, 83891388516, 42509729901, 67079372890, 138291773750, 105750724795, 141655539823, 18553110623, 2559049749, 102116622621, 170129752177, 171260313972, 254134845712, 14802551056, 37001887755, 55292067951, 155942519148, 21792882978, 76660604985, 248932466723, 84583841793, 106642604183, 113717412121, 121053643112, 216349868362, 15464333585, 58362036522, 13082820708, 52338163734, 60080914583, 206293041212, 216373723268, 163660693679, 107594056010, 27781300372, 64057180292, 15689777257, 47554101484, 208862445716, 1930166345, 7037452434, 31214403716, 162130231473, 162423177462, 159733252194]
  | 6 => [183520592215, 139450253499, 69545230633, 237386072272, 9916842213, 79839887518, 120107106456, 93111320633, 145136943357, 104176025858, 236573491629, 80740745586, 151073914901, 182717513822, 21535195287, 46434091262, 62457446551, 149680029807, 12956598541, 244113408268, 84470136957, 124815147288, 205327106430, 107059216772, 252195176576, 63316557935, 99840098305, 54242312214, 143192686615, 51864666175, 54896623868, 67544285413, 123942273294, 197092114853, 58615070824, 65541767188, 169735684431, 24011407511, 66530377773, 252866265347, 202484678938, 143236005987, 976224320, 132378722436, 14773977240, 48614605140, 252444475629, 120829640998, 94462017728, 143505555457, 25659637849, 138929307965, 11419058441, 27004829828, 129667367079, 103901626596, 143469248778, 68724916548, 11391074470, 40928411670, 62976884825, 210045370391, 22832087061, 31176720395]
  | 7 => [57446695236, 100686626905, 176658317641, 25432031530, 68344872998, 123131724031, 204335612326, 16004022383, 89397264529, 136392868114, 39078199317, 95823069551, 18106482775, 157719396353, 170557178271, 91909521785, 241301061768, 26652049636, 53932523779, 144264724491, 189263184118, 34054996285, 44096159970, 75124572469, 45795508241, 55339319401, 68414669048, 36331716759, 149542994149, 169189638292, 48170664084, 134935281933, 39008403529, 181360525561, 125332619470, 238877278279, 32554090530, 38219219085, 168874869150, 32158908540, 58014564605, 79278375064, 120398217613, 182784557096, 11128668270, 66751824170, 5452202082, 73265971426, 86578823523, 161888403554, 20063977473, 34081538223, 107599626332, 225203060747, 300891570254, 59063009514, 159367626802, 112581935345, 140395610182, 46703509824, 89663865004, 188206743553, 261906694302, 1005650153]
  | _ => []
def Sd1_0_cpT_L6_g2 : Nat → List Nat
  | 0 => [114460786825, 127815385199, 244107378689, 84735689064, 51324452875, 90797768862, 55504601336, 157606871057, 74918396013, 171385421835, 192934379521, 45962428753, 58617299043, 103134134420, 112090087813, 93060268072, 238419443782, 187523530753, 29473374513, 178024218857, 269764657497, 141479182460, 211407798531, 257383465059, 130174025826, 198361284629, 101340938392, 123008253977, 206643003690, 231727693914, 8868921370, 97739538816, 140201623553, 238661861806, 22623354901, 36076126446, 73862349019, 57158402294, 112431136813, 139506745512, 1733558362, 216736399549, 23501275311, 107721129995, 144543973561, 215427055721, 256813367428, 30750933160, 26075267135, 30187323700, 38496698694, 78701134192, 131690659892, 55599104347, 135418019964, 191370690669, 198285066391, 60475965792, 106671243314, 128179503505, 173521174864, 35361063110, 131122266340, 226215264291]
  | 1 => [64456753247, 118237430152, 77246038286, 140907643285, 161056424328, 197481922936, 34565980479, 102286688586, 164507877712, 175255519528, 284970254396, 40102527158, 218074513704, 298223206648, 135883587756, 173924810753, 38897844552, 100637344025, 219111358831, 20897988776, 81111941209, 207899459761, 11834294500, 201615278366, 63466307890, 2470641903, 78485979308, 83526549875, 177905533001, 67664150565, 168935686388, 276885471471, 12658212885, 75055824919, 208326820086, 19596836885, 55050961142, 60930457732, 91616641129, 4114219019, 105715793940, 105776546031, 266744955210, 110316224534, 127115788512, 201732456653, 240517906646, 20781138209, 82568020267, 12381847819, 49782718484, 39089996004, 85728231548, 124009840738, 173132480599, 4090560523, 24880480278, 52841349462, 27500216497, 230150570039, 2353332372, 52190773400, 86892413252, 104606924924]
  | 2 => [202265657442, 123469889558, 145147428954, 45765034305, 124257108143, 5727060043, 117156806961, 189899735227, 3560570930, 35469197632, 140507545856, 12284199064, 106950164600, 129375600965, 244587626671, 25518473289, 27451523374, 57904988510, 15507521641, 81046208523, 92984705175, 142432272633, 64037585255, 94045733242, 103519420525, 139560222743, 21434073348, 31137268024, 43763171513, 277090598969, 153833767008, 196732322020, 181824324001, 171679350916, 183661232305, 113758699822, 21378957499, 16979263714, 60811378916, 122773569791, 149097021846, 15663332, 223325257989, 17221812335, 56959238159, 69363761411, 158332551324, 133154668614, 230191988753, 2214854802, 122612941101, 8154579139, 17223385327, 45586710863, 182593061056, 318514397293, 107149983855, 140021858377, 31359238457, 50548768866, 53125906762, 83512131605, 187364016252, 306794135778]
  | 3 => [67577708862, 171454562491, 2577793265, 289142538673, 35536699470, 79450276073, 200535703790, 229887443033, 108061065261, 155882225665, 232844820534, 229694767350, 243326189673, 14794162362, 46684766523, 62487593194, 141579911319, 265923395812, 122771996838, 125145776195, 140234391663, 174564507957, 202009936064, 203118149728, 221605658816, 22815572260, 62264639790, 125999841680, 131904373137, 19260768408, 27584626799, 50977964180, 62173610340, 86300622938, 30692606098, 212832092182, 252760490108, 580649192, 291969040405, 91838414972, 108987547966, 149894332521, 18528534576, 116742488349, 274324193281, 14870642708, 42713350373, 245448966295, 106093543659, 138634461206, 144404643930, 18212716604, 47725609238, 35161505881, 41007776013, 91866071377, 139745558606, 73831809148, 74340040855, 281620512879, 323753869313, 253648306458, 215944659368, 48654582069]
  | 4 => [92387803321, 273315725739, 9741009016, 152644943965, 195543499047, 58827473228, 202086744065, 17252090135, 27845394731, 132082106686, 181146288380, 197681611172, 72629289194, 24961483049, 65210089789, 68088561699, 88395612249, 138318774368, 91199439077, 61087482209, 130840658293, 197301764117, 257712980357, 78143684675, 132362469779, 133205262347, 103187611825, 31225086129, 141947371696, 128815988928, 144715546674, 196052451464, 128161153059, 200611594297, 105073148028, 130055012622, 34183119094, 175098560787, 181161426945, 202971086959, 29502668857, 14639890443, 32378388534, 145655791683, 85796520222, 112767205663, 124237971555, 130281373849, 245811970091, 114287312917, 228763435058, 202673881089, 241390190907, 107308450011, 202300915766, 48769204466, 140679446715, 83298549952, 181029765318, 117497135338, 8365211905, 168129331289, 9807265950, 107798724890]
  | 5 => [118932111449, 229365973090, 80575594518, 187246903318, 10894508190, 71433519309, 91809120376, 115428163807, 123905048828, 43177869463, 234153574524, 142010417212, 149857042788, 16754475237, 18354405659, 38306644292, 113682219132, 152733614318, 2127101974, 18698535196, 52560068766, 173274038273, 306318803316, 209034412097, 239412117683, 17466720367, 176951459933, 105896149232, 116760052103, 175687205119, 71918354453, 190743969891, 5004656866, 17044930721, 215645224961, 229341069574, 88983470144, 15392440409, 81948770371, 136338014517, 160819839387, 60200517862, 123412021359, 172187713687, 240328376499, 263707361302, 97721581569, 102845710722, 141245087763, 11810570506, 152020123693, 18507694267, 30931091588, 62343217280, 138411508042, 99073917133, 124429992182, 36659790052, 55866228834, 62112006499, 209957355943, 74152280065, 86510272740, 156189589547]
  | 6 => [271696003281, 162389688416, 224011026709, 231906869420, 297121284336, 16996892771, 196712792423, 220033712237, 43429068811, 12538019861, 172451299345, 150068396266, 171794628719, 119929765987, 146878431383, 165313380374, 11096948847, 78236745833, 76486869358, 44848513354, 75820564772, 78060126449, 201656500225, 52847640804, 55648125276, 115562119319, 172915032169, 53687353443, 81946542359, 93443719211, 138380312795, 9059827953, 49863590039, 129327497306, 149150761186, 196423319563, 97244545381, 202642292737, 270470611245, 4674814180, 43929436439, 88263950347, 151186833595, 178767790232, 106881679458, 64471302372, 27664515073, 54482436442, 106113204429, 216696422772, 293740675204, 99361685805, 262813253807, 1398931550, 135496859973, 224680935804, 127490719922, 85158264978, 131474653282, 136939176026, 16428695609, 77092225046, 112153460774, 176225649056]
  | 7 => [162093727823, 251729150084, 17796563057, 161822736508, 233669591468, 268992249946, 272443113473, 7872512043, 45042434235, 58799161610, 130212888671, 20459749610, 69480546400, 136109424734, 183915053099, 31572361457, 54930178200, 75352244324, 167524893085, 216749310139, 55245471745, 94727307357, 15617163372, 104008515732, 41147105613, 45489455202, 49518673921, 153950552436, 47014740092, 84394246355, 53564932351, 7280197884, 39923679407, 30495866915, 75109564438, 118502064488, 274715508791, 25016598573, 25249317010, 207254847587, 225484276023, 23080402981, 186428555451, 316416065970, 272101671146, 8714453250, 15825043482, 190971773100, 2556494064, 49790255354, 89738510653, 297806528794, 96239878165, 267967922226, 19052495092, 84747681959, 12967149793, 257650000077, 290545860845, 36794597681, 50331844646, 76070584589, 263982350521, 309722284125]
  | _ => []
def Sd1_0_cpT_L6_g3 : Nat → List Nat
  | 0 => [145087267203, 1218379875, 220633759892, 28019917103, 49443766327, 163166552350, 188672114797, 189771022347, 262562054571, 4812964032, 124604973282, 159306154207, 25718554906, 83688357909, 85284028675, 268195921931, 48346628127, 122044219413, 222076272848, 257584202033, 295874462018, 3669229815, 85756149989, 291435642925, 115156320490, 259926131050, 86475276593, 185047187516, 95146737965, 74534092822, 38684787015, 88637177941, 94672847090, 260703977718, 125972185110, 238462894359, 266622206131, 40707424462, 63542591846, 66421194865, 127346868235, 204844761489, 73467822091, 97301430552, 27195867420, 125836329168, 215713448162, 8230600891, 120560681358, 138762780722, 150907322664, 286536368383, 22830907685, 159860850953, 211455246564, 45239435371, 140911640965, 153938100245, 4581425153, 74707828862, 176767959277, 323930095617, 53022687253, 84309508439]
  | 1 => [126642094252, 28695461910, 307779010785, 237531037697, 208776396854, 105149693953, 167533478040, 112851025951, 199993589989, 7487095039, 135550533643, 250381402337, 11614748902, 35624321088, 131243114553, 9134342290, 155179680148, 189599776864, 12285378610, 48601432232, 95967117385, 116117667841, 46024622302, 80487252081, 106864836643, 182161572155, 57490800922, 114583535689, 165634244740, 87546658967, 91390673166, 211696288092, 96760562046, 223763890274, 27810201746, 23571792166, 202879860860, 28220063745, 60293972252, 104053407853, 121695698999, 77951795557, 125158096992, 56457953629, 111185035337, 129657995330, 155484815546, 308114686239, 61327802698, 195074261411, 269866434788, 17012949269, 85316927714, 151183556697, 184248696833, 223730532565, 5635178591, 29981016239, 33119993980, 124478030129, 173104693259, 178521899009, 83019497526, 128956498071]
  | 2 => [13983744132, 67425927528, 10162471173, 43343085679, 35803299913, 244452819129, 251679932803, 262172508568, 99274260481, 121724207396, 232622456858, 32408797500, 41058893972, 118576644161, 226394898505, 21928345870, 186410270871, 35040133244, 55789683010, 255581094230, 3483697397, 53903097878, 130571305197, 264996913250, 308777124138, 30488527130, 184984863000, 43195826334, 52228063253, 108492882173, 226939109657, 21018574886, 170380230971, 190711464351, 215687954758]
  | _ => []
def Sd1_0_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L6_g0 (c % 8)
  | 1 => Sd1_0_cpT_L6_g1 (c % 8)
  | 2 => Sd1_0_cpT_L6_g2 (c % 8)
  | 3 => Sd1_0_cpT_L6_g3 (c % 8)
  | _ => []
def Sd1_0_cpT_L7_g0 : Nat → List Nat
  | 0 => [8504541553, 69591040248, 70367379555, 71880999140, 8533508330, 9169862802, 22633972072, 51029410026, 54711746658, 125269966946, 129144848706, 132221435926, 1182269669, 91221197048, 124567027941, 121211191751, 292356118, 1076559977, 27420262532, 82679234789, 131046637802, 45102137836, 53504377316, 109600440596, 138343743935, 9020703080, 137400549522, 59632648698, 7353335966, 10300686692, 107306287408, 28768075881, 90469761046, 158107959618, 8890613880, 23796056333, 20365049956, 129739653480, 134724911373, 67460726930, 82852511973, 40945058021, 86232596626, 13485539350, 97184907512, 100125704468, 17866424788, 65550156279, 60708749759, 59436498987, 106019553562, 109662306532, 20753613005, 8967749910, 3761504621, 66876080237, 72005321064, 15724118244, 99063300331, 16032792630, 14089912554, 15439691826, 89133482269, 99991289955]
  | 1 => [100545790129, 95811076196, 2089812073, 147938410620, 42398908701, 60229812392, 96413090026, 136800960731, 25501171817, 74065313938, 94308335901, 49086267565, 10129834349, 172101075213, 19491717594, 46897758209, 31887655140, 80445964590, 8675262821, 172723798250, 45359038704, 82347753550, 23532339358, 103839367300, 129673789878, 29230825580, 42560716948, 47260827899, 177165828383, 37368431035, 40065892710, 54073819504, 8222539819, 39327563787, 64098599156, 11335696819, 51527024739, 90906820706, 75024236813, 117906604132, 20392837346, 2083586157, 29852696820, 65799127371, 17057710101, 29218439472, 60957720587, 84146061410, 101075910845, 57027002545, 126654087266, 81770446891, 169761767446, 36009541927, 58321469734, 137378464197, 106669605253, 116629111115, 125650796875, 23234543864, 70680313867, 153954943100, 13317177666, 51008111077]
  | 2 => [59025064394, 82447106330, 3008102641, 54183657927, 59544830181, 82976243723, 53487665569, 4384489761, 18603114585, 36172202333, 37796053226, 84878032907, 10687873091, 24638259441, 66880012517, 73436037266, 21391671386, 38929564122, 58844905737, 46411219286, 132236247172, 44997345291, 2795831530, 15970599001, 22021800277, 53822554533, 56920637627, 62095622608, 94173397480, 60851749112, 124909519221, 13189841360, 124447293846, 134443958613, 39701577860, 78550794388, 79467708574, 172927287442, 2332557752, 82481905815, 41953788174, 39379468367, 22217818384, 117584691701, 127524471027, 8831303906, 24691802360, 40383676664, 76696846347, 34467741761, 75849072808, 118015983973, 176963453176, 55748657524, 108424724631, 47013560799, 79117615554, 89432129908, 103583318089, 162090058013, 22872850660, 18184404993, 40250245271, 48663953554]
  | 3 => [109927465204, 112300130678, 2359099403, 26917274058, 35408838776, 37799985386, 60689809586, 93132816836, 106233856100, 59414020205, 99840360758, 116670660970, 42371121396, 44503007417, 48423829876, 93755539864, 78404190610, 15431238077, 107214012506, 41393848478, 91386413120, 14473232709, 103000441009, 103636795538, 165759287751, 177201807594, 48429400175, 162639249637, 4305518744, 6356992099, 76768608345, 6787039331, 176245047447, 125613310451, 127403622887, 172122702327, 170128179429, 50295603351, 70059556975, 2444558353, 70541377896, 134146818519, 57388630162, 58202456397, 68112154888, 100189929473, 9542697404, 2258633112, 5581439298, 22408528018, 109991100642, 53407514688, 155110277568, 97649164557, 129726939458, 86223945822, 90308018452, 130492858473, 21770862700, 114830410017, 4604625074, 7163281419, 54812999909, 63839273270]
  | 4 => [133424742411, 49026170991, 70190170232, 184547016948, 8425701610, 19118096484, 96916668562, 156672065741, 70812893418, 130658402612, 4003201148, 27166769284, 23210099055, 28769976605, 95872090260, 54739009764, 85949415653, 122040483905, 10746397131, 47488172343, 56441045400, 5904990332, 25871516005, 57857081578, 64771326360, 71795212797, 461177061, 26117341427, 151002677298, 18194694615, 21578383838, 81615781913, 114295308660, 13733134379, 33095614563, 38604505335, 64078020834, 70682280287, 2596405357, 54445932655, 166638125365, 25584992445, 147512819812, 21081161826, 70066503904, 11855593691, 27244233178, 28448391396, 36887527435, 34383331700, 38351536362, 54877290585, 72845361618, 74290954265, 93581344866, 111215444173, 168532246674, 68661215735, 95775424689, 83982942573, 86011150358, 50078548196, 52233437241, 5577113758]
  | 5 => [10647240794, 41682534509, 57904595448, 100742136264, 105613099373, 31417106920, 134142623755, 3758490045, 13915259252, 54088696197, 69985173547, 115153567834, 27602255922, 67261825170, 117999272094, 23711711460, 105298460954, 97480998923, 63636373547, 22585081867, 91615330548, 102689472555, 127388418276, 39173161194, 113940562374, 11899634072, 14863565051, 99434561684, 18265080230, 24938283286, 44095569963, 49080828148, 61467590843, 116154630155, 124319629556, 167909327076, 18184339633, 26473791845, 28876734564, 1823801492, 58983055547, 132157866006, 3123970299, 31108432059, 43467341970, 94611308555, 13241810955, 73971138788, 100313399524, 129582563624, 13282508968, 15534063762, 19070582873, 131563127069, 8644198499, 33170980907, 65182761195, 125847535793, 45496598705, 63982797172, 31023432002, 85785510245, 18273599523, 97694973963]
  | 6 => [2836463988, 67568468304, 61951115373, 78366965761, 26916553112, 69049516178, 1735786673, 5806883264, 93741580653, 100201136642, 4587913372, 55568302314, 169410893, 15115812875, 18030199253, 30256464049, 35350118808, 27653702117, 83599622311, 177993875545, 58816266683, 165212389836, 5246025957, 11022827879, 23360831932, 63013257541, 84222345217, 54599352363, 75347001568, 164859871682, 159893225493, 3487891899, 64711295245, 165100388596, 73668690148, 152528814185, 9783935433, 25417547836, 32652984679, 68758077674, 128531824683, 27811578072, 50631082356, 101142102027, 8165130345, 1584267286, 18433311190, 38989267216, 67195371709, 86354166120, 148971061605, 106329932004, 43884544011, 60952543243, 68644897175, 155714257005, 9672655205, 32076333428, 150872850499, 182576546172, 182843146600, 5343609268, 10348003556, 41888710807]
  | 7 => [63362892086, 100848566523, 135866941725, 34015150246, 154292060449, 183928029418, 11659248076, 38015533418, 82540691888, 65348108781, 126483562605, 55645307046, 38638256305, 8015839636, 71981728198, 143140847976, 42065002958, 43640553623, 89320259889, 122413908018, 23720821058, 80927981890, 93990551663, 32077643885, 75977064557, 39697908084, 44994265468, 77982335205, 121825985027, 29171515811, 35921265047, 59176124907, 74877042914, 76822282488, 136913617048, 42058056006, 1711538409, 53707800727, 30037574112, 50330665069, 105547759783, 17341808925, 20542456114, 26832601212, 87216488775, 90566754710, 106170482689, 41719496932, 119071309835, 20568277226, 15067644287, 66752348258, 117210874298, 145436508394, 33283571802, 63298338962, 44298338605, 40223965418, 80614260845, 50127765793, 63387402590, 37557108984, 65200128146, 75634901349]
  | _ => []
def Sd1_0_cpT_L7_g1 : Nat → List Nat
  | 0 => [100289413121, 2120679652, 81777131707, 11416109366, 59947942122, 100932125044, 59187265764, 70662422823, 91319369886, 120338448741, 51349684443, 51538624920, 109068484813, 7211975016, 27539144813, 122562281794, 174380679268, 136694595871, 1257570402, 29292953751, 55521313223, 62389289025, 73501245455, 175860416957, 10737680792, 53236728032, 61188735100, 73446850561, 53509358006, 188059484366, 63960317953, 81698685157, 17985044481, 46917419415, 8800632983, 12364218466, 48196485575, 62002299028, 128879231153, 187309359215, 48819208213, 57792659499, 73126510964, 108183093477, 194052554753, 12057968751, 79861514751, 111598895203, 162879897806, 109366804938, 41280405770, 52680131013, 33019265253, 33688125551, 68441669959, 108411158762, 10347413876, 100912988628, 48153297165, 61934928101, 37063295085, 123195555862, 598212795, 63248269402]
  | 1 => [127861129266, 140733710436, 3030909204, 12583502286, 24170201448, 7341408277, 16082272704, 25694437465, 103635615864, 2500001979, 34506342606, 5411111234, 26317160677, 71027982513, 75527160130, 45800358248, 121640649076, 160674546024, 165208523031, 33765982313, 60052340983, 18566939059, 62731321592, 80933617893, 100863181095, 110000996498, 113415618832, 47947317249, 50927108456, 108782289073, 4723966199, 36801741151, 37283233891, 36743610826, 89488228407, 10001776713, 128749011354, 68060119217, 50775916773, 58373701675, 58760691880, 54615015719, 84948746398, 4460707890, 17325097358, 58373767626, 80994042161, 122092519797, 140527992833, 18279432564, 53532361159, 110982791314, 56880070667, 79447523556, 80003858475, 39473906119, 42771087485, 106578903198, 117933343178, 54704865647, 113091936711, 172455821584, 103327269176, 267649074]
  | 2 => [10940383554, 81072095556, 173078544613, 7121404264, 58126237925, 103657963810, 110954479725, 139563499978, 168263614610, 20503855126, 49555243176, 72670904498, 134722093511, 1973879117, 89483837878, 10660086036, 33664532588, 37241749864, 44571557993, 87370236349, 96090259684, 149066285099, 10123411864, 50177966309, 63220023525, 100915413400, 144690250186, 45232750860, 56897503331, 60329230703, 7423721473, 32767475981, 145097359403, 122545570200, 10356850977, 63649808406, 106699948381, 15731523761, 16971858149, 44592988203, 82483019865, 112542613662, 121134121138, 5227086272, 17100046435, 66997190706, 68221796591, 3391553819, 143557198279, 18896781597, 48641868148, 66223145204, 70364954984, 79316123659, 55182295312, 128865927575, 93330538590, 52516028505, 87363026987, 117767012374, 16087122328, 61972939160, 112165323160, 169167159544]
  | 3 => [47843246528, 36299473042, 37717279092, 174087930178, 100154867821, 23273210084, 54648111476, 75598069979, 116441415975, 180831125505, 25373114477, 78249525482, 25905397994, 8304918982, 12537692532, 22439068086, 15048114285, 17809670368, 33049870783, 47245361298, 76118884624, 128622854504, 10206707801, 34180039028, 40832663563, 5416747019, 87619207494, 144797597805, 20418724317, 22172270962, 120924405912, 140354584865, 1618804761, 31788827093, 90529988775, 168340881878, 33675608164, 115035210189, 54895575191, 20698562692, 65011122274, 108031967711, 112393060353, 134576472114, 17349017931, 71175241817, 80845144538, 14173405335, 46866628917, 86518530405, 119136256109, 170101834085, 710082603, 25779503587, 59244019864, 2398486832, 27810398480, 71809434017, 73679175986, 38592250014, 60390179196, 89173786876, 92173697253, 147737805028]
  | 4 => [10574954954, 14218953026, 26234126562, 31501517094, 50222858597, 53073674398, 139640045802, 3220176939, 162158477410, 11551113501, 44158091565, 176283124001, 8389132397, 71495254106, 55771136100, 68562059307, 92005990454, 3856793709, 51066962010, 78474379493, 112451977217, 176978853997, 60599566743, 156469231767, 33181270301, 140629770735, 42941743352, 90192216308, 119900274936, 38107808152, 79900639594, 87161766061, 25457459608, 80523362481, 23228186729, 50444238947, 1458372706, 85591654422, 108831637681, 112339583031, 12808355998, 4322623665, 33953415658, 75221631085, 34031796452, 51121816000, 62070325357, 74346987671, 97839612055, 69493260661, 125842489563, 119851778196, 55741382814, 74360160528, 84521386171, 134704005349, 69565874420, 14645330028, 59974615371, 106084958219, 1384120561, 9286975790, 13563724004, 24027660610]
  | 5 => [38230556818, 49221271661, 73476407572, 16770924653, 93738434659, 40755462349, 119912989079, 33228193940, 133721096421, 185360646253, 11188764750, 62612177206, 62791156034, 101996363836, 109876281433, 59860713773, 144849764801, 147960430670, 4789043646, 62774051189, 9009430984, 61294772458, 81611653477, 48580133272, 63116869956, 65529774180, 158475223140, 4377346312, 102714114277, 55449223669, 135830634546, 12724207987, 89396674669, 191187976458, 24403116399, 71178059927, 96920404233, 64930644237, 37424070890, 111026831511, 44824461546, 94109761847, 31382503707, 122213826571, 64123175021, 8889827353, 132189127029, 19555090661, 54046097637, 66454618113, 83679903970, 128957022209, 26609189224, 58686963946, 122968670340, 40014774707, 67058008386, 85892071514, 102906986517, 128250741005, 134766002569, 99694019008, 114419040388, 136746566122]
  | 6 => [95790497970, 126198022516, 24862982429, 41152610548, 38315163670, 63477842374, 90710737245, 56511562085, 136049197188, 125533290586, 62820974964, 619184563, 9086501010, 75574280397, 133830803481, 28619636860, 81695146208, 91278148034, 113924571304, 94868472218, 37248368817, 80925622381, 181995831601, 30716657815, 69387485195, 92974809536, 31729320068, 73644835263, 127848153177, 81860624530, 107451121893, 113629135117, 145706910018, 43806097554, 14824505629, 65778745570, 120372330760, 152450105578, 167565983745, 24405671937, 33313390869, 46726643802, 65436254354, 85540339992, 12942966989, 59187134475, 136988131781, 160314687510, 31148867761, 41841263087, 110800601395, 120239161567, 92197683660, 143954739496, 19193069928, 75086561323, 6449856962, 18811715730, 69549162561, 39069417618, 180411564237, 35997745393, 52907671642, 40392196220]
  | 7 => [41141141603, 50700878165, 129663304087, 12877168788, 191617826925, 21531918456, 65490452585, 162389885376, 27433370048, 62022352941, 150516662605, 88026513741, 18198495704, 38261293290, 112592749006, 129089143012, 21847474629, 72823079036, 116181827860, 6589382884, 46318617039, 99962912879, 167696859563, 3826581733, 9945874656, 49139286388, 78220427774, 115671105682, 4467065096, 106706108417, 78805598268, 99699261859, 101864702063, 121593069933, 19149685018, 111199715736, 63079317750, 70769443223, 73493446884, 128336265217, 6194987166, 63174934674, 123494858753, 19215614181, 70045991060, 126374904042, 132829872369, 137651880165, 138625024151, 3582591205, 16166813874, 26948993483, 102856065133, 6878396867, 77308821861, 40845770981, 91676147860, 155095465985, 22525247969, 38748422469, 68985749884, 74963025931, 158717444107, 167188889601]
  | _ => []
def Sd1_0_cpT_L7_g2 : Nat → List Nat
  | 0 => [31353471348, 56311742615, 42978770987, 69427659037, 40577270254, 59721252962, 92292645090, 77739721064, 89026396306, 148721172842, 97766932853, 145791254715, 149343895729, 11506810989, 31303598314, 54377578829, 124052898074, 101711872043, 107672305831, 180826472775, 73628123560, 82190205039, 87054287296, 150208315550, 175481028754, 90442105333, 113666031864, 54909993282, 79509979364, 160571523301, 33909506333, 91064828226, 93400596714, 116753170583, 151224648037, 174648131906, 5256380788, 64769818892, 98900902012, 25232146661, 25531515038, 1612316859, 36542939446, 112694985026, 30458118552, 109046988801, 4087349537, 25291391348, 23584702475, 53995962545, 177386750052, 115044778190, 155761705194, 182616391701, 17756192835, 39703019697, 54769156418, 101050679544, 113904386282, 18206687275, 99663609955, 149505048685, 12626034846, 13266256173]
  | 1 => [21006909572, 26807894475, 135007633433, 92179988638, 183314743401, 16882598117, 34256191646, 40376008930, 69065506967, 101211898061, 136814854501, 12508266772, 50002329725, 151846912228, 160079348072, 35682844804, 129355350303, 19914424796, 53296759142, 12312183013, 14881063070, 146595512680, 158590107757, 43885855179, 91842871556, 99233759383, 541851958, 84722712933, 170495050101, 2035417528, 80415686875, 159606440170, 168802058509, 17354654104, 78080377154, 7515472106, 30435115237, 133966266616, 15956050291, 32574668948, 42465558966, 79578595329, 94671667428, 55667851362, 78152990818, 122877444612, 12741574882, 74544971922, 80057270379, 152844566539, 168247755109, 18568904811, 100371661198, 48136061250, 163792945474, 22508536288, 55732273298, 74112172439, 19191627777, 107736334791, 21588476261, 48386933107, 64283869687, 110969225665]
  | 2 => [178125996354, 143765471649, 55492149560, 118805626979, 106123559256, 93131112596, 100561780830, 13958185186, 24772018285, 175445966849, 49263542362, 20685521261, 187137786033, 69009670642, 70693028162, 159200706786, 6084821349, 24289018189, 45697663335, 51165331903, 86157951298, 9512878373, 42315678061, 150948085986, 29541138851, 41972072700, 87037575598, 56116183375, 67327820135, 75929551221, 85234287096, 110454440296, 42001039642, 62486413528, 1023279194, 6571622845, 54428959178, 112245211236, 127965528360, 16920346996, 66792259970, 117800894732, 14185005413, 81591205889, 19944243639, 25398214884, 38358548774, 39527907371, 51651150279, 116753695158, 38387515626, 107499421739, 62286528740, 109248663, 20334903442, 27481473253, 61158064171, 27084325165, 37262065775, 47437054181, 2209284537, 124490678597, 9846325359, 66284814379]
  | 3 => [685375860, 111565668580, 28879290612, 93839228985, 48714481965, 8475902191, 13010075737, 35633365160, 37563728356, 83710050723, 100661919902, 119054598372, 34156642552, 161383580122, 4536008705, 78598242404, 148041629718, 170535813482, 42244571508, 92763128268, 149875458420, 58128793665, 23321379147, 154135756889, 86406922469, 39502021046, 25223168331, 167144259693, 20924923905, 58002702708, 121238847722, 32361676909, 47909699736, 52599455787, 101562450370, 45706379735, 188011970669, 108985713072, 183493329042, 79632859508, 9578348839, 5367464184, 74095460541, 150317826098, 154675904717, 47946793232, 105973743725, 181983707370, 44950094274, 1605435664, 5347475863, 133816320427, 9636020225, 4432855327, 4794613771, 8984395881, 17773035826, 34254487909, 36200448099, 70684836239, 85722660907, 94314168331, 99855761741, 75029807512]
  | 4 => [7743471676, 5976883621, 15712518545, 36738105694, 57250283618, 44701843565, 115944325131, 24157421949, 4287496338, 57207357451, 114104467787, 129392771357, 6929973338, 36885037290, 15505293402, 49468866649, 15311175778, 128480837643, 19637665899, 60569223392, 86103031966, 40730820717, 66775548326, 99130606039, 3439657317, 66187821369, 89603047843, 106779640170, 64876708248, 116535722256, 56642502904, 107733188759, 14684913893, 51634438395, 107402363057, 143980560427, 73616195736, 91632369997, 117523022052, 16265183332, 19193528793, 145811898393, 39227883892, 114781388987, 162630992194, 19626066098, 58862993913, 70348112196, 41693872404, 39729496308, 60858040727, 164239245444, 47525069172, 107359633872, 139437408744, 71164297501, 55056793767, 160095142039, 18136170966, 60270379237, 62224335153, 30386552964, 74358587414, 76339151127]
  | 5 => [22365667350, 114756288760, 7815889276, 23548985531, 36005478865, 37634703732, 67827073496, 130626814310, 31082938425, 154131890628, 28021948574, 47376892191, 65109557696, 149684463, 18266914974, 152930025698, 154754613656, 59264860482, 46859223346, 14878376296, 69045256600, 11772297281, 33901248920, 62353834236, 21851996280, 26908819813, 28496560301, 8051687467, 13215334772, 30050419069, 813039767, 29191503992, 85158592784, 96388579570, 97760903335, 158229987371, 44885672165, 58299449502, 30731468982, 115323568239, 142471987556, 70207340692, 137957540069, 147451543737, 14314176957, 17172332952, 52805107755, 16121790589, 31354191873, 90326303047, 95588581487, 25417351416, 68907368808, 38802489752, 66202828946, 74435264555, 43492245515, 111956459847, 25952780313, 39425606107, 14811201812, 49389502610, 54890528877, 18203017238]
  | 6 => [66061402397, 132854448362, 167591084258, 50424512788, 55600545970, 39490879639, 174324711874, 17696031069, 89269010754, 115574767774, 155624996907, 172825051247, 78494302209, 158059659396, 33307623713, 72505950588, 73652895970, 26579435668, 28921430162, 35290611713, 129448280207, 160751747115, 50633900198, 115050152068, 109050659176, 85029879940, 102942834927, 109884932513, 188958900333, 22401319011, 66681241694, 108872663217, 84677754930, 33161543779, 38252446044, 165146984700, 4921688121, 16361980052, 149138178441, 35445670116, 9550430416, 20508246285, 34165031146, 955711845, 15356723222, 109781123301, 22008889468, 43949490187, 103890813156, 8930459996, 27481866427, 172022431787, 2520186989, 40983265546, 96369180777, 109636223076, 22585868645, 37617992088, 68380524816, 37072732517, 143506997683, 16112353457, 32086294852, 68603740288]
  | 7 => [84614447194, 90029752466, 59248148888, 42213638322, 55139500327, 74518560828, 1331560470, 131094020151, 465043641, 37303222273, 43938349428, 2045641029, 16178872741, 31109611629, 82896486498, 24773394531, 35261448359, 138216276375, 25191317884, 65568506263, 106107699434, 174241415402, 30033117278, 27008827616, 48365437366, 78534475885, 145577410788, 31582650550, 44806701354, 117486256500, 18741068136, 25921585298, 31630622961, 5337776354, 16293036266, 46455521369, 27931050142, 60078358539, 142650638794, 426836340, 33410515090, 53260779761, 54105669731, 135197753453, 60814524572, 97906590053, 17910857739, 78406221961, 87870931009, 59818967400, 64904691940, 82367152129, 12512461094, 24112922770, 53427241431, 37240504767, 38003605738, 57626984600, 89369739492, 157200220269, 79194947956, 137110552909, 14195949948, 16788095266]
  | _ => []
def Sd1_0_cpT_L7_g3 : Nat → List Nat
  | 0 => [28186181643, 48476258661, 170755948866, 24284692657, 26913931275, 31639535988, 109786693909, 23837737442, 100996743211, 21848588512, 33451737199, 35634217415, 109897318762, 156691267889, 166647562525, 180158201988, 55838834797, 16986538093, 37329699088, 110520041649, 90163642661, 29590618550, 97215381733, 11354308834, 20672282858, 57209585831, 105748562149, 25721241698, 29350101221, 41341288547, 53612511612, 88851153042, 3101688034, 19379847193, 46963359890, 8007713040, 92855075103, 40891318720, 135285571818, 145643274647, 66695135356, 79543402603, 121375752549, 184268554618, 64194281583, 107602903438, 123001307638, 152386470257, 165585420738, 32638697845, 114523439333, 5076943133, 90026606635, 88325292156, 122392084837, 104006484427, 90649329905, 131238265199, 7861633123, 12555780107, 66799468916, 32816431126, 36467573060, 37489475771]
  | 1 => [38309265642, 17225941169, 45534216369, 191193219480, 40089616660, 77162086689, 22482518387, 5853675521, 17051877707, 30715412926, 63347425615, 70895534308, 69016551832, 138272309346, 105555100128, 122523942913, 136244888031, 145164599307, 27892908518, 7755464725, 129023738014, 150552641806, 94867685522, 29112205470, 80305324392, 100432543978, 7535067586, 123388362898, 36975739109, 41590259737, 78389510421, 107751145596, 49544953961, 34651308219, 80184672365, 122063224941, 157756293309, 2102919535, 14458028188, 33302446306, 64244875544, 69939757550, 127552192658, 39479738740, 61587325250, 84663009358, 58805256645, 24082252044, 29594550379, 46742110477, 60867936484, 116313555100, 111800156533, 34816196633, 62839456192, 90471989687, 130508063203, 112803250296, 32154911092, 61805756438, 64748847282, 98008170664, 4736614669, 27949203477]
  | 2 => [114823397377, 5359337473, 39869874405, 50908954928, 64176914614, 173083394225, 126419140856, 49694245308, 96987119725, 99496886273, 114796658820, 48825106564, 54950822184, 65360035905, 167204618386, 825753709, 50559516994, 57351405940, 108477743541, 125026959588, 3794796976, 52075233499, 89373933837, 136433828104, 172040126596, 11940593784, 27084783845, 57649004778, 99352183156, 131770155107, 2122711288, 70749126885, 78981562740, 126928748772, 127331139991, 13641121871, 52212793578, 78362968554, 47210365105, 57902760241, 136935440618, 12722438295, 15865610687, 77492322481, 84733460946, 1217069493, 20629291009, 23588831694, 130686058982, 62189601090, 97611808877, 27400798436, 43839062148, 160171295092, 5488181368, 64852066491, 10695344547, 15833759843, 44409946401, 28488237543, 40768111000, 12912754710, 134163333219, 165298045300]
  | 3 => [12270829569, 91758919909, 177234444648, 30390026713, 16041377817, 142000914880, 18603901115, 42646307042, 81459740697, 142123860237, 4237623307, 15944909122, 175586410497, 22242918680, 37707841537, 55831691351, 60065841655, 107524915655, 122767605868, 22023569887, 114511511786, 3756458260, 21908357480, 44124864984, 53986132202, 57115607051, 115884425488, 35872243936, 21929328749, 43004788779, 78745763851, 15152120060, 20032782379, 42358014390, 90315161972, 40755921042, 53716255026, 55235248296, 157978132996, 49753686125, 132111401069, 78425358658, 164247634292, 113647812619, 60575318038, 72549925232, 142837023175, 12707954731, 5010424255, 35033186742, 15719268416, 159179407647, 30387929197, 35655909745, 126923374738, 121840664587, 7472021911, 23980015617, 83268337810, 111434399978, 15246819448, 74610704673, 91909521781, 101428625780]
  | 4 => [129747517627, 8242135318, 41059418462, 134412304530, 30184112188, 45614301675, 6846939323, 10743775465, 61328588941, 65481605346, 96815808740, 28362539297, 139121328497, 37956813029, 42151248368, 94489280697, 25350045863, 55997891062, 139744051434, 62614995110, 6061425089, 38954074221, 55044932023, 16464740819, 17097425120, 92417228989, 116119437497, 66073002365, 75124441448, 8342995042, 58880360548, 146397003787, 112178954752, 50233540754, 20725170334, 86046474417, 29055451294, 60755476762, 93870948637, 45984448602, 106354769931, 78579433515, 138331488528, 46888911155, 90776076560, 151142924512, 26310607286, 30636900647, 94169989231, 97274101989, 137848226152, 27767406914, 81667096983, 131270443159, 161237565720, 111350710594, 29248454667, 42331734301, 81618665750, 20337197387, 60059549805, 100753539218, 22006858130, 44243681640]
  | 5 => [174651605101, 11337728124, 49397563714, 3698262059, 50878611467, 3192455610, 25184960989, 45526024416, 58352795933, 80012378155, 149641167076, 73722364302, 102572818433, 82250629131, 148407451772, 146969002421, 2908487770, 8721727943, 14399307885, 13101891906, 59283079314, 72000209054, 84152418315, 125922050370, 187397046459, 10969743361, 126650810737, 145188782349, 74482778551, 3294495150, 56787796196, 47298183335, 73141780847, 144668623082, 157312680344, 42360373746, 113640866123, 95292686445, 7779123243, 75788255526, 145372741917, 19744620939, 21397569537, 29466886479, 152115937613, 96309018858, 44344344643, 60126134520, 33584251181, 61759160621, 68441342061, 147435225131, 130113994910, 153132269802, 2336686308, 97553416411, 81756291257, 113258725565, 47538634774, 83389317421, 93198418242, 506921291, 30997676141, 100495524162]
  | 6 => [106920542437, 10814751127, 78859010409, 114828575042, 71149355108, 59165114602, 127934660837, 155627159792, 1586233752, 12982354149, 16448029138, 67097002093, 16921854057, 33245102352, 37264359518, 10529603693, 62835720440, 1230373186, 85609480551, 149564817409, 12447580468, 50984452418, 54726754482, 113302241295, 44269765014, 120664555928, 7507345656, 32159760535, 54194339947, 22860529986, 63013650727, 90660798528, 128903872950, 146698600677, 2371551295, 15121449108, 100595532002, 4497277176, 21757231333, 85673771068, 142294712728, 155442741655, 31479496769, 35833839706, 95441912095, 25242632624, 46272151883, 53625225460, 26127433876, 115334447402, 76465176587, 139373773111, 147347734762, 147082445173, 28195881069, 101533417649, 62564663803, 94642438466, 120614748388, 135222853778, 148183187762, 39382876306, 68264722853, 80948560156]
  | 7 => [81419108709, 140357402984, 172435177879, 49826037911, 180813169012, 46126071907, 163905929640, 34186133995, 41284665490, 76864290925, 114104795425, 140980125930, 173057900866, 8785428715, 389087589, 28780593371, 51133940081, 148258423192, 127103795320, 51756663018, 62449058072, 177735270546, 133210243277, 9500164476, 37037342829, 60294168676, 78469923242, 103185055970, 123078836596, 117043167257, 1479344357, 39621754902, 19726991636, 38149619810, 94932435170, 1870790754, 8421310507, 107861115057, 19253690712, 23109501157, 66404483559, 13335855213, 48898441581, 20113784932, 71767818417, 104601747457, 123234091280, 126200119394, 142293991652, 37741854780, 52432929099, 68306272729, 96681066642, 2706243761, 17681547586, 90623639642, 70528598381, 22015574262, 27671527860, 82961170661, 148321337582, 661913787, 4428530024, 16335438196]
  | _ => []
def Sd1_0_cpT_L7_g4 : Nat → List Nat
  | 0 => [36506304981, 39311704386, 171831001089, 84983087282, 150755475565, 10798039229, 45108101482, 89356239138, 148944060417, 39988035830, 15822749997, 110298202504, 128741539865, 129875509692, 85734588582, 45147684996, 121840926959, 42411360257, 36488216845, 40202797078, 2593062934, 79925870999, 3216506970, 42209312868, 84374520168, 38390005838, 43461836987, 109394985270, 19619447069, 12556894376, 50205032682, 74308059544, 128462553099, 80744546665, 111253848510, 75247321523, 145353867432, 64479625445, 94350672232, 5431689442, 38622069084, 38935986548, 151657906646, 44595282218, 65197113852, 90387447819, 105296298006, 35301163113, 44104941745, 106332553340, 108377800803, 139955863661, 176307175785, 12392464711, 68030038038, 70496551017, 92581920779, 4977131937, 34169422230, 122906935396, 177315381678, 84966441194, 47562621253, 80541057500]
  | 1 => [85924773931, 124808724726, 54305816675, 20627914939, 36385521995, 47561965590, 49464410437, 105172435223, 108541182399, 111925264792, 125949903306, 54129131822, 63704793386, 88271880213, 88779260091, 107912364486, 128051184077, 17955553370, 32344244333, 95607587101, 146498322804, 133555421425, 56030920782, 61587521579, 91457192344, 94701879522, 98801877352, 1148846440, 100782440733, 82005197167, 33922220141, 69711298940, 71751369196, 1394999734, 73946366181, 94101176478, 178575180136, 14521335907, 76475859053, 4453106057, 6942556347, 29074456587, 179197903082, 21913665634, 46255177848, 63997083794, 121393053974, 133955518768, 6774718524, 8244560244, 84531019922, 95576522993, 107572232281, 148636500474, 32747290996, 43374936522, 32004636966, 182627533085, 60134261129, 189029941456, 18609668139, 18196791740, 189370728781, 101780095420]
  | 2 => [85640020194, 13525713044, 26372145424, 77611270609, 81674109349, 11284840491, 49916019187, 83316638069, 42250862862, 63526076427, 108426035222, 13513785745, 56871289058, 103304266149, 13272612996, 76449448094, 104293662946, 157034283293, 20489765328, 52567540200, 63614484481, 3531276732, 29917642929, 25971589442, 4357030036, 5909643286, 138372055397, 121577406844, 28760997931, 35476799696, 116410679520, 18932236331, 42646307176, 66305458417, 137177792621, 145115250975, 5788991646, 25987186836, 58712195166, 85729346048, 121461539088, 63230378351, 9449570538, 50391154932, 66712371346, 142556528760, 25408438381, 64276463976, 87935615217, 14770307397, 48037036516, 3383820382, 27177582760, 45575241905, 10119741572, 10587406456, 108473352350, 36408393860, 66715124070, 147653328897, 31202148442, 52394197014, 163320168625, 20094320884]
  | 3 => [28257223111, 89493602460, 37352243645, 11287200203, 138359341078, 83627802625, 37928894683, 6823542895, 34165227676, 52361888050, 13188989391, 59888959716, 91661140237, 101152063717, 15940321412, 159431590260, 15173550081, 129197670509, 5705826533, 28453699695, 98634760639, 57492439130, 70167167075, 33816772902, 37570478212, 103208321211, 117788180775, 140384665746, 57374474571, 58171523479, 74785226981, 150827827351, 161590280246, 56457822354, 8191279389, 139146428584, 142286454930, 28283044066, 124838478117, 130025390504, 13289914812, 67269230682, 152729485684, 36110401808, 94308991368, 16701980849, 42810278122, 43929174245, 70001361317, 85562621953, 17941594360, 44061295044, 15237054573, 6845956465, 50672369685, 122685948009, 42758504594, 45830963429, 134356533338, 54120153395, 87599022384, 7468679402, 41174827284, 151386915045]
  | 4 => [9800122441, 135415071062, 30973886605, 132395106347, 53851979924, 73436692802, 41910796696, 80145023205, 101954421239, 71530315934, 72840053180, 109190447561, 122042777828, 53213200627, 100647370939, 36723425772, 141480427983, 14854980049, 36609261863, 63012077796, 43352457325, 16710500442, 26309558756, 30295654411, 38511051047, 107458527554, 113508221289, 111597257149, 122923450690, 125216227653, 28211347477, 28917563830, 87575232843, 14023327972, 73720201658, 81586880820, 8668905712, 23396876439, 124742205669, 41838248384, 70810665317, 118614392875, 33562493234, 13538885643, 47515172909, 105053421970, 10570694907, 47222620337, 76227477829, 106136535259, 41327067467, 35338715268, 59146174885, 12864258206, 44642730392, 78905803232, 106719215976, 6764822889, 54738420092, 5709299946, 50149654823, 58707542244, 100485628188, 867893477]
  | 5 => [33113374866, 61247324568, 66758115832, 8799584355, 102927564987, 109167640654, 4278714594, 58393887010, 112044212450, 115189481698, 25924468834, 38487851446, 415891682, 30764433581, 1468072375, 27351908593, 53922496884, 8174567672, 132647289349, 1838743954, 143465971940, 38708642247, 122283360424, 143434842542, 31342133605, 40540962925, 83406028924, 1591672905, 90482147371, 127895798168, 12285706701, 49527783652, 123172422097, 138224599206, 20031602932, 67433857250, 14494925069, 55633117248, 81545593140, 57975832685, 111241789572, 152470683979, 32982302949, 89242206395, 142575993350, 160799064573, 22826909707, 36089757968, 39262552316, 50596872600, 69977505969, 32192528873, 108300927100, 8641576971, 17079075092, 24728698891, 19549978714, 77568475245, 108793954481, 9963503949, 71735246994, 99494592978, 37507760485, 45170622922]
  | 6 => [66460123423, 75472306399, 151362928641, 151723311115, 28764930320, 56164483223, 101937709527, 129931083900, 16409624936, 48487399831, 64071336269, 73831154013, 91354693741, 947454232, 114056823010, 86627910090, 2428502027, 23399432271, 64410419562, 164998873234, 91448082661, 105804202210, 28034007498, 92931096619, 141574013206, 108258066916, 112686203169, 120891703629, 18698076292, 38468518065, 103416660088, 4194042223, 64365855042, 93553819825, 48881598573, 70259114411, 93947429108, 40523071753, 17109418442, 109785972913, 164700291560, 37192335547, 81886577123, 99102097409, 4046192788, 41800630594, 192158433550, 157569515748, 452198726, 91831992555, 111423586580, 2743402823, 68472733795, 73268396280, 86005907467, 7451705573, 15684141428, 19109970045, 75483840670, 49900814658, 71678099900, 110634271160, 14194901169, 24373559534]
  | 7 => [97623540119, 126660247862, 9353494757, 59695694053, 75243716980, 29081862466, 33306181860, 97113997613, 143215231348, 8474722482, 23290249421, 38471139738, 75371381137, 388890852, 35825057793, 135550337332, 30983651329, 96873873780, 175936897045, 41719627963, 66378465281, 73829974125, 4857790632, 26036076792, 95959253450, 102000623988, 658505969, 1149894834, 29123215818, 74956276072, 76641075320, 97013793125, 107034051029, 136004960482, 174415872372, 84208517278, 110980956337, 131414294797, 1772617729, 30137123259, 96314130543, 119425859926, 34394800295, 13952680362, 112288989185, 84809810199, 64833388702, 27374387267, 94246273366, 151910613226, 11138302120, 59293958155, 84742045794, 56285462900, 83865633002, 3361013918, 9013887076, 54139027457, 128446693733, 26805272882, 81558896868, 126562206022, 19600310747, 56822006168]
  | _ => []
def Sd1_0_cpT_L7_g5 : Nat → List Nat
  | 0 => [108490260708, 121945325802, 45544636695, 143751774297, 74713465142, 103189053668, 106682712189, 128029425763, 10513744157, 57730990522, 61290053959, 170694410565, 7731675589, 138027270378, 38675480795, 99026403427, 16372400286, 67785523222, 82920210759, 20239614259, 168667316501, 97437483095, 121438470516, 15678112039, 38131204468, 96193544426, 22902079889, 42353623537, 51478266145, 24936710165, 109694943337, 50601787618, 144996040933, 58860634258, 81353900399, 42349166818, 96258883956, 61083418996, 117215986070, 132102553868, 54588604916, 70779601391, 77999833314, 93811048904, 29311238548, 90755301522, 54627402088, 63066538063, 76446630122, 137401729156, 27575910592, 37341888959, 62199562581, 36398694546, 101903630673, 125318857046, 162543632751, 29119807677, 48278602088, 52252442702, 76257558797, 179696370036, 5808979979, 138671030498]
  | 1 => [184949080107, 92308439448, 32157728934, 94578803201, 95413076077, 12420186469, 39717437668, 41688432683, 53787885734, 176292068, 85496234428, 144230973669, 19776274780, 57094242807, 144809853271, 31267029218, 93403086938, 103454015597, 153862078588, 97940144408, 110143013092, 130734752106, 13346996581, 30192107580, 85162065999, 97986281744, 18729402592, 131357474993, 8393130349, 8579907790, 18813288856, 142041743818, 22565749174, 34977153381, 132991025509, 80012443659, 165320065025, 168177434957, 65813610560, 147088015526, 3511681311, 14117109892, 53691744484, 82575032630, 3276734836, 89833144345, 54966419633, 35984834882, 37659672805, 55306289509, 62624629058, 116015235280, 144969367839, 43767497076, 58653540530, 39241580904, 163525492737, 45229277350, 132104389012, 149742616845, 67189014972, 73946366310, 94015259032, 113174053224]
  | 2 => [76765069334, 135775780975, 7139754266, 11721179282, 26330530090, 64932479471, 71057408486, 20742668613, 21397831789, 2956525666, 31373197559, 63450972511, 21728788672, 27485864035, 39498612747, 55234723862, 121531138456, 5143920749, 20742012950, 22644457797, 4858314825, 3148742667, 126735024598, 53651964138, 85105311973, 30339760423, 61128769547, 929759341, 24406196246, 62333649042, 71635829213, 5524291683, 43623121125, 54571893185, 13887078669, 34825175145, 69776244815, 70187548830, 114159583275, 28158984564, 47318302784, 22559916033, 25862996295, 14509801473, 77435699566, 64637239525, 143708717423, 158824268221, 71981924712, 128313196710, 17655136504, 73962488117, 17704092020, 60622831949, 19684655426, 94993055844, 155856404837, 26178355472, 58967064936, 91044839893, 108345229599, 4557635693, 47362343218, 50161582564]
  | 3 => [97477394804, 17706975510, 41365143846, 45320175736, 34972893293, 7102660975, 40075854317, 98474656071, 141792313455, 5184684326, 22423273698, 12361400719, 120154554637, 18853527824, 36671521090, 84050313450, 96018366910, 20237910347, 56350605748, 15396503563, 28940566776, 44646269240, 119347085313, 171329323487, 38235996337, 110117060733, 71925432466, 60277129501, 63243813236, 75809161588, 108476694652, 1022230964, 7058161832, 50050760973, 78169571506, 50570723513, 59257585942, 69468815508, 122541375640, 21294285192, 109760479554, 28688318527, 61105176685, 120492064866, 13552845041, 59487944828, 123687534972, 104284881206, 22711959757, 54606954768, 45300842774, 110839333022, 5164499229, 10269163842, 82735333527, 17883070817, 1941045353, 112284664210, 132598137204, 155375763614, 79634169899, 110357839971, 10089398273, 19538641317]
  | 4 => [10645668084, 92514156676, 8358789142, 34431172740, 67154149485, 106257645847, 36498112523, 6113526121, 41168798117, 42434888040, 105086582882, 154040271351, 50929271063, 149198864831, 65673101673, 88754815384, 16365977698, 42767614402, 8470397105, 77690044459, 25574244374, 30459625794, 28825551077, 21413036043, 47011921942, 87303258473, 24932909378, 66997256554, 91715469552, 59828732133, 136233484434, 40845050229, 39077347433, 67619979441, 149582119178, 1918828587, 93617258747, 92625633380, 118637789444, 180504690786, 7284588996, 42124836865, 46493925508, 26681540874, 77418987947, 7907312024, 23548985701, 52503904567, 149157838957, 10750525503, 96257441881, 31351570742, 174293385457, 21038628929, 21802516845, 21551251580, 29537468824, 142369161442, 134786777365, 43432673645, 60859482456, 15990325249, 20081541392]
  | _ => []
def Sd1_0_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L7_g0 (c % 8)
  | 1 => Sd1_0_cpT_L7_g1 (c % 8)
  | 2 => Sd1_0_cpT_L7_g2 (c % 8)
  | 3 => Sd1_0_cpT_L7_g3 (c % 8)
  | 4 => Sd1_0_cpT_L7_g4 (c % 8)
  | 5 => Sd1_0_cpT_L7_g5 (c % 8)
  | _ => []
def Sd1_0_cpT_L8 : Nat → List Nat
  | 0 => [304173154612, 443182153818, 729714065642, 830655102998, 93091725764, 62271128029, 6650265829, 199485816941, 365057277974, 369411555689, 570029244548, 1011266224139, 90490143092, 116357988461, 621718405142, 654471266326, 22518038578, 53935341579, 285081600022, 416617398418, 1021393633370, 8321564901, 625444651527, 192157647082, 814086815834, 20689387542, 75077189989, 448644514265, 703629754889, 103093829692, 970064068776, 719414165912, 36877828107, 105933242845, 211695370647, 310130835467, 598105915501, 460612304907, 118961275067, 266894442683, 148425867637, 157766713827, 219546255371, 280136515808, 26579960327, 311802134539, 321082490902, 424285241453, 653288669541, 716645400587, 120632574139, 749065666582, 221217554443, 413799809511, 135957447016, 307869515787, 318305141184, 122559135823, 154856456235, 396133138454, 982415507565, 135428899287, 632882659339, 844921897069]
  | 1 => [107223712245, 187118059629, 148034093057, 256678166674, 542076305566, 831725175060, 324006379610, 503889199126, 154750026154, 424591360120, 83240615958, 820192084073, 326467125396, 704808943695, 168089681942, 190564663401, 636604383592, 499110772758, 89664585860, 101202984982, 548997300235, 26011959405, 77505101913, 647941128636, 42943185005, 319901270114, 375625613444, 576480804875, 600932483083, 692318699892, 328352137259, 760487542893, 5376049509, 44027216004, 229087314029, 337113317398, 617518989541, 282045054977, 109515374614, 276892811275, 379954855958, 25297420436, 125180968971, 663375118794, 728592023684, 112835821716, 188898082948, 410321551469, 208848683019, 239885746536, 102392135702, 91772879228, 210519982091, 337125179538, 607817498646, 156191883586, 200716124292, 665579487715, 713313157229, 729829998779, 71991296022, 157860692470, 64510427594, 892069478509]
  | 2 => [579459350618, 754575868013, 42532733033, 706141487126, 921612583399, 413893787738, 451730276823, 387944349707, 671440109590, 160489603306, 326265340276, 458769105124, 547958095977, 818873106660, 309750136843, 321275494411, 633052266539, 681379495947, 1049889079454, 542170284276, 1057567473773, 58159202394, 66807529551, 108087935205, 213443674134, 725067956246, 87293231541, 565783232523, 58683097099, 344515478025, 671881691226, 813319454868, 448137592854, 88964530613, 195084025965, 432125378808, 502885122070, 242210439300, 294631768196, 464574873690, 1053615194162, 8959623300, 388044947976, 802028126340, 151625859545, 154585661674, 884884046232, 71021559966, 555760812392, 638790205545, 418267201558, 524304384132, 563684311051, 39702495337, 44703940713, 184175034428, 348248604694, 859103625585, 234101932122, 246779150667, 819717406731, 794102333451, 186251149323, 51111657581]
  | 3 => [248450449739, 415275876484, 947993903250, 236077973526, 405683306628, 18851561494, 214849683565, 552065892374, 694881419275, 959543050711, 451824255460, 120133451798, 833953857908, 188730835216, 267536302102, 206147616900, 330230202596, 192736591883, 650389880854, 49853956107, 125355098260, 984406819299, 85153546597, 104737996909, 126131241060, 554462281818, 857925812356, 137420800426, 314224017430, 244473069666, 308076609770, 37922799748, 211334201434, 750791557131, 31541625289, 356621746661, 569796984964, 164612800660, 490063396875, 530517327883, 898048786454, 946264867183, 1008000237700, 414966480918, 566901473565, 33212924361, 429407862874, 532188626955, 641283194902, 113954390125, 363964661782, 161243136109, 303788130315, 336927654112, 471033446411, 501801943198, 463753642116, 1026993094746, 143769600060, 224061751318, 796783214701, 857647874379, 211258769636, 586010001430]
  | 4 => [724147503484, 73765159044, 650650058898, 140449546466, 19372835267, 322385739924, 579190521878, 845941703133, 181120598148, 240697999371, 104585101480, 84091404299, 699044069485, 5371461643, 104471330838, 686545961411, 225005928596, 327934541982, 428678250605, 206494629899, 359246987708, 556307185686, 662275883030, 780119179625, 93694722059, 397964017665, 814977187930, 724510638212, 184816697476, 477836738718, 541902176267, 1036152275343, 142853210420, 64917143595, 41874423819, 161780858985, 451098968196, 519196377314, 536021565549, 1008094216282, 310401630298, 32241877082, 575394152828, 119232069722, 219186659460, 300870140393, 180429390196, 799845843044, 44478955928, 546665070952, 567649239448, 22528589835, 164522754059, 409171460228, 132448649596, 276408565994, 369088856196, 851551650021, 73321939004, 169785819158, 278545694820, 536945492100, 417234550806, 675211182102]
  | 5 => [273697996822, 82528436591, 183113417159, 413646061579, 529378705430, 460986515690, 528836133272, 670781276521, 55520591883, 239927230573, 462596931644, 495743336470, 523438915606, 182513369110, 304573775951, 963862659259, 253092757884, 435894485226, 520222998660, 678738330008, 1052598009965, 1074082742730, 931418144877, 357114642532, 122653966441, 362698113253, 16636051467, 209119477850, 641147142420, 771625320557, 741732123097, 842475831307, 30553473250, 590449541546, 491457609837, 762952810518, 179630243851, 684493045869, 1075462013336, 49151082586, 490017063002, 567743218071, 194255847533, 211792822381, 349509517323, 719429107723, 195434774539, 501877899396, 134073810966, 172415844871, 374753001532, 797716971531, 467825918050, 127687589899, 222344577067, 378804699613, 35479814631, 87564025935, 300692340779, 394461184079, 541498802187, 1053750067211, 138891362452, 337024974957]
  | 6 => [678584582166, 258309292054, 619459575830, 889217548310, 96594493848, 410885095446, 82514935954, 218128711702, 475001455075, 501091139606, 548997693943, 847626502666, 255509266522, 722991513643, 173365592143, 356094246923, 495397109820, 91361705995, 731034550759, 10699735198, 100466688109, 164924686570, 314107887638, 311155425556, 940356730989, 792701829218, 50860392470, 113596694550, 508010627204, 564262863076, 775227834676, 426769252363, 859311046814, 866991996950, 973566836965, 129231552746, 564146405828, 592291889174, 858028179535, 200360067181, 272905732118, 272857825291, 748835176459, 173853573409, 241547346168, 342291054701, 614243631126, 645896405071, 104053735556, 204797444228, 144198205451, 175524872481, 158076043373, 755998195734, 110726480194, 291455434831, 512239731010, 89613336587, 978456608877, 40288256011, 78273314921, 210346312138, 391449542904, 423246168436]
  | 7 => [253955932292, 291131425002, 488219410541, 148971388950, 537820790795, 89363578891, 378898677850, 400397434891, 59229208685, 1091680534859, 181936586861, 217524994070, 246988341472, 345396674571, 7602700367, 154227114074, 31812419693, 923893105012, 359195279528, 539271495702, 153886392342, 215105273988, 315848982660, 909858046042, 72537669741, 211601326488, 535557177711, 605442539542, 636142158279, 201565536346, 392126267914, 518512509086, 768965018071, 931090202733, 10793713908, 634086096986, 211859144715, 408773853289, 620333957199, 775321813159, 127862046742, 140505120858, 258356281366, 32698008072, 259446276118, 757331984395, 484329652333, 582591840335, 37277467079, 626757927002, 771206086804, 798183653387, 223841222678, 323912335636, 380803547158, 421503172630, 424497316313, 32671662159, 133256642794, 217154125846, 275907084299, 704238125067, 409764626564]
  | _ => []
def Sd1_0_cpT_L9 : Nat → List Nat
  | 0 => [2697698344971, 9287533330564, 15704060002394, 3744627097622, 10775105306756, 15607563157515, 7048653373451, 14963986202646, 15187232817284, 18253194264598, 24919022108683, 3805395746948]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 3 => Sd1_0_cpT_L3
  | 4 => Sd1_0_cpT_L4
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | 7 => Sd1_0_cpT_L7
  | 8 => Sd1_0_cpT_L8
  | 9 => Sd1_0_cpT_L9
  | _ => fun _ => []
def Sd1_0_cbT_L3 : Nat → List Nat
  | 0 => [0, 3, 3, 4, 5, 7, 10, 12]
  | _ => []
def Sd1_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 4, 5, 8, 10, 11, 12, 15, 15, 18, 24, 25, 28, 28, 30, 31, 33, 35, 35, 39, 42, 46, 49, 50, 53, 57, 58, 64, 64, 66, 69, 71, 71, 73, 75, 75, 75, 79, 80, 83, 84, 84, 86, 88, 90, 90, 95, 98, 100, 101, 104, 104, 106, 109, 110, 113, 114, 116, 118, 118, 120, 124]
  | 1 => [126, 129, 133, 133, 134, 136]
  | _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 4, 4, 7, 9, 13, 14, 16, 18, 21, 22, 26, 26, 29, 30, 32, 33, 33, 36, 37, 40, 41, 46, 48, 49, 50, 54, 55, 59, 61, 63, 64, 67, 70, 74, 75, 76, 76, 77, 77, 78, 80, 82, 85, 86, 90, 90, 92, 95, 98, 99, 100, 102, 106, 106, 108, 110, 111, 113, 116, 118, 119, 121]
  | 1 => [124, 125, 126, 129, 132, 135, 138, 139, 140, 144, 145, 148, 148, 148, 150, 154, 155, 156, 157, 160, 163, 166, 170, 173, 177, 178, 179, 182, 185, 185, 187, 189, 191, 194, 197, 200, 201, 202, 204, 204, 205, 207, 210, 213, 214, 217, 218, 220, 220, 222, 222, 224, 227, 233, 234, 236, 238, 240, 243, 244, 245, 246, 249, 251]
  | 2 => [253, 256, 257, 258, 260, 261, 263, 265, 265, 269, 274, 278, 281, 284, 287, 290, 294, 295, 297, 297, 298, 299, 304, 307, 307, 308, 310, 314, 316, 317, 318, 321, 324, 329, 334, 336, 337, 338, 339, 339, 341, 343, 348, 349, 350, 351, 352, 352, 353, 356, 356, 357, 358, 360, 361, 362, 363, 365, 365, 368, 368, 371, 371, 372]
  | 3 => [376, 378, 378, 382, 383, 384, 387, 391, 393, 396, 400, 403, 403, 405, 405, 409, 410, 411, 414, 416, 417, 418, 419, 422, 423, 426, 428, 430, 431, 433, 433, 434, 436, 437, 439, 443, 444, 446, 447, 450, 454, 458, 460, 460, 460, 461, 462, 465, 465, 469, 472, 474, 475, 477, 479, 481, 482, 484, 487, 488, 489, 494, 497, 500]
  | 4 => [501, 503, 505, 511, 513, 516, 518, 518, 519, 521, 521, 525, 527, 527, 527, 530, 533, 534, 535, 536, 539, 539, 539, 546, 550, 550, 552, 554, 557, 561, 562, 567, 572, 573, 576, 577, 578, 583, 586]
  | _ => []
def Sd1_0_cbT_L6_g0 : Nat → List Nat
  | 0 => [0, 2, 3, 5, 6, 7, 7, 9, 13, 13, 16, 18, 19, 19, 20, 20, 21, 23, 24, 29, 33, 34, 35, 36, 38, 39, 40, 44, 48, 50, 52, 56, 58, 60, 60, 64, 64, 64, 67, 70, 72, 73, 75, 78, 78, 79, 80, 82, 84, 88, 91, 92, 94, 95, 95, 98, 100, 101, 104, 105, 107, 110, 112, 115]
  | 1 => [115, 115, 116, 118, 120, 120, 121, 121, 123, 125, 128, 132, 134, 137, 143, 144, 147, 148, 149, 150, 151, 154, 156, 158, 159, 160, 161, 164, 165, 165, 170, 171, 173, 176, 178, 178, 181, 186, 188, 190, 193, 193, 194, 194, 196, 198, 201, 205, 206, 206, 215, 216, 218, 220, 221, 224, 224, 225, 227, 228, 231, 231, 234, 234]
  | 2 => [238, 238, 242, 247, 250, 253, 254, 258, 259, 262, 265, 266, 268, 270, 270, 271, 272, 275, 276, 280, 282, 285, 288, 291, 292, 296, 297, 300, 301, 304, 305, 308, 308, 313, 314, 315, 317, 320, 324, 325, 329, 330, 331, 333, 335, 338, 340, 343, 344, 345, 345, 346, 347, 351, 352, 353, 355, 356, 359, 359, 361, 362, 364, 367]
  | 3 => [368, 370, 371, 373, 376, 378, 383, 385, 389, 392, 395, 395, 396, 402, 403, 407, 408, 412, 413, 415, 416, 418, 419, 421, 423, 425, 427, 429, 429, 431, 432, 433, 435, 436, 436, 439, 440, 442, 444, 446, 446, 447, 449, 450, 455, 455, 460, 463, 465, 468, 468, 471, 474, 475, 478, 479, 481, 484, 486, 487, 489, 490, 490, 492]
  | 4 => [492, 495, 497, 499, 504, 504, 507, 508, 509, 510, 515, 517, 520, 520, 523, 525, 527, 531, 532, 534, 534, 536, 540, 540, 543, 544, 550, 550, 551, 551, 555, 556, 558, 563, 565, 568, 569, 570, 572, 577, 578, 581, 581, 584, 585, 587, 588, 588, 591, 592, 595, 600, 602, 605, 609, 612, 613, 616, 619, 620, 625, 627, 630, 632]
  | 5 => [634, 638, 638, 639, 641, 641, 647, 648, 651, 652, 654, 656, 659, 661, 662, 666, 667, 669, 670, 671, 673, 675, 679, 684, 684, 685, 685, 685, 687, 692, 697, 697, 699, 703, 707, 708, 710, 714, 715, 716, 719, 721, 724, 726, 728, 732, 733, 735, 737, 741, 741, 743, 749, 752, 756, 756, 759, 759, 760, 761, 764, 766, 768, 770]
  | 6 => [771, 775, 779, 781, 781, 781, 783, 786, 786, 788, 791, 791, 792, 793, 796, 798, 799, 800, 800, 800, 801, 802, 805, 807, 811, 814, 817, 818, 820, 823, 828, 829, 833, 834, 838, 838, 840, 843, 845, 846, 849, 852, 853, 856, 858, 859, 860, 864, 864, 868, 871, 876, 878, 883, 884, 885, 887, 889, 890, 893, 895, 897, 897, 898]
  | 7 => [900, 900, 901, 903, 905, 907, 909, 910, 914, 916, 919, 921, 921, 923, 923, 925, 925, 930, 933, 936, 937, 938, 940, 943, 944, 946, 948, 951, 953, 954, 955, 958, 959, 963, 966, 967, 970, 972, 975, 977, 981, 984, 987, 990, 990, 991, 992, 994, 996, 999, 999, 1001, 1004, 1006, 1009, 1010, 1010, 1015, 1017, 1018, 1019, 1023, 1026, 1026]
  | _ => []
def Sd1_0_cbT_L6_g1 : Nat → List Nat
  | 0 => [1027, 1028, 1030, 1031, 1032, 1035, 1039, 1041, 1042, 1045, 1046, 1047, 1048, 1050, 1054, 1054, 1058, 1061, 1064, 1065, 1066, 1071, 1072, 1072, 1074, 1074, 1075, 1077, 1081, 1085, 1088, 1090, 1094, 1095, 1099, 1101, 1102, 1104, 1104, 1107, 1107, 1110, 1112, 1113, 1117, 1120, 1123, 1126, 1127, 1129, 1131, 1131, 1131, 1131, 1135, 1137, 1137, 1139, 1143, 1146, 1146, 1148, 1149, 1149]
  | 1 => [1153, 1155, 1157, 1158, 1160, 1160, 1163, 1167, 1168, 1170, 1174, 1178, 1179, 1182, 1182, 1184, 1185, 1186, 1187, 1188, 1188, 1189, 1191, 1191, 1193, 1194, 1194, 1195, 1199, 1201, 1203, 1203, 1208, 1210, 1212, 1216, 1218, 1218, 1220, 1224, 1227, 1229, 1234, 1235, 1241, 1245, 1250, 1253, 1254, 1255, 1255, 1258, 1261, 1264, 1267, 1269, 1273, 1274, 1277, 1278, 1279, 1282, 1283, 1285]
  | 2 => [1287, 1292, 1293, 1295, 1298, 1299, 1301, 1301, 1301, 1302, 1303, 1306, 1307, 1309, 1312, 1314, 1316, 1316, 1317, 1320, 1321, 1321, 1323, 1323, 1324, 1329, 1331, 1333, 1335, 1337, 1339, 1339, 1340, 1340, 1342, 1346, 1347, 1347, 1348, 1353, 1355, 1357, 1357, 1360, 1361, 1362, 1363, 1367, 1369, 1371, 1374, 1374, 1376, 1380, 1380, 1381, 1385, 1386, 1390, 1393, 1395, 1399, 1399, 1401]
  | 3 => [1401, 1405, 1405, 1406, 1409, 1413, 1416, 1417, 1419, 1419, 1421, 1421, 1424, 1426, 1427, 1431, 1431, 1431, 1434, 1435, 1439, 1444, 1447, 1452, 1453, 1454, 1459, 1461, 1464, 1465, 1468, 1472, 1474, 1479, 1481, 1483, 1484, 1487, 1492, 1494, 1496, 1496, 1500, 1502, 1503, 1505, 1509, 1513, 1516, 1517, 1517, 1517, 1517, 1519, 1520, 1524, 1526, 1528, 1529, 1531, 1536, 1537, 1539, 1541]
  | 4 => [1545, 1545, 1548, 1552, 1557, 1560, 1562, 1562, 1562, 1564, 1564, 1565, 1565, 1566, 1567, 1570, 1573, 1578, 1580, 1583, 1588, 1588, 1591, 1593, 1594, 1597, 1598, 1601, 1603, 1604, 1605, 1606, 1607, 1609, 1611, 1612, 1615, 1618, 1618, 1620, 1622, 1626, 1627, 1629, 1632, 1634, 1635, 1637, 1638, 1641, 1643, 1648, 1651, 1656, 1657, 1661, 1662, 1662, 1663, 1664, 1666, 1668, 1670, 1672]
  | 5 => [1673, 1674, 1675, 1677, 1677, 1679, 1679, 1679, 1681, 1681, 1684, 1688, 1689, 1691, 1692, 1694, 1694, 1695, 1699]
  | _ => []
def Sd1_0_cbT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cbT_L6_g0 (c % 8)
  | 1 => Sd1_0_cbT_L6_g1 (c % 8)
  | _ => []
def Sd1_0_cbT_L7_g0 : Nat → List Nat
  | 0 => [0, 3, 4, 6, 9, 12, 15, 16, 20, 21, 22, 25, 27, 28, 30, 31, 34, 34, 36, 39, 41, 43, 44, 46, 48, 49, 52, 52, 53, 54, 55, 57, 59, 60, 63, 65, 66, 68, 72, 72, 72, 75, 76, 77, 78, 80, 82, 84, 85, 85, 86, 89, 92, 93, 96, 97, 99, 102, 104, 105, 108, 113, 115, 115]
  | 1 => [116, 117, 120, 123, 125, 126, 130, 134, 135, 135, 137, 140, 142, 144, 144, 146, 147, 148, 149, 149, 149, 150, 151, 151, 154, 154, 157, 159, 161, 162, 162, 166, 168, 169, 170, 173, 177, 181, 182, 183, 188, 189, 194, 201, 201, 204, 208, 209, 211, 213, 218, 220, 223, 225, 228, 229, 231, 234, 238, 239, 242, 242, 243, 244]
  | 2 => [245, 247, 250, 252, 257, 260, 264, 264, 266, 268, 271, 274, 277, 282, 282, 285, 289, 294, 294, 297, 299, 301, 303, 305, 313, 315, 317, 317, 319, 320, 324, 325, 327, 332, 335, 337, 338, 339, 343, 345, 348, 349, 353, 356, 359, 362, 365, 365, 366, 370, 374, 378, 380, 381, 382, 382, 382, 382, 384, 384, 385, 386, 388, 390]
  | 3 => [394, 396, 401, 404, 405, 406, 411, 414, 415, 418, 420, 425, 428, 428, 429, 429, 435, 436, 439, 440, 443, 444, 445, 449, 451, 454, 455, 455, 457, 459, 460, 461, 464, 464, 465, 468, 471, 471, 473, 477, 483, 484, 485, 486, 489, 490, 493, 495, 497, 498, 502, 504, 505, 507, 509, 513, 513, 515, 518, 518, 522, 523, 525, 529]
  | 4 => [530, 535, 536, 537, 538, 540, 542, 544, 546, 552, 552, 552, 557, 558, 561, 562, 562, 564, 568, 570, 572, 572, 574, 578, 580, 581, 585, 587, 587, 591, 595, 597, 598, 603, 605, 606, 609, 611, 613, 614, 617, 619, 625, 628, 630, 631, 635, 638, 638, 639, 643, 649, 653, 655, 662, 667, 667, 670, 672, 673, 674, 676, 677, 683]
  | 5 => [687, 687, 687, 689, 694, 696, 697, 700, 703, 703, 704, 704, 705, 708, 709, 709, 714, 716, 717, 718, 718, 720, 726, 727, 727, 729, 731, 732, 736, 736, 739, 740, 742, 743, 744, 748, 751, 754, 756, 757, 758, 759, 763, 763, 764, 768, 770, 774, 775, 775, 777, 777, 780, 782, 785, 790, 792, 793, 794, 797, 797, 800, 801, 801]
  | 6 => [802, 804, 808, 808, 809, 809, 809, 812, 817, 817, 819, 820, 824, 825, 826, 828, 828, 835, 837, 839, 842, 847, 850, 852, 852, 854, 855, 856, 858, 859, 861, 863, 866, 866, 868, 869, 870, 872, 874, 875, 876, 877, 879, 884, 887, 887, 893, 896, 898, 900, 903, 904, 905, 906, 907, 911, 915, 916, 918, 919, 922, 925, 929, 930]
  | 7 => [932, 934, 935, 937, 940, 944, 948, 950, 952, 953, 955, 957, 959, 963, 965, 968, 969, 969, 971, 971, 972, 976, 979, 983, 983, 988, 990, 993, 994, 996, 999, 1000, 1003, 1003, 1007, 1009, 1013, 1014, 1015, 1017, 1017, 1018, 1024, 1024, 1026, 1027, 1028, 1029, 1031, 1031, 1034, 1034, 1035, 1037, 1041, 1041, 1044, 1044, 1046, 1049, 1051, 1052, 1054, 1058]
  | _ => []
def Sd1_0_cbT_L7_g1 : Nat → List Nat
  | 0 => [1060, 1063, 1065, 1065, 1068, 1070, 1072, 1075, 1078, 1083, 1085, 1086, 1086, 1087, 1091, 1091, 1093, 1093, 1096, 1099, 1099, 1103, 1105, 1107, 1111, 1111, 1114, 1117, 1119, 1121, 1123, 1126, 1127, 1128, 1131, 1134, 1139, 1141, 1143, 1146, 1148, 1153, 1154, 1156, 1157, 1159, 1162, 1162, 1163, 1164, 1165, 1168, 1173, 1173, 1175, 1176, 1179, 1184, 1186, 1191, 1193, 1193, 1194, 1196]
  | 1 => [1199, 1202, 1204, 1204, 1205, 1206, 1209, 1209, 1212, 1214, 1216, 1218, 1220, 1221, 1224, 1228, 1229, 1230, 1231, 1233, 1234, 1237, 1238, 1240, 1241, 1241, 1242, 1244, 1244, 1247, 1251, 1251, 1253, 1255, 1256, 1257, 1261, 1264, 1264, 1265, 1265, 1267, 1268, 1269, 1279, 1279, 1280, 1281, 1285, 1287, 1288, 1292, 1294, 1296, 1297, 1298, 1301, 1304, 1305, 1308, 1310, 1312, 1316, 1319]
  | 2 => [1322, 1325, 1325, 1328, 1329, 1329, 1332, 1335, 1336, 1336, 1336, 1338, 1339, 1341, 1343, 1344, 1346, 1352, 1354, 1356, 1357, 1361, 1362, 1363, 1365, 1367, 1368, 1368, 1371, 1372, 1374, 1377, 1379, 1380, 1380, 1382, 1382, 1385, 1388, 1391, 1394, 1395, 1396, 1397, 1400, 1402, 1402, 1404, 1407, 1411, 1413, 1415, 1416, 1420, 1422, 1425, 1426, 1430, 1431, 1432, 1433, 1437, 1438, 1438]
  | 3 => [1440, 1441, 1444, 1445, 1447, 1448, 1449, 1449, 1451, 1454, 1455, 1457, 1460, 1464, 1467, 1468, 1469, 1471, 1474, 1475, 1478, 1480, 1482, 1483, 1487, 1487, 1489, 1490, 1494, 1495, 1499, 1501, 1502, 1502, 1505, 1508, 1511, 1512, 1513, 1515, 1516, 1518, 1518, 1518, 1521, 1524, 1526, 1526, 1527, 1527, 1528, 1532, 1532, 1534, 1539, 1543, 1545, 1546, 1548, 1548, 1552, 1553, 1553, 1556]
  | 4 => [1556, 1557, 1559, 1563, 1565, 1567, 1568, 1569, 1571, 1573, 1576, 1580, 1582, 1585, 1587, 1589, 1591, 1592, 1594, 1594, 1595, 1597, 1601, 1602, 1602, 1604, 1605, 1606, 1606, 1606, 1607, 1607, 1612, 1614, 1618, 1619, 1622, 1622, 1623, 1626, 1628, 1632, 1633, 1637, 1643, 1646, 1647, 1650, 1651, 1652, 1653, 1657, 1658, 1662, 1664, 1665, 1665, 1667, 1670, 1671, 1675, 1679, 1679, 1679]
  | 5 => [1681, 1683, 1684, 1689, 1692, 1694, 1699, 1702, 1705, 1708, 1709, 1713, 1714, 1715, 1715, 1718, 1720, 1723, 1725, 1728, 1730, 1731, 1732, 1734, 1737, 1738, 1741, 1742, 1747, 1749, 1753, 1754, 1755, 1755, 1756, 1757, 1759, 1760, 1761, 1763, 1767, 1769, 1769, 1771, 1772, 1775, 1776, 1778, 1780, 1781, 1782, 1783, 1784, 1788, 1793, 1796, 1796, 1796, 1798, 1799, 1803, 1803, 1804, 1805]
  | 6 => [1807, 1808, 1811, 1812, 1814, 1815, 1819, 1820, 1821, 1824, 1825, 1826, 1828, 1831, 1831, 1833, 1835, 1836, 1838, 1838, 1839, 1843, 1847, 1848, 1851, 1854, 1857, 1859, 1860, 1861, 1867, 1868, 1869, 1870, 1871, 1872, 1875, 1881, 1884, 1885, 1887, 1887, 1887, 1890, 1891, 1892, 1893, 1894, 1897, 1898, 1899, 1901, 1902, 1904, 1908, 1908, 1910, 1912, 1914, 1917, 1919, 1921, 1922, 1922]
  | 7 => [1924, 1925, 1928, 1932, 1935, 1937, 1939, 1940, 1944, 1946, 1949, 1954, 1957, 1958, 1962, 1962, 1965, 1968, 1970, 1973, 1973, 1974, 1976, 1981, 1981, 1985, 1987, 1989, 1991, 1997, 1998, 2002, 2002, 2003, 2005, 2005, 2006, 2006, 2007, 2013, 2014, 2014, 2016, 2019, 2019, 2021, 2022, 2025, 2027, 2027, 2033, 2037, 2040, 2041, 2044, 2044, 2045, 2051, 2053, 2057, 2058, 2058, 2062, 2063]
  | _ => []
def Sd1_0_cbT_L7_g2 : Nat → List Nat
  | 0 => [2063, 2063, 2064, 2065, 2066, 2067, 2068, 2070, 2073, 2075, 2076, 2077, 2081, 2083, 2085, 2086, 2086, 2087, 2091, 2094, 2095, 2100, 2101, 2105, 2106, 2106, 2109, 2110, 2111, 2111, 2114, 2115, 2119, 2121, 2121, 2123, 2123, 2129, 2129, 2133, 2134, 2135, 2135, 2136, 2137, 2139, 2141, 2142, 2145, 2149, 2151, 2151, 2155, 2160, 2165, 2166, 2168, 2170, 2172, 2173, 2175, 2176, 2176, 2177]
  | 1 => [2178, 2180, 2181, 2182, 2184, 2187, 2188, 2190, 2194, 2194, 2197, 2199, 2200, 2203, 2204, 2207, 2212, 2213, 2217, 2218, 2222, 2225, 2227, 2230, 2231, 2233, 2233, 2233, 2236, 2239, 2242, 2243, 2245, 2246, 2247, 2250, 2254, 2255, 2256, 2258, 2261, 2263, 2268, 2271, 2273, 2274, 2277, 2280, 2280, 2283, 2285, 2290, 2292, 2293, 2296, 2299, 2301, 2304, 2304, 2306, 2308, 2309, 2309, 2310]
  | 2 => [2312, 2312, 2312, 2313, 2317, 2319, 2321, 2322, 2323, 2323, 2324, 2325, 2329, 2331, 2333, 2334, 2337, 2340, 2343, 2346, 2347, 2350, 2353, 2354, 2355, 2357, 2357, 2359, 2361, 2361, 2361, 2363, 2363, 2367, 2371, 2373, 2373, 2374, 2378, 2380, 2382, 2384, 2385, 2387, 2389, 2392, 2395, 2396, 2398, 2399, 2402, 2404, 2406, 2407, 2410, 2414, 2419, 2419, 2419, 2421, 2424, 2427, 2430, 2436]
  | 3 => [2440, 2440, 2445, 2447, 2448, 2450, 2452, 2454, 2457, 2460, 2463, 2466, 2468, 2469, 2470, 2470, 2470, 2473, 2476, 2476, 2479, 2479, 2479, 2480, 2480, 2483, 2483, 2484, 2487, 2491, 2491, 2494, 2498, 2501, 2505, 2505, 2509, 2512, 2514, 2515, 2518, 2521, 2522, 2523, 2531, 2533, 2534, 2538, 2539, 2541, 2542, 2543, 2543, 2543, 2543, 2546, 2547, 2549, 2551, 2551, 2552, 2555, 2558, 2559]
  | 4 => [2562, 2563, 2564, 2568, 2568, 2572, 2573, 2574, 2574, 2576, 2579, 2581, 2583, 2586, 2589, 2591, 2593, 2593, 2593, 2595, 2597, 2599, 2600, 2604, 2606, 2610, 2613, 2616, 2617, 2620, 2622, 2625, 2625, 2626, 2626, 2629, 2629, 2629, 2632, 2632, 2633, 2633, 2636, 2639, 2643, 2646, 2648, 2650, 2652, 2653, 2656, 2659, 2660, 2662, 2664, 2668, 2668, 2670, 2670, 2671, 2677, 2678, 2679, 2681]
  | 5 => [2683, 2684, 2684, 2688, 2688, 2690, 2690, 2690, 2695, 2697, 2700, 2701, 2705, 2708, 2709, 2711, 2713, 2715, 2716, 2719, 2722, 2727, 2729, 2731, 2733, 2736, 2738, 2740, 2740, 2740, 2742, 2745, 2749, 2751, 2753, 2756, 2757, 2761, 2763, 2765, 2766, 2767, 2769, 2771, 2776, 2778, 2779, 2783, 2787, 2789, 2791, 2791, 2793, 2796, 2799, 2800, 2802, 2804, 2807, 2808, 2812, 2814, 2816, 2818]
  | 6 => [2822, 2822, 2823, 2825, 2828, 2830, 2830, 2832, 2834, 2836, 2838, 2839, 2842, 2845, 2847, 2848, 2851, 2853, 2856, 2859, 2859, 2861, 2865, 2867, 2869, 2869, 2871, 2874, 2874, 2874, 2875, 2877, 2879]
  | _ => []
def Sd1_0_cbT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cbT_L7_g0 (c % 8)
  | 1 => Sd1_0_cbT_L7_g1 (c % 8)
  | 2 => Sd1_0_cbT_L7_g2 (c % 8)
  | _ => []
def Sd1_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 3, 3, 4, 5, 6, 9, 12, 16, 21, 22, 23, 23, 25, 29, 31, 32, 37, 38, 40, 44, 47, 50, 52, 54, 57, 61, 64, 66, 70, 72, 74, 76, 77, 78, 81, 82, 85, 88, 94, 96, 101, 102, 105, 105, 107, 109, 112, 114, 115, 116, 116, 117, 119, 124, 126, 128, 130, 133, 135, 137, 139, 142, 147]
  | 1 => [149, 150, 154, 156, 157, 160, 161, 163, 165, 169, 172, 172, 175, 178, 179, 181, 182, 186, 187, 189, 190, 190, 191, 194, 195, 196, 197, 198, 199, 202, 203, 205, 207, 209, 211, 212, 214, 216, 219, 220, 221, 223, 226, 229, 235, 236, 237, 239, 240, 241, 243, 245, 248, 250, 254, 257, 258, 259, 260, 262, 264, 264, 266, 267]
  | 2 => [269, 271, 272, 275, 276, 280, 283, 283, 284, 288, 288, 288, 289, 289, 290, 296, 296, 297, 299, 302, 304, 304, 305, 307, 310, 314, 316, 316, 318, 318, 320, 321, 321, 322, 325, 328, 333, 333, 336, 337, 337, 340, 340, 340, 342, 343, 344, 346, 350, 352, 353, 353, 354, 354, 356, 357, 357, 359, 362, 363, 366, 368, 371, 372]
  | 3 => [373, 376, 377, 382, 385, 386, 388, 390, 391, 394, 396, 398, 401, 403, 407, 409, 410, 415, 419, 419, 423, 423, 425, 426, 427, 428, 428, 432, 434, 436, 438, 441, 443, 448, 451, 453, 456, 457, 458, 459, 462, 462, 464, 466, 468, 472, 475, 477, 482, 483, 484, 484, 488, 488, 491, 494, 496, 499, 500, 504, 505, 506, 508, 510]
  | 4 => [511]
  | _ => []
def Sd1_0_cbT_L9 : Nat → List Nat
  | 0 => [0, 0, 3, 3, 6, 11, 11, 12]
  | _ => []
def Sd1_0_cbT : Nat → Nat → List Nat
  | 3 => Sd1_0_cbT_L3
  | 4 => Sd1_0_cbT_L4
  | 5 => Sd1_0_cbT_L5
  | 6 => Sd1_0_cbT_L6
  | 7 => Sd1_0_cbT_L7
  | 8 => Sd1_0_cbT_L8
  | 9 => Sd1_0_cbT_L9
  | _ => fun _ => []
def Sd1_0_cbAt (s b : Nat) : Nat := (Sd1_0_cbT s (b / 64)).getD (b % 64) 0
def Sd1_0_cpAt (s i : Nat) : Nat := (Sd1_0_cpT s (i / 64)).getD (i % 64) 0
def Sd1_0_cvAt (k : Nat) : Nat :=
  let e := (Sd1_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_2 roots_d3_2 8 s ws hint
  | 1 => checkCutEntry dom_d7_6 roots_d7_6 7 s ws hint
  | 2 => checkCutEntry dom_d11_10 roots_d11_10 7 s ws hint
  | 3 => checkCutEntry dom_d17_16 roots_d17_16 8 s ws hint
  | 4 => checkCutEntry dom_d65_0 roots_d65_0 7 s ws hint
  | 5 => checkCutEntry dom_d21_20 roots_d21_20 7 s ws hint
  | 6 => checkCutEntry dom_d5_0 roots_d5_0 7 s ws hint
  | 7 => checkCutEntry dom_d3_0 roots_d3_0 7 s ws hint
  | 8 => checkCutEntry dom_d33_0 roots_d33_0 6 s ws hint
  | 9 => checkCutEntry dom_d19_0 roots_d19_0 5 s ws hint
  | 10 => checkCutEntry dom_d13_0 roots_d13_0 5 s ws hint
  | 11 => checkCutEntry dom_d25_24 roots_d25_24 5 s ws hint
  | 12 => checkCutEntry dom_d57_24 roots_d57_24 4 s ws hint
  | 13 => checkCutEntry dom_d37_4 roots_d37_4 5 s ws hint
  | 14 => checkCutEntry dom_d33_32 roots_d33_32 5 s ws hint
  | 15 => checkCutEntry dom_d35_2 roots_d35_2 5 s ws hint
  | 16 => checkCutEntry dom_d27_8 roots_d27_8 4 s ws hint
  | 17 => checkCutEntry dom_d29_16 roots_d29_16 4 s ws hint
  | 18 => checkCutEntry dom_d97_32 roots_d97_32 4 s ws hint
  | 19 => checkCutEntry dom_d69_4 roots_d69_4 5 s ws hint
  | 20 => checkCutEntry dom_d73_8 roots_d73_8 5 s ws hint
  | 21 => checkCutEntry dom_d19_16 roots_d19_16 5 s ws hint
  | 22 => checkCutEntry dom_d13_8 roots_d13_8 5 s ws hint
  | 23 => checkCutEntry dom_d15_2 roots_d15_2 4 s ws hint
  | 24 => checkCutEntry dom_d23_4 roots_d23_4 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d57_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d27_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d29_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_4 _ hc
  · contradiction
theorem Sd1_0_cutHit_sound {u ys} (h : Sd1_0_cutHit u ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := Sd1_0_cutHitH_sound h
def Sd1_0_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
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
theorem Sd1_0_z3 : ∀ i, 0 ≤ i → i < 3 → Sd1_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 3) 3 0 = true)
theorem Sd1_0_z4_0 : span (Sd1_0_Z 4) 4 0 = true := by decide +kernel
theorem Sd1_0_z4_1 : span (Sd1_0_Z 4) 4 4 = true := by decide +kernel
theorem Sd1_0_z4_2 : span (Sd1_0_Z 4) 4 8 = true := by decide +kernel
theorem Sd1_0_z4_3 : span (Sd1_0_Z 4) 3 12 = true := by decide +kernel
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 15 → Sd1_0_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_0_z4_0 i (by omega) (by omega) else span_ok Sd1_0_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_0_z4_2 i (by omega) (by omega) else span_ok Sd1_0_z4_3 i (by omega) (by omega)))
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
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 80 → Sd1_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 40 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_0_z5_0 i (by omega) (by omega) else span_ok Sd1_0_z5_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_0_z5_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_0_z5_3 i (by omega) (by omega) else span_ok Sd1_0_z5_4 i (by omega) (by omega)))) else (if h2 : i < 28 then (if h3 : i < 24 then span_ok Sd1_0_z5_5 i (by omega) (by omega) else span_ok Sd1_0_z5_6 i (by omega) (by omega)) else (if h3 : i < 32 then span_ok Sd1_0_z5_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_0_z5_8 i (by omega) (by omega) else span_ok Sd1_0_z5_9 i (by omega) (by omega))))) else (if h1 : i < 60 then (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd1_0_z5_10 i (by omega) (by omega) else span_ok Sd1_0_z5_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd1_0_z5_12 i (by omega) (by omega) else (if h4 : i < 56 then span_ok Sd1_0_z5_13 i (by omega) (by omega) else span_ok Sd1_0_z5_14 i (by omega) (by omega)))) else (if h2 : i < 68 then (if h3 : i < 64 then span_ok Sd1_0_z5_15 i (by omega) (by omega) else span_ok Sd1_0_z5_16 i (by omega) (by omega)) else (if h3 : i < 72 then span_ok Sd1_0_z5_17 i (by omega) (by omega) else (if h4 : i < 76 then span_ok Sd1_0_z5_18 i (by omega) (by omega) else span_ok Sd1_0_z5_19 i (by omega) (by omega))))))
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
theorem Sd1_0_z7_28 : span (Sd1_0_Z 7) 4 112 = true := by decide +kernel
theorem Sd1_0_z7_29 : span (Sd1_0_Z 7) 4 116 = true := by decide +kernel
theorem Sd1_0_z7_30 : span (Sd1_0_Z 7) 4 120 = true := by decide +kernel
theorem Sd1_0_z7_31 : span (Sd1_0_Z 7) 4 124 = true := by decide +kernel
theorem Sd1_0_z7_32 : span (Sd1_0_Z 7) 4 128 = true := by decide +kernel
theorem Sd1_0_z7_33 : span (Sd1_0_Z 7) 4 132 = true := by decide +kernel
theorem Sd1_0_z7_34 : span (Sd1_0_Z 7) 4 136 = true := by decide +kernel
theorem Sd1_0_z7_35 : span (Sd1_0_Z 7) 4 140 = true := by decide +kernel
theorem Sd1_0_z7_36 : span (Sd1_0_Z 7) 4 144 = true := by decide +kernel
theorem Sd1_0_z7_37 : span (Sd1_0_Z 7) 4 148 = true := by decide +kernel
theorem Sd1_0_z7_38 : span (Sd1_0_Z 7) 4 152 = true := by decide +kernel
theorem Sd1_0_z7_39 : span (Sd1_0_Z 7) 4 156 = true := by decide +kernel
theorem Sd1_0_z7_40 : span (Sd1_0_Z 7) 4 160 = true := by decide +kernel
theorem Sd1_0_z7_41 : span (Sd1_0_Z 7) 4 164 = true := by decide +kernel
theorem Sd1_0_z7_42 : span (Sd1_0_Z 7) 4 168 = true := by decide +kernel
theorem Sd1_0_z7_43 : span (Sd1_0_Z 7) 4 172 = true := by decide +kernel
theorem Sd1_0_z7_44 : span (Sd1_0_Z 7) 4 176 = true := by decide +kernel
theorem Sd1_0_z7_45 : span (Sd1_0_Z 7) 4 180 = true := by decide +kernel
theorem Sd1_0_z7_46 : span (Sd1_0_Z 7) 4 184 = true := by decide +kernel
theorem Sd1_0_z7_47 : span (Sd1_0_Z 7) 4 188 = true := by decide +kernel
theorem Sd1_0_z7_48 : span (Sd1_0_Z 7) 4 192 = true := by decide +kernel
theorem Sd1_0_z7_49 : span (Sd1_0_Z 7) 4 196 = true := by decide +kernel
theorem Sd1_0_z7_50 : span (Sd1_0_Z 7) 4 200 = true := by decide +kernel
theorem Sd1_0_z7_51 : span (Sd1_0_Z 7) 4 204 = true := by decide +kernel
theorem Sd1_0_z7_52 : span (Sd1_0_Z 7) 4 208 = true := by decide +kernel
theorem Sd1_0_z7_53 : span (Sd1_0_Z 7) 4 212 = true := by decide +kernel
theorem Sd1_0_z7_54 : span (Sd1_0_Z 7) 4 216 = true := by decide +kernel
theorem Sd1_0_z7_55 : span (Sd1_0_Z 7) 4 220 = true := by decide +kernel
theorem Sd1_0_z7_56 : span (Sd1_0_Z 7) 4 224 = true := by decide +kernel
theorem Sd1_0_z7_57 : span (Sd1_0_Z 7) 4 228 = true := by decide +kernel
theorem Sd1_0_z7_58 : span (Sd1_0_Z 7) 4 232 = true := by decide +kernel
theorem Sd1_0_z7_59 : span (Sd1_0_Z 7) 2 236 = true := by decide +kernel
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 238 → Sd1_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 120 then (if h1 : i < 60 then (if h2 : i < 28 then (if h3 : i < 12 then (if h4 : i < 4 then span_ok Sd1_0_z7_0 i (by omega) (by omega) else (if h5 : i < 8 then span_ok Sd1_0_z7_1 i (by omega) (by omega) else span_ok Sd1_0_z7_2 i (by omega) (by omega))) else (if h4 : i < 20 then (if h5 : i < 16 then span_ok Sd1_0_z7_3 i (by omega) (by omega) else span_ok Sd1_0_z7_4 i (by omega) (by omega)) else (if h5 : i < 24 then span_ok Sd1_0_z7_5 i (by omega) (by omega) else span_ok Sd1_0_z7_6 i (by omega) (by omega)))) else (if h3 : i < 44 then (if h4 : i < 36 then (if h5 : i < 32 then span_ok Sd1_0_z7_7 i (by omega) (by omega) else span_ok Sd1_0_z7_8 i (by omega) (by omega)) else (if h5 : i < 40 then span_ok Sd1_0_z7_9 i (by omega) (by omega) else span_ok Sd1_0_z7_10 i (by omega) (by omega))) else (if h4 : i < 52 then (if h5 : i < 48 then span_ok Sd1_0_z7_11 i (by omega) (by omega) else span_ok Sd1_0_z7_12 i (by omega) (by omega)) else (if h5 : i < 56 then span_ok Sd1_0_z7_13 i (by omega) (by omega) else span_ok Sd1_0_z7_14 i (by omega) (by omega))))) else (if h2 : i < 88 then (if h3 : i < 72 then (if h4 : i < 64 then span_ok Sd1_0_z7_15 i (by omega) (by omega) else (if h5 : i < 68 then span_ok Sd1_0_z7_16 i (by omega) (by omega) else span_ok Sd1_0_z7_17 i (by omega) (by omega))) else (if h4 : i < 80 then (if h5 : i < 76 then span_ok Sd1_0_z7_18 i (by omega) (by omega) else span_ok Sd1_0_z7_19 i (by omega) (by omega)) else (if h5 : i < 84 then span_ok Sd1_0_z7_20 i (by omega) (by omega) else span_ok Sd1_0_z7_21 i (by omega) (by omega)))) else (if h3 : i < 104 then (if h4 : i < 96 then (if h5 : i < 92 then span_ok Sd1_0_z7_22 i (by omega) (by omega) else span_ok Sd1_0_z7_23 i (by omega) (by omega)) else (if h5 : i < 100 then span_ok Sd1_0_z7_24 i (by omega) (by omega) else span_ok Sd1_0_z7_25 i (by omega) (by omega))) else (if h4 : i < 112 then (if h5 : i < 108 then span_ok Sd1_0_z7_26 i (by omega) (by omega) else span_ok Sd1_0_z7_27 i (by omega) (by omega)) else (if h5 : i < 116 then span_ok Sd1_0_z7_28 i (by omega) (by omega) else span_ok Sd1_0_z7_29 i (by omega) (by omega)))))) else (if h1 : i < 180 then (if h2 : i < 148 then (if h3 : i < 132 then (if h4 : i < 124 then span_ok Sd1_0_z7_30 i (by omega) (by omega) else (if h5 : i < 128 then span_ok Sd1_0_z7_31 i (by omega) (by omega) else span_ok Sd1_0_z7_32 i (by omega) (by omega))) else (if h4 : i < 140 then (if h5 : i < 136 then span_ok Sd1_0_z7_33 i (by omega) (by omega) else span_ok Sd1_0_z7_34 i (by omega) (by omega)) else (if h5 : i < 144 then span_ok Sd1_0_z7_35 i (by omega) (by omega) else span_ok Sd1_0_z7_36 i (by omega) (by omega)))) else (if h3 : i < 164 then (if h4 : i < 156 then (if h5 : i < 152 then span_ok Sd1_0_z7_37 i (by omega) (by omega) else span_ok Sd1_0_z7_38 i (by omega) (by omega)) else (if h5 : i < 160 then span_ok Sd1_0_z7_39 i (by omega) (by omega) else span_ok Sd1_0_z7_40 i (by omega) (by omega))) else (if h4 : i < 172 then (if h5 : i < 168 then span_ok Sd1_0_z7_41 i (by omega) (by omega) else span_ok Sd1_0_z7_42 i (by omega) (by omega)) else (if h5 : i < 176 then span_ok Sd1_0_z7_43 i (by omega) (by omega) else span_ok Sd1_0_z7_44 i (by omega) (by omega))))) else (if h2 : i < 208 then (if h3 : i < 192 then (if h4 : i < 184 then span_ok Sd1_0_z7_45 i (by omega) (by omega) else (if h5 : i < 188 then span_ok Sd1_0_z7_46 i (by omega) (by omega) else span_ok Sd1_0_z7_47 i (by omega) (by omega))) else (if h4 : i < 200 then (if h5 : i < 196 then span_ok Sd1_0_z7_48 i (by omega) (by omega) else span_ok Sd1_0_z7_49 i (by omega) (by omega)) else (if h5 : i < 204 then span_ok Sd1_0_z7_50 i (by omega) (by omega) else span_ok Sd1_0_z7_51 i (by omega) (by omega)))) else (if h3 : i < 224 then (if h4 : i < 216 then (if h5 : i < 212 then span_ok Sd1_0_z7_52 i (by omega) (by omega) else span_ok Sd1_0_z7_53 i (by omega) (by omega)) else (if h5 : i < 220 then span_ok Sd1_0_z7_54 i (by omega) (by omega) else span_ok Sd1_0_z7_55 i (by omega) (by omega))) else (if h4 : i < 232 then (if h5 : i < 228 then span_ok Sd1_0_z7_56 i (by omega) (by omega) else span_ok Sd1_0_z7_57 i (by omega) (by omega)) else (if h5 : i < 236 then span_ok Sd1_0_z7_58 i (by omega) (by omega) else span_ok Sd1_0_z7_59 i (by omega) (by omega)))))))
theorem Sd1_0_z8_0 : span (Sd1_0_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_0_z8_1 : span (Sd1_0_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_0_z8_2 : span (Sd1_0_Z 8) 4 8 = true := by decide +kernel
theorem Sd1_0_z8_3 : span (Sd1_0_Z 8) 4 12 = true := by decide +kernel
theorem Sd1_0_z8_4 : span (Sd1_0_Z 8) 4 16 = true := by decide +kernel
theorem Sd1_0_z8_5 : span (Sd1_0_Z 8) 4 20 = true := by decide +kernel
theorem Sd1_0_z8_6 : span (Sd1_0_Z 8) 4 24 = true := by decide +kernel
theorem Sd1_0_z8_7 : span (Sd1_0_Z 8) 4 28 = true := by decide +kernel
theorem Sd1_0_z8_8 : span (Sd1_0_Z 8) 4 32 = true := by decide +kernel
theorem Sd1_0_z8_9 : span (Sd1_0_Z 8) 4 36 = true := by decide +kernel
theorem Sd1_0_z8_10 : span (Sd1_0_Z 8) 4 40 = true := by decide +kernel
theorem Sd1_0_z8_11 : span (Sd1_0_Z 8) 4 44 = true := by decide +kernel
theorem Sd1_0_z8_12 : span (Sd1_0_Z 8) 4 48 = true := by decide +kernel
theorem Sd1_0_z8_13 : span (Sd1_0_Z 8) 4 52 = true := by decide +kernel
theorem Sd1_0_z8_14 : span (Sd1_0_Z 8) 4 56 = true := by decide +kernel
theorem Sd1_0_z8_15 : span (Sd1_0_Z 8) 4 60 = true := by decide +kernel
theorem Sd1_0_z8_16 : span (Sd1_0_Z 8) 4 64 = true := by decide +kernel
theorem Sd1_0_z8_17 : span (Sd1_0_Z 8) 4 68 = true := by decide +kernel
theorem Sd1_0_z8_18 : span (Sd1_0_Z 8) 4 72 = true := by decide +kernel
theorem Sd1_0_z8_19 : span (Sd1_0_Z 8) 4 76 = true := by decide +kernel
theorem Sd1_0_z8_20 : span (Sd1_0_Z 8) 4 80 = true := by decide +kernel
theorem Sd1_0_z8_21 : span (Sd1_0_Z 8) 4 84 = true := by decide +kernel
theorem Sd1_0_z8_22 : span (Sd1_0_Z 8) 4 88 = true := by decide +kernel
theorem Sd1_0_z8_23 : span (Sd1_0_Z 8) 4 92 = true := by decide +kernel
theorem Sd1_0_z8_24 : span (Sd1_0_Z 8) 4 96 = true := by decide +kernel
theorem Sd1_0_z8_25 : span (Sd1_0_Z 8) 2 100 = true := by decide +kernel
theorem Sd1_0_z8 : ∀ i, 0 ≤ i → i < 102 → Sd1_0_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 52 then (if h1 : i < 24 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok Sd1_0_z8_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok Sd1_0_z8_1 i (by omega) (by omega) else span_ok Sd1_0_z8_2 i (by omega) (by omega))) else (if h3 : i < 16 then span_ok Sd1_0_z8_3 i (by omega) (by omega) else (if h4 : i < 20 then span_ok Sd1_0_z8_4 i (by omega) (by omega) else span_ok Sd1_0_z8_5 i (by omega) (by omega)))) else (if h2 : i < 36 then (if h3 : i < 28 then span_ok Sd1_0_z8_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok Sd1_0_z8_7 i (by omega) (by omega) else span_ok Sd1_0_z8_8 i (by omega) (by omega))) else (if h3 : i < 44 then (if h4 : i < 40 then span_ok Sd1_0_z8_9 i (by omega) (by omega) else span_ok Sd1_0_z8_10 i (by omega) (by omega)) else (if h4 : i < 48 then span_ok Sd1_0_z8_11 i (by omega) (by omega) else span_ok Sd1_0_z8_12 i (by omega) (by omega))))) else (if h1 : i < 76 then (if h2 : i < 64 then (if h3 : i < 56 then span_ok Sd1_0_z8_13 i (by omega) (by omega) else (if h4 : i < 60 then span_ok Sd1_0_z8_14 i (by omega) (by omega) else span_ok Sd1_0_z8_15 i (by omega) (by omega))) else (if h3 : i < 68 then span_ok Sd1_0_z8_16 i (by omega) (by omega) else (if h4 : i < 72 then span_ok Sd1_0_z8_17 i (by omega) (by omega) else span_ok Sd1_0_z8_18 i (by omega) (by omega)))) else (if h2 : i < 88 then (if h3 : i < 80 then span_ok Sd1_0_z8_19 i (by omega) (by omega) else (if h4 : i < 84 then span_ok Sd1_0_z8_20 i (by omega) (by omega) else span_ok Sd1_0_z8_21 i (by omega) (by omega))) else (if h3 : i < 96 then (if h4 : i < 92 then span_ok Sd1_0_z8_22 i (by omega) (by omega) else span_ok Sd1_0_z8_23 i (by omega) (by omega)) else (if h4 : i < 100 then span_ok Sd1_0_z8_24 i (by omega) (by omega) else span_ok Sd1_0_z8_25 i (by omega) (by omega))))))
theorem Sd1_0_z9_0 : span (Sd1_0_Z 9) 4 0 = true := by decide +kernel
theorem Sd1_0_z9_1 : span (Sd1_0_Z 9) 4 4 = true := by decide +kernel
theorem Sd1_0_z9_2 : span (Sd1_0_Z 9) 4 8 = true := by decide +kernel
theorem Sd1_0_z9_3 : span (Sd1_0_Z 9) 4 12 = true := by decide +kernel
theorem Sd1_0_z9 : ∀ i, 0 ≤ i → i < 16 → Sd1_0_Z 9 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_0_z9_0 i (by omega) (by omega) else span_ok Sd1_0_z9_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_0_z9_2 i (by omega) (by omega) else span_ok Sd1_0_z9_3 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z10 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 10 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 10) 1 0 = true)
theorem Sd1_0_checked (s : Nat) (hs : s ≤ 10) : ∀ i < Sd1_0_NN s, Sd1_0_Z s i = true := by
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
  · exact fun i hi => Sd1_0_z10 i (Nat.zero_le i) hi
def Sd1_0_RootG (s : Nat) : Bool :=
  scr dom_d1_0 Sd1_0_goalM s Sd1_0_pool6G Sd1_0_xsM || Sd1_0_cutHit s (Sd1_0_ori Sd1_0_xsM) || found Sd1_0_SS Sd1_0_NN Sd1_0_idx s (Sd1_0_ori Sd1_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_rootChecked : span Sd1_0_RootG 6 5 = true := by decide +kernel
theorem Sd1_0_proper_failG : ∀ zs ∈ Sd1_0_xsM.sublists, zs ≠ Sd1_0_xsM → unorientedCov Sd1_0_pairsG zs = false := by decide +kernel
theorem Sd1_0_noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_d1_0 Sd1_0_goalM s Sd1_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_0_rootChecked s hmin (by omega)
  unfold Sd1_0_RootG at hr
  rw [scr_no Sd1_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_0_cutHit_sound hcut (Sd1_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_0_SD_eq (by decide +kernel) Sd1_0_ori_ok Sd1_0_cutHitH_sound Sd1_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_0_ori_ok h))
theorem Sd1_0_noCircuit : Lower dom_d1_0 roots_d1_0 goalT 11 :=
  noCircuit_gen (cap := 10) (pairs := Sd1_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_0_proper_failG Sd1_0_noRunFull
theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 11 := Sd1_0_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 12 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 80, 81)] (by decide +kernel) (by decide +kernel) low_d1_0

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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 12 ≤ t :=
  lower_to_circuitN fn goalT 12 hTN (by unfold IsConst; decide +kernel) low_127

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_113209__k12_aux

theorem PEqualNP.Outside.V_meta_113209__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351175188459013682495488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351175188459013682495488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113209__k12_aux.upper, PEqualNP.Outside.V_meta_113209__k12_aux.lower⟩
