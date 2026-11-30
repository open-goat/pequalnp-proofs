import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112628__k11_aux

def tabT : ℕ := 0xffffe0c0fc00c000 * 2 ^ 64 + 0xa000a00000000000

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

def dom_d71_69 : Nat := (2314885530818453536 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d71_69 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd71_69_pairsG : List (Nat × Nat) := [(77, 93), (77, 109), (85, 93), (85, 117), (101, 109), (101, 117)]
set_option maxRecDepth 100000 in
def Sd71_69_r1sG : List Nat := [77, 77, 85, 85, 101, 101]
set_option maxRecDepth 100000 in
def Sd71_69_r2sG : List Nat := [93, 109, 93, 117, 109, 117]
def Sd71_69_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd71_69_pool6G : List Nat := []
def Sd71_69_xsM : List Nat := roots_d71_69.map (· &&& dom_d71_69)
def Sd71_69_goalM : Nat := goalT &&& dom_d71_69
def Sd71_69_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd71_69_dictT : Nat → List Nat
  | 0 => [(2305878194122661888 * 18446744073709551616 + 0), (2314850209007403008 * 18446744073709551616 + 0), (2314885530279477248 * 18446744073709551616 + 0)]
  | _ => []
def Sd71_69_wireAt (i : Nat) : Nat := (Sd71_69_dictT (i / 64)).getD (i % 64) 0
def Sd71_69_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd71_69_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd71_69_stT : Nat → Nat → List (List Nat)
  | 2 => Sd71_69_stT_L2
  | 3 => Sd71_69_stT_L3
  | _ => fun _ => []
def Sd71_69_SS (s j : Nat) : List Nat := ((Sd71_69_stT s (j / 64)).getD (j % 64) []).map Sd71_69_wireAt
def Sd71_69_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd71_69_SS s j).map (fun w => (w, projBit Sd71_69_r1sG w, projBit Sd71_69_r2sG w))
theorem Sd71_69_SD_eq (s j : Nat) :
    Sd71_69_SD s j = (Sd71_69_SS s j).map (fun w => (w, projBit Sd71_69_r1sG w, projBit Sd71_69_r2sG w)) := rfl
def Sd71_69_htAt (s i : Nat) : Nat := hk 0 (Sd71_69_SS s i)
def Sd71_69_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd71_69_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd71_69_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd71_69_btT : Nat → Nat → List Nat
  | 2 => Sd71_69_btT_L2
  | 3 => Sd71_69_btT_L3
  | _ => fun _ => []
def Sd71_69_btAt (s b : Nat) : Nat := (Sd71_69_btT s (b / 64)).getD (b % 64) 0
def Sd71_69_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd71_69_htAt s) (Sd71_69_NN s) h1 4 (Sd71_69_btAt s (h1 % Sd71_69_BM s))
def Sd71_69_idx (s : Nat) (zs : List Nat) : Nat := Sd71_69_idxH s (hk 0 zs)
def Sd71_69_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd71_69_CM : Nat → Nat
  | _ => 1
def Sd71_69_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd71_69_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd71_69_cbAt (s b : Nat) : Nat := (Sd71_69_cbT s (b / 64)).getD (b % 64) 0
def Sd71_69_cpAt (s i : Nat) : Nat := (Sd71_69_cpT s (i / 64)).getD (i % 64) 0
def Sd71_69_cvAt (k : Nat) : Nat :=
  let e := (Sd71_69_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd71_69_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd71_69_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd71_69_cpAt s) (fun k => Sd71_69_checkCutByIdx s ws (Sd71_69_cvAt k)) (h1 / Sd71_69_CM s) 12
    (Sd71_69_cbAt s (h1 % Sd71_69_CM s)) (Sd71_69_cbAt s (h1 % Sd71_69_CM s + 1))
def Sd71_69_cutHit (s : Nat) (ws : List Nat) : Bool := Sd71_69_cutHitH s (hk 0 ws) ws
theorem Sd71_69_cutHitH_sound {u ys} (h : Sd71_69_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d71_69 Sd71_69_goalM u ys := by
  unfold Sd71_69_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd71_69_checkCutByIdx u ys (Sd71_69_cvAt k) = true := hk1
  unfold Sd71_69_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd71_69_cutHit_sound {u ys} (h : Sd71_69_cutHit u ys = true) : ¬ RunD dom_d71_69 Sd71_69_goalM u ys := Sd71_69_cutHitH_sound h
def Sd71_69_symsG : List (List (Nat × Nat)) := []
theorem Sd71_69_symsG_ok : Sd71_69_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d71_69 == dom_d71_69) && (applyMoves ms Sd71_69_goalM == Sd71_69_goalM)) = true := by decide +kernel
def Sd71_69_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd71_69_xsG : List Nat := [(2305878194122661888 * 18446744073709551616 + 0), (2314850209007403008 * 18446744073709551616 + 0), (2314885530279477248 * 18446744073709551616 + 0)]
def Sd71_69_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd71_69_symsG cz (hk 0 cz)
def Sd71_69_oriC (zs : List Nat) : List Nat := capply dom_d71_69 Sd71_69_goalM (csel (ckeys Sd71_69_xsG Sd71_69_goalM zs) Sd71_69_netG) zs
def Sd71_69_ori (zs : List Nat) : List Nat := Sd71_69_oriP (Sd71_69_oriC zs)
theorem Sd71_69_ori_ok {u ys} (h : RunD dom_d71_69 Sd71_69_goalM u ys) : RunD dom_d71_69 Sd71_69_goalM u (Sd71_69_ori ys) :=
  pickMin_runD 0 (Sd71_69_oriC ys) (capply_runD (csel (ckeys Sd71_69_xsG Sd71_69_goalM ys) Sd71_69_netG) ys h) Sd71_69_symsG (Sd71_69_oriC ys) (hk 0 (Sd71_69_oriC ys)) Sd71_69_symsG_ok (capply_runD (csel (ckeys Sd71_69_xsG Sd71_69_goalM ys) Sd71_69_netG) ys h)
def Sd71_69_Z (s : Nat) := bar dom_d71_69 Sd71_69_goalM Sd71_69_pairsG Sd71_69_r1sG Sd71_69_r2sG Sd71_69_mpG Sd71_69_SD Sd71_69_SS Sd71_69_NN Sd71_69_htAt Sd71_69_idxH Sd71_69_ori 0 Sd71_69_pool6G Sd71_69_cutHitH s
theorem Sd71_69_z0 : ∀ i, 0 ≤ i → i < 0 → Sd71_69_Z 0 i = true := by omega
theorem Sd71_69_z1 : ∀ i, 0 ≤ i → i < 0 → Sd71_69_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_69_z2 : ∀ i, 0 ≤ i → i < 1 → Sd71_69_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd71_69_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_69_z3 : ∀ i, 0 ≤ i → i < 1 → Sd71_69_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd71_69_Z 3) 1 0 = true)
theorem Sd71_69_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd71_69_NN s, Sd71_69_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd71_69_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_69_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_69_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_69_z3 i (Nat.zero_le i) hi
def Sd71_69_RootG (s : Nat) : Bool :=
  scr dom_d71_69 Sd71_69_goalM s Sd71_69_pool6G Sd71_69_xsM || Sd71_69_cutHit s (Sd71_69_ori Sd71_69_xsM) || found Sd71_69_SS Sd71_69_NN Sd71_69_idx s (Sd71_69_ori Sd71_69_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_69_rootChecked : span Sd71_69_RootG 2 2 = true := by decide +kernel
theorem Sd71_69_proper_failG : ∀ zs ∈ Sd71_69_xsM.sublists, zs ≠ Sd71_69_xsM → unorientedCov Sd71_69_pairsG zs = false := by decide +kernel
theorem Sd71_69_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d71_69 Sd71_69_goalM s Sd71_69_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd71_69_rootChecked s hmin (by omega)
  unfold Sd71_69_RootG at hr
  rw [scr_no Sd71_69_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd71_69_cutHit_sound hcut (Sd71_69_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd71_69_SD_eq (by decide +kernel) Sd71_69_ori_ok Sd71_69_cutHitH_sound Sd71_69_checked s hs _ hf.1 (Run.perm hf.2 (Sd71_69_ori_ok h))
theorem Sd71_69_noCircuit : Lower dom_d71_69 roots_d71_69 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd71_69_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd71_69_proper_failG Sd71_69_noRunFull
theorem low_d71_69 : Lower dom_d71_69 roots_d71_69 goalT 4 := Sd71_69_noCircuit

def dom_d67_65 : Nat := (2459565876494606882 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_65 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_65 : Lower dom_d67_65 roots_d67_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 0), 89, 93)] (by decide +kernel) (by decide +kernel) low_d71_69

def dom_d75_73 : Nat := (2449995581255328256 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d75_73 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_73 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d75_73 : Lower dom_d71_69 roots_d71_69 (applyMoves isoMv_d75_73 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_69
theorem low_d75_73 : Lower dom_d75_73 roots_d75_73 goalT 4 :=
  lower_iso isoMv_d75_73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_73

def dom_d73_73 : Nat := (12249977906276641280 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d73_73 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d73_73 : Lower dom_d73_73 roots_d73_73 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982325021313024 * 18446744073709551616 + 0), 77, 79)] (by decide +kernel) (by decide +kernel) low_d75_73

def dom_d69_69 : Nat := (11574427654092267680 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_69 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_69 : Lower dom_d69_69 roots_d69_69 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 0), 77, 79)] (by decide +kernel) (by decide +kernel) low_d71_69

def dom_d85_69 : Nat := (176609055252640 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d85_69 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def isoMv_d85_69 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d85_69 : Lower dom_d71_69 roots_d71_69 (applyMoves isoMv_d85_69 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_69
theorem low_d85_69 : Lower dom_d85_69 roots_d85_69 goalT 4 :=
  lower_iso isoMv_d85_69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d85_69

def dom_d81_65 : Nat := (187647121205930 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d81_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d81_65 : Lower dom_d81_65 roots_d81_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((176609055252640 * 18446744073709551616 + 0), 75, 79)] (by decide +kernel) (by decide +kernel) low_d85_69

def dom_d105_73 : Nat := (2852170240 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d105_73 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def isoMv_d105_73 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((3435973836 * 18446744073709551616 + 3435973836), 30)]
theorem lowT_d105_73 : Lower dom_d71_69 roots_d71_69 (applyMoves isoMv_d105_73 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_69
theorem low_d105_73 : Lower dom_d105_73 roots_d105_73 goalT 4 :=
  lower_iso isoMv_d105_73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d105_73

def dom_d97_65 : Nat := (2863311530 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d97_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d97_65 : Lower dom_d97_65 roots_d97_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2852170240 * 18446744073709551616 + 0), 71, 79)] (by decide +kernel) (by decide +kernel) low_d105_73

def dom_d65_65 : Nat := (12297829382473034410 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d65_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd65_65_pairsG : List (Nat × Nat) := [(71, 79), (71, 103), (75, 79), (75, 91), (77, 79), (77, 93), (77, 109), (81, 113), (83, 91), (83, 115), (85, 93), (85, 117), (87, 95), (87, 119), (89, 91), (89, 93), (89, 121), (97, 113), (99, 103), (99, 115), (101, 103), (101, 109), (101, 117), (105, 109), (105, 121), (107, 111), (107, 123)]
set_option maxRecDepth 100000 in
def Sd65_65_r1sG : List Nat := [71, 71, 75, 75, 77, 77, 77, 81, 83, 83, 85, 85, 87, 87, 89, 89, 89, 97, 99, 99, 101, 101, 101, 105, 105, 107, 107]
set_option maxRecDepth 100000 in
def Sd65_65_r2sG : List Nat := [79, 103, 79, 91, 79, 93, 109, 113, 91, 115, 93, 117, 95, 119, 91, 93, 121, 113, 103, 115, 103, 109, 117, 109, 121, 111, 123]
def Sd65_65_mpG : Nat := 2 ^ 27 - 1
set_option maxRecDepth 100000 in
def Sd65_65_pool6G : List Nat := []
def Sd65_65_xsM : List Nat := roots_d65_65.map (· &&& dom_d65_65)
def Sd65_65_goalM : Nat := goalT &&& dom_d65_65
def Sd65_65_NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 7
  | 7 => 1
  | _ => 0
def Sd65_65_dictT : Nat → List Nat
  | 0 => [(9838263505978427528 * 18446744073709551616 + 0), (11574427654092259456 * 18446744073709551616 + 0), (12249977906276641280 * 18446744073709551616 + 0), (12297641735351828480 * 18446744073709551616 + 0), (12297829379609722880 * 18446744073709551616 + 0), (768438411859724970 * 18446744073709551616 + 0), (11574427654092267680 * 18446744073709551616 + 0), (2863311530 * 18446744073709551616 + 0), (723401728380766730 * 18446744073709551616 + 0), (12297829382473025672 * 18446744073709551616 + 0), (43690 * 18446744073709551616 + 0), (187647121205930 * 18446744073709551616 + 0), (572662306 * 18446744073709551616 + 0), (12297791853048793224 * 18446744073709551616 + 0), (12297829381900372104 * 18446744073709551616 + 0), (47851476196393130 * 18446744073709551616 + 0), (2459565876494606882 * 18446744073709551616 + 0), (11529390970613309440 * 18446744073709551616 + 0), (12297829382472990720 * 18446744073709551616 + 0)]
  | _ => []
def Sd65_65_wireAt (i : Nat) : Nat := (Sd65_65_dictT (i / 64)).getD (i % 64) 0
def Sd65_65_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd65_65_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 0, 6, 2, 3, 4], [7, 8, 0, 2, 3], [0, 6, 2, 3, 4, 9], [10, 0, 6, 2, 3, 4], [7, 11, 0, 6, 2], [12, 0, 6, 2, 3, 4], [6, 2, 3, 13, 4, 14], [15, 8, 0, 3, 4], [11, 16, 6, 2, 4]]
  | _ => []
def Sd65_65_stT_L6 : Nat → List (List Nat)
  | 0 => [[16, 6, 2, 3, 4], [7, 0, 6, 2, 3], [0, 17, 6, 2, 3, 4], [0, 6, 2, 3, 4, 18], [15, 0, 6, 3, 4], [0, 6, 2, 3, 4], [0, 6, 2, 3, 13, 4]]
  | _ => []
def Sd65_65_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 6, 2, 3, 4]]
  | _ => []
def Sd65_65_stT : Nat → Nat → List (List Nat)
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
  | 4 => 2
  | 5 => 14
  | 6 => 11
  | 7 => 2
  | _ => 1
def Sd65_65_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd65_65_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 3, 3, 3, 4, 5, 6, 8, 8, 8, 9]
  | _ => []
def Sd65_65_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 5, 5, 6, 6, 6, 6, 6]
  | _ => []
def Sd65_65_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd65_65_btT : Nat → Nat → List Nat
  | 4 => Sd65_65_btT_L4
  | 5 => Sd65_65_btT_L5
  | 6 => Sd65_65_btT_L6
  | 7 => Sd65_65_btT_L7
  | _ => fun _ => []
def Sd65_65_btAt (s b : Nat) : Nat := (Sd65_65_btT s (b / 64)).getD (b % 64) 0
def Sd65_65_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd65_65_htAt s) (Sd65_65_NN s) h1 4 (Sd65_65_btAt s (h1 % Sd65_65_BM s))
def Sd65_65_idx (s : Nat) (zs : List Nat) : Nat := Sd65_65_idxH s (hk 0 zs)
def Sd65_65_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (3, 0), (4, 0), (790785, 0), (1, 0), (5, 0), (2, 0), (16640, 0), (6, 0), (7, 0), (540932, 0)]
  | _ => []
def Sd65_65_CM : Nat → Nat
  | 4 => 2
  | 5 => 24
  | 6 => 7
  | _ => 1
def Sd65_65_cpT_L4 : Nat → List Nat
  | 0 => [4782011121664, 30481783914497, 46123779293186]
  | _ => []
def Sd65_65_cpT_L5 : Nat → List Nat
  | 0 => [5814774661124, 7102393417732, 820611710976, 2023590592512, 3069005332481, 394449584128, 1287145521156, 3386055000068, 7869668982792, 3696368943109, 4565590933505, 5786129596416, 9291963760640, 5017220808709, 6234464780292, 1023151570950, 609614233600, 10962112348166, 2335700615173, 2388939505664, 7583546671108, 1349390761984, 5755041939457, 1637756174344, 1948172812290, 1962777378816, 2219920588810, 8395733401600, 3885510361094, 398500888576, 987564474373, 1472359497729, 8315428274180, 11585438547972, 455262732291, 725243133956, 1638407602185, 5625284591616, 6732037029891, 7508660256769, 4578649440260, 9728134414336, 4776588345345, 1394925436935, 2903125721094, 428260917249]
  | _ => []
def Sd65_65_cpT_L6 : Nat → List Nat
  | 0 => [2486548037636, 8190649827328, 37584385277953, 5048089837569, 6729522544640, 13321749921798, 3507948290054, 6938024869892, 19838158635008, 39721503686660, 15698226774017, 25743978135553]
  | _ => []
def Sd65_65_cpT : Nat → Nat → List Nat
  | 4 => Sd65_65_cpT_L4
  | 5 => Sd65_65_cpT_L5
  | 6 => Sd65_65_cpT_L6
  | _ => fun _ => []
def Sd65_65_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 3]
  | _ => []
def Sd65_65_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 9, 11, 11, 13, 15, 16, 18, 21, 23, 28, 29, 29, 34, 36, 37, 40, 42, 43, 45, 45, 46]
  | _ => []
def Sd65_65_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 6, 6, 8, 9, 10, 12]
  | _ => []
def Sd65_65_cbT : Nat → Nat → List Nat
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
  | 0 => checkCutEntry dom_d67_65 roots_d67_65 5 s ws hint
  | 1 => checkCutEntry dom_d73_73 roots_d73_73 5 s ws hint
  | 2 => checkCutEntry dom_d69_69 roots_d69_69 5 s ws hint
  | 3 => checkCutEntry dom_d81_65 roots_d81_65 5 s ws hint
  | 4 => checkCutEntry dom_d97_65 roots_d97_65 5 s ws hint
  | 5 => checkCutEntry dom_d75_73 roots_d75_73 4 s ws hint
  | 6 => checkCutEntry dom_d85_69 roots_d85_69 4 s ws hint
  | 7 => checkCutEntry dom_d105_73 roots_d105_73 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_73 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_69 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_73 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d85_69 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d105_73 _ hc
  · contradiction
theorem Sd65_65_cutHit_sound {u ys} (h : Sd65_65_cutHit u ys = true) : ¬ RunD dom_d65_65 Sd65_65_goalM u ys := Sd65_65_cutHitH_sound h
def Sd65_65_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd65_65_symsG_ok : Sd65_65_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d65_65 == dom_d65_65) && (applyMoves ms Sd65_65_goalM == Sd65_65_goalM)) = true := by decide +kernel
def Sd65_65_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd65_65_xsG : List Nat := []
def Sd65_65_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd65_65_symsG cz (hk 0 cz)
def Sd65_65_oriC (zs : List Nat) : List Nat := capply dom_d65_65 Sd65_65_goalM (csel (ckeys Sd65_65_xsG Sd65_65_goalM zs) Sd65_65_netG) zs
def Sd65_65_ori (zs : List Nat) : List Nat := Sd65_65_oriP (Sd65_65_oriC zs)
theorem Sd65_65_ori_ok {u ys} (h : RunD dom_d65_65 Sd65_65_goalM u ys) : RunD dom_d65_65 Sd65_65_goalM u (Sd65_65_ori ys) :=
  pickMin_runD 0 (Sd65_65_oriC ys) (capply_runD (csel (ckeys Sd65_65_xsG Sd65_65_goalM ys) Sd65_65_netG) ys h) Sd65_65_symsG (Sd65_65_oriC ys) (hk 0 (Sd65_65_oriC ys)) Sd65_65_symsG_ok (capply_runD (csel (ckeys Sd65_65_xsG Sd65_65_goalM ys) Sd65_65_netG) ys h)
def Sd65_65_Z (s : Nat) := bar dom_d65_65 Sd65_65_goalM Sd65_65_pairsG Sd65_65_r1sG Sd65_65_r2sG Sd65_65_mpG Sd65_65_SD Sd65_65_SS Sd65_65_NN Sd65_65_htAt Sd65_65_idxH Sd65_65_ori 0 Sd65_65_pool6G Sd65_65_cutHitH s
theorem Sd65_65_z0 : ∀ i, 0 ≤ i → i < 0 → Sd65_65_Z 0 i = true := by omega
theorem Sd65_65_z1 : ∀ i, 0 ≤ i → i < 0 → Sd65_65_Z 1 i = true := by omega
theorem Sd65_65_z2 : ∀ i, 0 ≤ i → i < 0 → Sd65_65_Z 2 i = true := by omega
theorem Sd65_65_z3 : ∀ i, 0 ≤ i → i < 0 → Sd65_65_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_65_z4 : ∀ i, 0 ≤ i → i < 1 → Sd65_65_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd65_65_Z 4) 1 0 = true)
theorem Sd65_65_z5_0 : span (Sd65_65_Z 5) 4 0 = true := by decide +kernel
theorem Sd65_65_z5_1 : span (Sd65_65_Z 5) 4 4 = true := by decide +kernel
theorem Sd65_65_z5_2 : span (Sd65_65_Z 5) 1 8 = true := by decide +kernel
theorem Sd65_65_z5 : ∀ i, 0 ≤ i → i < 9 → Sd65_65_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd65_65_z5_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd65_65_z5_1 i (by omega) (by omega) else span_ok Sd65_65_z5_2 i (by omega) (by omega)))
theorem Sd65_65_z6_0 : span (Sd65_65_Z 6) 4 0 = true := by decide +kernel
theorem Sd65_65_z6_1 : span (Sd65_65_Z 6) 3 4 = true := by decide +kernel
theorem Sd65_65_z6 : ∀ i, 0 ≤ i → i < 7 → Sd65_65_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd65_65_z6_0 i (by omega) (by omega) else span_ok Sd65_65_z6_1 i (by omega) (by omega))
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

def dom_d23_7 : Nat := (141287244202112 * 18446744073709551616 + 141287244202112)
set_option maxRecDepth 100000 in
def roots_d23_7 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_7 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (14757395258967641292, 62), ((3435973836 * 18446744073709551616 + 3435973836), 30), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d23_7 : Lower dom_d71_69 roots_d71_69 (applyMoves isoMv_d23_7 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_69
theorem low_d23_7 : Lower dom_d23_7 roots_d23_7 goalT 4 :=
  lower_iso isoMv_d23_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_7

def dom_d19_3 : Nat := (150117696964744 * 18446744073709551616 + 150117696964744)
set_option maxRecDepth 100000 in
def roots_d19_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_3 : Lower dom_d19_3 roots_d19_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((141287244202112 * 18446744073709551616 + 141287244202112), 43, 47)] (by decide +kernel) (by decide +kernel) low_d23_7

def dom_d35_35 : Nat := (9838263503687778304 * 18446744073709551616 + 9838263503687778304)
set_option maxRecDepth 100000 in
def roots_d35_35 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd35_35_pairsG : List (Nat × Nat) := [(39, 47), (39, 103), (43, 47), (51, 115), (55, 63), (55, 119), (59, 63), (59, 123), (99, 103), (99, 115), (107, 111), (107, 123)]
set_option maxRecDepth 100000 in
def Sd35_35_r1sG : List Nat := [39, 39, 43, 51, 55, 55, 59, 59, 99, 99, 107, 107]
set_option maxRecDepth 100000 in
def Sd35_35_r2sG : List Nat := [47, 103, 47, 115, 63, 119, 63, 123, 103, 115, 111, 123]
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

def dom_d11_11 : Nat := (9799982325021313024 * 18446744073709551616 + 9799982325021313024)
set_option maxRecDepth 100000 in
def roots_d11_11 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d11_11 : List (Nat × Nat) := [((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d11_11 : Lower dom_d35_35 roots_d35_35 (applyMoves isoMv_d11_11 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d35_35
theorem low_d11_11 : Lower dom_d11_11 roots_d11_11 goalT 4 :=
  lower_iso isoMv_d11_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d11_11

def dom_d23_23 : Nat := (9259400836029612032 * 18446744073709551616 + 9259400836029612032)
set_option maxRecDepth 100000 in
def roots_d23_23 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd23_23_pairsG : List (Nat × Nat) := [(31, 63), (31, 95), (55, 63), (55, 119), (87, 95), (87, 119)]
set_option maxRecDepth 100000 in
def Sd23_23_r1sG : List Nat := [31, 31, 55, 55, 87, 87]
set_option maxRecDepth 100000 in
def Sd23_23_r2sG : List Nat := [63, 95, 63, 119, 95, 119]
def Sd23_23_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd23_23_pool6G : List Nat := []
def Sd23_23_xsM : List Nat := roots_d23_23.map (· &&& dom_d23_23)
def Sd23_23_goalM : Nat := goalT &&& dom_d23_23
def Sd23_23_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd23_23_dictT : Nat → List Nat
  | 0 => [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (9259400833873739776 * 18446744073709551616 + 9259400833873739776), (9259400836029612032 * 18446744073709551616 + 0)]
  | _ => []
def Sd23_23_wireAt (i : Nat) : Nat := (Sd23_23_dictT (i / 64)).getD (i % 64) 0
def Sd23_23_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_23_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_23_stT : Nat → Nat → List (List Nat)
  | 2 => Sd23_23_stT_L2
  | 3 => Sd23_23_stT_L3
  | _ => fun _ => []
def Sd23_23_SS (s j : Nat) : List Nat := ((Sd23_23_stT s (j / 64)).getD (j % 64) []).map Sd23_23_wireAt
def Sd23_23_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd23_23_SS s j).map (fun w => (w, projBit Sd23_23_r1sG w, projBit Sd23_23_r2sG w))
theorem Sd23_23_SD_eq (s j : Nat) :
    Sd23_23_SD s j = (Sd23_23_SS s j).map (fun w => (w, projBit Sd23_23_r1sG w, projBit Sd23_23_r2sG w)) := rfl
def Sd23_23_htAt (s i : Nat) : Nat := hk 0 (Sd23_23_SS s i)
def Sd23_23_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd23_23_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_23_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd23_23_btT : Nat → Nat → List Nat
  | 2 => Sd23_23_btT_L2
  | 3 => Sd23_23_btT_L3
  | _ => fun _ => []
def Sd23_23_btAt (s b : Nat) : Nat := (Sd23_23_btT s (b / 64)).getD (b % 64) 0
def Sd23_23_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd23_23_htAt s) (Sd23_23_NN s) h1 4 (Sd23_23_btAt s (h1 % Sd23_23_BM s))
def Sd23_23_idx (s : Nat) (zs : List Nat) : Nat := Sd23_23_idxH s (hk 0 zs)
def Sd23_23_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd23_23_CM : Nat → Nat
  | _ => 1
def Sd23_23_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_23_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_23_cbAt (s b : Nat) : Nat := (Sd23_23_cbT s (b / 64)).getD (b % 64) 0
def Sd23_23_cpAt (s i : Nat) : Nat := (Sd23_23_cpT s (i / 64)).getD (i % 64) 0
def Sd23_23_cvAt (k : Nat) : Nat :=
  let e := (Sd23_23_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd23_23_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd23_23_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd23_23_cpAt s) (fun k => Sd23_23_checkCutByIdx s ws (Sd23_23_cvAt k)) (h1 / Sd23_23_CM s) 12
    (Sd23_23_cbAt s (h1 % Sd23_23_CM s)) (Sd23_23_cbAt s (h1 % Sd23_23_CM s + 1))
def Sd23_23_cutHit (s : Nat) (ws : List Nat) : Bool := Sd23_23_cutHitH s (hk 0 ws) ws
theorem Sd23_23_cutHitH_sound {u ys} (h : Sd23_23_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d23_23 Sd23_23_goalM u ys := by
  unfold Sd23_23_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd23_23_checkCutByIdx u ys (Sd23_23_cvAt k) = true := hk1
  unfold Sd23_23_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd23_23_cutHit_sound {u ys} (h : Sd23_23_cutHit u ys = true) : ¬ RunD dom_d23_23 Sd23_23_goalM u ys := Sd23_23_cutHitH_sound h
def Sd23_23_symsG : List (List (Nat × Nat)) := []
theorem Sd23_23_symsG_ok : Sd23_23_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d23_23 == dom_d23_23) && (applyMoves ms Sd23_23_goalM == Sd23_23_goalM)) = true := by decide +kernel
def Sd23_23_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24), (1, 2, 18446744069414584320, 32), (0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd23_23_xsG : List Nat := [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (9259400833873739776 * 18446744073709551616 + 9259400833873739776), (9259400836029612032 * 18446744073709551616 + 0)]
def Sd23_23_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd23_23_symsG cz (hk 0 cz)
def Sd23_23_oriC (zs : List Nat) : List Nat := capply dom_d23_23 Sd23_23_goalM (csel (ckeys Sd23_23_xsG Sd23_23_goalM zs) Sd23_23_netG) zs
def Sd23_23_ori (zs : List Nat) : List Nat := Sd23_23_oriP (Sd23_23_oriC zs)
theorem Sd23_23_ori_ok {u ys} (h : RunD dom_d23_23 Sd23_23_goalM u ys) : RunD dom_d23_23 Sd23_23_goalM u (Sd23_23_ori ys) :=
  pickMin_runD 0 (Sd23_23_oriC ys) (capply_runD (csel (ckeys Sd23_23_xsG Sd23_23_goalM ys) Sd23_23_netG) ys h) Sd23_23_symsG (Sd23_23_oriC ys) (hk 0 (Sd23_23_oriC ys)) Sd23_23_symsG_ok (capply_runD (csel (ckeys Sd23_23_xsG Sd23_23_goalM ys) Sd23_23_netG) ys h)
def Sd23_23_Z (s : Nat) := bar dom_d23_23 Sd23_23_goalM Sd23_23_pairsG Sd23_23_r1sG Sd23_23_r2sG Sd23_23_mpG Sd23_23_SD Sd23_23_SS Sd23_23_NN Sd23_23_htAt Sd23_23_idxH Sd23_23_ori 0 Sd23_23_pool6G Sd23_23_cutHitH s
theorem Sd23_23_z0 : ∀ i, 0 ≤ i → i < 0 → Sd23_23_Z 0 i = true := by omega
theorem Sd23_23_z1 : ∀ i, 0 ≤ i → i < 0 → Sd23_23_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_23_z2 : ∀ i, 0 ≤ i → i < 1 → Sd23_23_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd23_23_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_23_z3 : ∀ i, 0 ≤ i → i < 1 → Sd23_23_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd23_23_Z 3) 1 0 = true)
theorem Sd23_23_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd23_23_NN s, Sd23_23_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd23_23_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_23_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_23_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_23_z3 i (Nat.zero_le i) hi
def Sd23_23_RootG (s : Nat) : Bool :=
  scr dom_d23_23 Sd23_23_goalM s Sd23_23_pool6G Sd23_23_xsM || Sd23_23_cutHit s (Sd23_23_ori Sd23_23_xsM) || found Sd23_23_SS Sd23_23_NN Sd23_23_idx s (Sd23_23_ori Sd23_23_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_23_rootChecked : span Sd23_23_RootG 2 2 = true := by decide +kernel
theorem Sd23_23_proper_failG : ∀ zs ∈ Sd23_23_xsM.sublists, zs ≠ Sd23_23_xsM → unorientedCov Sd23_23_pairsG zs = false := by decide +kernel
theorem Sd23_23_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d23_23 Sd23_23_goalM s Sd23_23_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd23_23_rootChecked s hmin (by omega)
  unfold Sd23_23_RootG at hr
  rw [scr_no Sd23_23_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd23_23_cutHit_sound hcut (Sd23_23_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd23_23_SD_eq (by decide +kernel) Sd23_23_ori_ok Sd23_23_cutHitH_sound Sd23_23_checked s hs _ hf.1 (Run.perm hf.2 (Sd23_23_ori_ok h))
theorem Sd23_23_noCircuit : Lower dom_d23_23 roots_d23_23 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd23_23_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd23_23_proper_failG Sd23_23_noRunFull
theorem low_d23_23 : Lower dom_d23_23 roots_d23_23 goalT 4 := Sd23_23_noCircuit

def dom_d19_19 : Nat := (9838113388281462784 * 18446744073709551616 + 9838113388281462784)
set_option maxRecDepth 100000 in
def roots_d19_19 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_19 : Lower dom_d19_19 roots_d19_19 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259400836029612032 * 18446744073709551616 + 9259400836029612032), 59, 63)] (by decide +kernel) (by decide +kernel) low_d23_23

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_3_pairsG : List (Nat × Nat) := [(15, 47), (15, 79), (27, 91), (31, 63), (31, 95), (39, 47), (39, 103), (43, 47), (51, 115), (55, 63), (55, 119), (59, 63), (59, 123), (71, 79), (71, 103), (75, 79), (75, 91), (83, 91), (83, 115), (87, 95), (87, 119), (99, 103), (99, 115), (107, 111), (107, 123)]
set_option maxRecDepth 100000 in
def Sd3_3_r1sG : List Nat := [15, 15, 27, 31, 31, 39, 39, 43, 51, 55, 55, 59, 59, 71, 71, 75, 75, 83, 83, 87, 87, 99, 99, 107, 107]
set_option maxRecDepth 100000 in
def Sd3_3_r2sG : List Nat := [47, 79, 91, 63, 95, 47, 103, 47, 115, 63, 119, 63, 123, 79, 103, 79, 91, 91, 115, 95, 119, 103, 115, 111, 123]
def Sd3_3_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd3_3_pool6G : List Nat := []
def Sd3_3_xsM : List Nat := roots_d3_3.map (· &&& dom_d3_3)
def Sd3_3_goalM : Nat := goalT &&& dom_d3_3
def Sd3_3_NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd3_3_dictT : Nat → List Nat
  | 0 => [9838263505978427528, (9259542123273814144 * 18446744073709551616 + 9259542123273814144), (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (9838263503687778304 * 18446744073709551616 + 9838263503687778304), (9838263505978427528 * 18446744073709551616 + 0), (9799982322739576832 * 18446744073709551616 + 9799982322739576832), (9799982325021313024 * 18446744073709551616 + 0), (38281180957114504 * 18446744073709551616 + 38281180957114504)]
  | _ => []
def Sd3_3_wireAt (i : Nat) : Nat := (Sd3_3_dictT (i / 64)).getD (i % 64) 0
def Sd3_3_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [1, 6, 2, 3, 4, 5], [0, 1, 2, 3, 4], [1, 7, 2, 3, 4, 5], [8, 1, 3, 4, 5]]
  | _ => []
def Sd3_3_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd3_3_stT : Nat → Nat → List (List Nat)
  | 5 => Sd3_3_stT_L5
  | 6 => Sd3_3_stT_L6
  | _ => fun _ => []
def Sd3_3_SS (s j : Nat) : List Nat := ((Sd3_3_stT s (j / 64)).getD (j % 64) []).map Sd3_3_wireAt
def Sd3_3_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_3_SS s j).map (fun w => (w, projBit Sd3_3_r1sG w, projBit Sd3_3_r2sG w))
theorem Sd3_3_SD_eq (s j : Nat) :
    Sd3_3_SD s j = (Sd3_3_SS s j).map (fun w => (w, projBit Sd3_3_r1sG w, projBit Sd3_3_r2sG w)) := rfl
def Sd3_3_htAt (s i : Nat) : Nat := hk 0 (Sd3_3_SS s i)
def Sd3_3_BM : Nat → Nat
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd3_3_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 4, 5]
  | _ => []
def Sd3_3_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_3_btT : Nat → Nat → List Nat
  | 5 => Sd3_3_btT_L5
  | 6 => Sd3_3_btT_L6
  | _ => fun _ => []
def Sd3_3_btAt (s b : Nat) : Nat := (Sd3_3_btT s (b / 64)).getD (b % 64) 0
def Sd3_3_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_3_htAt s) (Sd3_3_NN s) h1 4 (Sd3_3_btAt s (h1 % Sd3_3_BM s))
def Sd3_3_idx (s : Nat) (zs : List Nat) : Nat := Sd3_3_idxH s (hk 0 zs)
def Sd3_3_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (0, 0), (4, 0), (2, 0), (1, 0)]
  | _ => []
def Sd3_3_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd3_3_cpT_L4 : Nat → List Nat
  | 0 => [427003543552, 60736844464128, 92282135379970, 30456943869953, 92908770623491]
  | _ => []
def Sd3_3_cpT_L5 : Nat → List Nat
  | 0 => [12544039518209, 1953490075649, 8100228431876, 9467167703041, 8306439225345, 13603027484676, 9208642207745, 6318363246595, 12801412497412, 20454802128897, 3211850350596, 6131770392577, 8979873267713, 3940723261441, 22310210240515, 134978535425, 8887001350148, 11719406059524, 13547173117956, 5139064029187]
  | _ => []
def Sd3_3_cpT : Nat → Nat → List Nat
  | 4 => Sd3_3_cpT_L4
  | 5 => Sd3_3_cpT_L5
  | _ => fun _ => []
def Sd3_3_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 5, 5]
  | _ => []
def Sd3_3_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 4, 6, 7, 10, 13, 15, 16, 19, 20]
  | _ => []
def Sd3_3_cbT : Nat → Nat → List Nat
  | 4 => Sd3_3_cbT_L4
  | 5 => Sd3_3_cbT_L5
  | _ => fun _ => []
def Sd3_3_cbAt (s b : Nat) : Nat := (Sd3_3_cbT s (b / 64)).getD (b % 64) 0
def Sd3_3_cpAt (s i : Nat) : Nat := (Sd3_3_cpT s (i / 64)).getD (i % 64) 0
def Sd3_3_cvAt (k : Nat) : Nat :=
  let e := (Sd3_3_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_3_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_3 roots_d19_3 5 s ws hint
  | 1 => checkCutEntry dom_d23_7 roots_d23_7 4 s ws hint
  | 2 => checkCutEntry dom_d35_35 roots_d35_35 4 s ws hint
  | 3 => checkCutEntry dom_d11_11 roots_d11_11 4 s ws hint
  | 4 => checkCutEntry dom_d19_19 roots_d19_19 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · contradiction
theorem Sd3_3_cutHit_sound {u ys} (h : Sd3_3_cutHit u ys = true) : ¬ RunD dom_d3_3 Sd3_3_goalM u ys := Sd3_3_cutHitH_sound h
def Sd3_3_symsG : List (List (Nat × Nat)) := []
theorem Sd3_3_symsG_ok : Sd3_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_3 == dom_d3_3) && (applyMoves ms Sd3_3_goalM == Sd3_3_goalM)) = true := by decide +kernel
def Sd3_3_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd3_3_xsG : List Nat := [(9799982325021313024 * 18446744073709551616 + 9799982325021313024), (9838263503687778304 * 18446744073709551616 + 9838263503687778304)]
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
theorem Sd3_3_z4 : ∀ i, 0 ≤ i → i < 0 → Sd3_3_Z 4 i = true := by omega
theorem Sd3_3_z5_0 : span (Sd3_3_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_3_z5_1 : span (Sd3_3_Z 5) 1 4 = true := by decide +kernel
theorem Sd3_3_z5 : ∀ i, 0 ≤ i → i < 5 → Sd3_3_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_3_z5_0 i (by omega) (by omega) else span_ok Sd3_3_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_z6 : ∀ i, 0 ≤ i → i < 1 → Sd3_3_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd3_3_Z 6) 1 0 = true)
theorem Sd3_3_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd3_3_NN s, Sd3_3_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_3_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_3_z6 i (Nat.zero_le i) hi
def Sd3_3_RootG (s : Nat) : Bool :=
  scr dom_d3_3 Sd3_3_goalM s Sd3_3_pool6G Sd3_3_xsM || Sd3_3_cutHit s (Sd3_3_ori Sd3_3_xsM) || found Sd3_3_SS Sd3_3_NN Sd3_3_idx s (Sd3_3_ori Sd3_3_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_3_rootChecked : span Sd3_3_RootG 3 4 = true := by decide +kernel
theorem Sd3_3_proper_failG : ∀ zs ∈ Sd3_3_xsM.sublists, zs ≠ Sd3_3_xsM → unorientedCov Sd3_3_pairsG zs = false := by decide +kernel
theorem Sd3_3_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d3_3 Sd3_3_goalM s Sd3_3_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_3_rootChecked s hmin (by omega)
  unfold Sd3_3_RootG at hr
  rw [scr_no Sd3_3_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_3_cutHit_sound hcut (Sd3_3_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_3_SD_eq (by decide +kernel) Sd3_3_ori_ok Sd3_3_cutHitH_sound Sd3_3_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_3_ori_ok h))
theorem Sd3_3_noCircuit : Lower dom_d3_3 roots_d3_3 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd3_3_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_3_proper_failG Sd3_3_noRunFull
theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 7 := Sd3_3_noCircuit

def dom_d27_25 : Nat := (2449958197859975168 * 18446744073709551616 + 2449958197859975168)
set_option maxRecDepth 100000 in
def roots_d27_25 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d27_25 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446462603027742720, 48), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d27_25 : Lower dom_d71_69 roots_d71_69 (applyMoves isoMv_d27_25 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_69
theorem low_d27_25 : Lower dom_d27_25 roots_d27_25 goalT 4 :=
  lower_iso isoMv_d27_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d27_25

def dom_d11_9 : Nat := (2449995581255328256 * 18446744073709551616 + 2449995581255328256)
set_option maxRecDepth 100000 in
def roots_d11_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_9 : Lower dom_d11_9 roots_d11_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449958197859975168 * 18446744073709551616 + 2449958197859975168), 77, 93)] (by decide +kernel) (by decide +kernel) low_d27_25

def dom_d41_9 : Nat := (2852170240 * 18446744073709551616 + 2852170240)
set_option maxRecDepth 100000 in
def roots_d41_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d41_9 : Lower dom_d41_9 roots_d41_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2852170240 * 18446744073709551616 + 0), 15, 79)] (by decide +kernel) (by decide +kernel) low_d105_73

def dom_d25_25 : Nat := (12249790989299875840 * 18446744073709551616 + 12249790989299875840)
set_option maxRecDepth 100000 in
def roots_d25_25 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_25 : Lower dom_d25_25 roots_d25_25 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799832791439900672 * 18446744073709551616 + 9799832791439900672), 89, 91)] (by decide +kernel) (by decide +kernel) low_d27_25

def dom_d9_9 : Nat := (12249977906276641280 * 18446744073709551616 + 12249977906276641280)
set_option maxRecDepth 100000 in
def roots_d9_9 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd9_9_pairsG : List (Nat × Nat) := [(13, 45), (15, 47), (15, 79), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (41, 45), (43, 47), (57, 61), (57, 121), (59, 63), (59, 123), (75, 79), (75, 91), (77, 79), (77, 93), (77, 109), (89, 91), (89, 93), (89, 121), (105, 109), (105, 121), (107, 111), (107, 123)]
set_option maxRecDepth 100000 in
def Sd9_9_r1sG : List Nat := [13, 15, 15, 27, 29, 29, 31, 31, 41, 43, 57, 57, 59, 59, 75, 75, 77, 77, 77, 89, 89, 89, 105, 105, 107, 107]
set_option maxRecDepth 100000 in
def Sd9_9_r2sG : List Nat := [45, 47, 79, 91, 61, 93, 63, 95, 45, 47, 61, 121, 63, 123, 79, 91, 79, 93, 109, 91, 93, 121, 109, 121, 111, 123]
def Sd9_9_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd9_9_pool6G : List Nat := []
def Sd9_9_xsM : List Nat := roots_d9_9.map (· &&& dom_d9_9)
def Sd9_9_goalM : Nat := goalT &&& dom_d9_9
def Sd9_9_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd9_9_dictT : Nat → List Nat
  | 0 => [(720586935663331840 * 18446744073709551616 + 720586935663331840), (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12249977906276641280 * 18446744073709551616 + 0), (11529390970613309440 * 18446744073709551616 + 11529390970613309440)]
  | _ => []
def Sd9_9_wireAt (i : Nat) : Nat := (Sd9_9_dictT (i / 64)).getD (i % 64) 0
def Sd9_9_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [0, 1, 5, 2, 3, 4]]
  | _ => []
def Sd9_9_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 5, 2, 3, 4]]
  | _ => []
def Sd9_9_stT : Nat → Nat → List (List Nat)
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
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd9_9_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1]
  | _ => []
def Sd9_9_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd9_9_btT : Nat → Nat → List Nat
  | 5 => Sd9_9_btT_L5
  | 6 => Sd9_9_btT_L6
  | _ => fun _ => []
def Sd9_9_btAt (s b : Nat) : Nat := (Sd9_9_btT s (b / 64)).getD (b % 64) 0
def Sd9_9_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd9_9_htAt s) (Sd9_9_NN s) h1 4 (Sd9_9_btAt s (h1 % Sd9_9_BM s))
def Sd9_9_idx (s : Nat) (zs : List Nat) : Nat := Sd9_9_idxH s (hk 0 zs)
def Sd9_9_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (3, 0), (1, 0), (2, 0)]
  | _ => []
def Sd9_9_CM : Nat → Nat
  | 4 => 1
  | 5 => 17
  | _ => 1
def Sd9_9_cpT_L4 : Nat → List Nat
  | 0 => [71909461524480]
  | _ => []
def Sd9_9_cpT_L5 : Nat → List Nat
  | 0 => [14373562351617, 16355133292544, 3480621285378, 6832827334656, 15701301657602, 4276207550467, 9868841975808, 4539465465856, 5875798441985, 13191001276416, 4735240044545, 4010301390850, 4229968297984, 7621031428096, 8729412829186, 10789361942528, 12321612103682, 2580140654593, 8413513515011, 12863632441344, 9695725289474, 11792143876099, 12230098092034, 4092891234307, 10131354484739, 11791979511810, 15964727345155, 6531593273344, 10285891518466, 13716929642497, 891418312704, 4665719717888]
  | _ => []
def Sd9_9_cpT : Nat → Nat → List Nat
  | 4 => Sd9_9_cpT_L4
  | 5 => Sd9_9_cpT_L5
  | _ => fun _ => []
def Sd9_9_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd9_9_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 7, 7, 10, 11, 17, 20, 22, 23, 24, 27, 30, 30, 32, 32]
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
  | 0 => checkCutEntry dom_d11_9 roots_d11_9 5 s ws hint
  | 1 => checkCutEntry dom_d41_9 roots_d41_9 5 s ws hint
  | 2 => checkCutEntry dom_d25_25 roots_d25_25 5 s ws hint
  | 3 => checkCutEntry dom_d73_73 roots_d73_73 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d73_73 _ hc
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
theorem Sd9_9_z3 : ∀ i, 0 ≤ i → i < 0 → Sd9_9_Z 3 i = true := by omega
theorem Sd9_9_z4 : ∀ i, 0 ≤ i → i < 0 → Sd9_9_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_9_z5 : ∀ i, 0 ≤ i → i < 2 → Sd9_9_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd9_9_Z 5) 2 0 = true)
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

def dom_d23_21 : Nat := (2314850209007403008 * 18446744073709551616 + 2314850209007403008)
set_option maxRecDepth 100000 in
def roots_d23_21 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_21 : List (Nat × Nat) := [(18446462603027742720, 48), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d23_21 : Lower dom_d71_69 roots_d71_69 (applyMoves isoMv_d23_21 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_69
theorem low_d23_21 : Lower dom_d23_21 roots_d23_21 goalT 4 :=
  lower_iso isoMv_d23_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_21

def dom_d19_17 : Nat := (2459528347070365696 * 18446744073709551616 + 2459528347070365696)
set_option maxRecDepth 100000 in
def roots_d19_17 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_17 : Lower dom_d19_17 roots_d19_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314850209007403008 * 18446744073709551616 + 2314850209007403008), 57, 61)] (by decide +kernel) (by decide +kernel) low_d23_21

def dom_d17_17 : Nat := (12297641735351828480 * 18446744073709551616 + 12297641735351828480)
set_option maxRecDepth 100000 in
def roots_d17_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_17_pairsG : List (Nat × Nat) := [(27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (49, 113), (51, 115), (53, 61), (53, 117), (55, 63), (55, 119), (57, 61), (57, 121), (59, 63), (59, 123), (81, 113), (83, 91), (83, 115), (85, 93), (85, 117), (87, 95), (87, 119), (89, 91), (89, 93), (89, 121)]
set_option maxRecDepth 100000 in
def Sd17_17_r1sG : List Nat := [27, 29, 29, 31, 31, 49, 51, 53, 53, 55, 55, 57, 57, 59, 59, 81, 83, 83, 85, 85, 87, 87, 89, 89, 89]
set_option maxRecDepth 100000 in
def Sd17_17_r2sG : List Nat := [91, 61, 93, 63, 95, 113, 115, 61, 117, 63, 119, 61, 121, 63, 123, 113, 91, 115, 93, 117, 95, 119, 91, 93, 121]
def Sd17_17_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd17_17_pool6G : List Nat := []
def Sd17_17_xsM : List Nat := roots_d17_17.map (· &&& dom_d17_17)
def Sd17_17_goalM : Nat := goalT &&& dom_d17_17
def Sd17_17_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd17_17_dictT : Nat → List Nat
  | 0 => [(9838113388281462784 * 18446744073709551616 + 9838113388281462784), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (12249790989299875840 * 18446744073709551616 + 12249790986447749120), (12297641732488560640 * 18446744073709551616 + 0), (11574251045037015040 * 18446744073709551616 + 11574251042342174720), (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (12297641735351828480 * 18446744073709551616 + 0), (12297641735351828480 * 18446744073709551616 + 12297641732488560640), (2863267840 * 18446744073709551616 + 2863267840), 12297641735351828480]
  | _ => []
def Sd17_17_wireAt (i : Nat) : Nat := (Sd17_17_dictT (i / 64)).getD (i % 64) 0
def Sd17_17_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd17_17_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 6, 7], [0, 1, 2, 6, 7], [0, 1, 5, 3, 8]]
  | _ => []
def Sd17_17_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 5, 6, 7], [0, 1, 5, 3, 6, 7], [0, 1, 5, 6, 7, 8], [9, 0, 1, 5, 7], [10, 0, 1, 5, 6], [10, 0, 1, 5, 6, 7]]
  | _ => []
def Sd17_17_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 6, 7]]
  | _ => []
def Sd17_17_stT : Nat → Nat → List (List Nat)
  | 3 => Sd17_17_stT_L3
  | 4 => Sd17_17_stT_L4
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
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd17_17_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_17_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3]
  | _ => []
def Sd17_17_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 3, 3, 3, 3, 4, 5]
  | _ => []
def Sd17_17_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_17_btT : Nat → Nat → List Nat
  | 3 => Sd17_17_btT_L3
  | 4 => Sd17_17_btT_L4
  | 5 => Sd17_17_btT_L5
  | 6 => Sd17_17_btT_L6
  | _ => fun _ => []
def Sd17_17_btAt (s b : Nat) : Nat := (Sd17_17_btT s (b / 64)).getD (b % 64) 0
def Sd17_17_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_17_htAt s) (Sd17_17_NN s) h1 4 (Sd17_17_btAt s (h1 % Sd17_17_BM s))
def Sd17_17_idx (s : Nat) (zs : List Nat) : Nat := Sd17_17_idxH s (hk 0 zs)
def Sd17_17_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (0, 0), (1, 0), (2, 0)]
  | _ => []
def Sd17_17_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd17_17_cpT_L4 : Nat → List Nat
  | 0 => [13627136933889, 55575796383745, 1256710275072, 19987287638019, 6571272044545, 8692862746626, 56114287804418]
  | _ => []
def Sd17_17_cpT_L5 : Nat → List Nat
  | 0 => [4701966958593, 3314159779841, 7050374479875, 15178179411968, 2105803931649, 5874154274818, 16301626032130, 2586617577473, 14836985626625, 5744560242691, 3758804893697, 14186276651009, 7913040838656, 9677629554691, 11593761292288, 2125614219267, 3804175007747, 1642817978369, 2263082532865, 1155379691523, 12034043478016, 4010878763008, 9601072693248, 17488235134979, 4221153247233, 9677454901248, 16233574301697, 147733151745, 3727618146307, 13300622557185]
  | _ => []
def Sd17_17_cpT : Nat → Nat → List Nat
  | 4 => Sd17_17_cpT_L4
  | 5 => Sd17_17_cpT_L5
  | _ => fun _ => []
def Sd17_17_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 7]
  | _ => []
def Sd17_17_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 4, 7, 7, 9, 10, 12, 15, 15, 17, 17, 19, 21, 24, 27, 30]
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
  | 1 => checkCutEntry dom_d19_19 roots_d19_19 5 s ws hint
  | 2 => checkCutEntry dom_d23_21 roots_d23_21 4 s ws hint
  | 3 => checkCutEntry dom_d25_25 roots_d25_25 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_25 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_z3 : ∀ i, 0 ≤ i → i < 1 → Sd17_17_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd17_17_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_z4 : ∀ i, 0 ≤ i → i < 3 → Sd17_17_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd17_17_Z 4) 3 0 = true)
theorem Sd17_17_z5_0 : span (Sd17_17_Z 5) 4 0 = true := by decide +kernel
theorem Sd17_17_z5_1 : span (Sd17_17_Z 5) 2 4 = true := by decide +kernel
theorem Sd17_17_z5 : ∀ i, 0 ≤ i → i < 6 → Sd17_17_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd17_17_z5_0 i (by omega) (by omega) else span_ok Sd17_17_z5_1 i (by omega) (by omega))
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

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314850209007403008 * 18446744073709551616 + 2314850209007403008), 77, 93)] (by decide +kernel) (by decide +kernel) low_d23_21

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_33 : Lower dom_d33_33 roots_d33_33 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263503687778304 * 18446744073709551616 + 9838263503687778304), 101, 103)] (by decide +kernel) (by decide +kernel) low_d35_35

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(13, 45), (15, 47), (15, 79), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (37, 45), (39, 47), (39, 103), (41, 45), (43, 47), (49, 113), (51, 115), (53, 61), (53, 117), (55, 63), (55, 119), (57, 61), (57, 121), (59, 63), (59, 123), (71, 79), (71, 103), (75, 79), (75, 91), (77, 79), (77, 93), (77, 109), (81, 113), (83, 91), (83, 115), (85, 93), (85, 117), (87, 95), (87, 119), (89, 91), (89, 93), (89, 121), (97, 113), (99, 103), (99, 115), (101, 103), (101, 109), (101, 117), (105, 109), (105, 121), (107, 111), (107, 123)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [13, 15, 15, 27, 29, 29, 31, 31, 37, 39, 39, 41, 43, 49, 51, 53, 53, 55, 55, 57, 57, 59, 59, 71, 71, 75, 75, 77, 77, 77, 81, 83, 83, 85, 85, 87, 87, 89, 89, 89, 97, 99, 99, 101, 101, 101, 105, 105, 107, 107]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [45, 47, 79, 91, 61, 93, 63, 95, 45, 47, 103, 45, 47, 113, 115, 61, 117, 63, 119, 61, 121, 63, 123, 79, 103, 79, 91, 79, 93, 109, 113, 91, 115, 93, 117, 95, 119, 91, 93, 121, 113, 103, 115, 103, 109, 117, 109, 121, 111, 123]
def Sd1_1_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 6 => 11
  | 7 => 52
  | 8 => 18
  | 9 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(9838263505978427528 * 18446744073709551616 + 9838263505978427528), (11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12249977903592245760 * 18446744073709551616 + 12249977903592245760), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 0), (47851476196393130 * 18446744073709551616 + 47851476196393130), (723401728380766730 * 18446744073709551616 + 723401728380766730), (2459565876494606882 * 18446744073709551616 + 2459565876494606882), (2863311530 * 18446744073709551616 + 2863311530), (187647121205930 * 18446744073709551616 + 187647121205930), (12252792696309680650 * 18446744073709551616 + 12252792696309680650), (47851476364167850 * 18446744073709551616 + 47851476364167850), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (12297829382304604320 * 18446744073709551616 + 12297829382304604320), (12297829379778152970 * 18446744073709551616 + 12297829379778152970), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (9259542123273814144 * 18446744073709551616 + 9259542123273814144), (11529390970613309440 * 18446744073709551616 + 11529390970613309440), (768438411859724970 * 18446744073709551616 + 768438411859724970), (12249977906108866560 * 18446744073709551616 + 12249977906108866560), (9799982325021313024 * 18446744073709551616 + 9799982325021313024), (11574427651397386240 * 18446744073709551616 + 11574427651397386240), (2694881440 * 18446744073709551616 + 2694881440), (12297829381891459072 * 18446744073709551616 + 12297829381891459072), (2863267840 * 18446744073709551616 + 2863267840), (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12297829382294118400 * 18446744073709551616 + 12297829382294118400), (2290649224 * 18446744073709551616 + 2290649224), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (9838263503687778304 * 18446744073709551616 + 9838263503687778304)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 4, 5, 6], [10, 11, 7, 0, 1, 6], [0, 1, 3, 12, 4, 5, 6], [10, 11, 9, 1, 3, 6], [10, 7, 9, 1, 4, 6], [10, 11, 8, 0, 3, 6], [11, 7, 8, 0, 5, 6], [10, 7, 8, 0, 4, 6], [10, 8, 9, 3, 4, 6], [13, 0, 1, 3, 4, 5, 6]]
  | _ => []
def Sd1_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[7, 9, 1, 4, 5, 6], [9, 1, 14, 3, 4, 5, 6], [7, 0, 1, 4, 5, 15, 6], [10, 7, 0, 1, 4, 6], [8, 0, 3, 4, 5, 16, 6], [7, 8, 0, 1, 4, 5, 6], [8, 0, 1, 14, 3, 4, 5, 6], [8, 9, 3, 4, 5, 6], [10, 11, 0, 1, 3, 5, 6], [7, 8, 0, 4, 5, 6], [7, 0, 17, 1, 4, 5, 6], [10, 18, 0, 1, 3, 4, 5, 6], [8, 0, 14, 3, 4, 5, 6], [11, 0, 19, 1, 3, 5, 6], [10, 0, 19, 1, 3, 4, 6], [20, 0, 19, 1, 3, 4, 5, 6], [0, 1, 21, 3, 4, 5, 6], [10, 22, 0, 1, 3, 4, 6], [10, 9, 1, 3, 4, 5, 6], [11, 0, 23, 1, 3, 5, 6], [10, 11, 0, 1, 3, 6], [0, 1, 3, 4, 5, 16, 6], [10, 18, 0, 1, 3, 4, 6], [24, 0, 1, 3, 4, 5, 6], [9, 19, 1, 3, 4, 5, 6], [10, 8, 0, 1, 3, 4, 5, 6], [0, 1, 3, 4, 5, 25, 6], [10, 8, 0, 3, 4, 5, 6], [20, 0, 1, 3, 4, 5, 6], [10, 0, 17, 1, 3, 4, 5, 6], [26, 10, 0, 1, 3, 4, 6], [10, 27, 0, 1, 3, 4, 6], [11, 9, 1, 3, 5, 6], [9, 23, 1, 3, 4, 5, 6], [24, 10, 0, 1, 3, 4, 6], [8, 0, 19, 3, 4, 5, 6], [10, 9, 1, 3, 4, 6], [11, 7, 0, 1, 5, 6], [11, 0, 1, 14, 3, 5, 6], [0, 23, 3, 4, 15, 6], [10, 27, 0, 1, 3, 4, 5, 6], [10, 0, 1, 3, 4, 15, 6], [10, 0, 1, 28, 3, 4, 6], [10, 8, 0, 1, 3, 4, 6], [0, 17, 1, 14, 3, 4, 5, 6], [11, 8, 0, 3, 5, 6], [8, 0, 23, 3, 4, 5, 6], [10, 8, 0, 3, 4, 6], [10, 0, 17, 1, 3, 4, 6], [0, 1, 3, 4, 5, 29, 6], [30, 10, 0, 1, 3, 4, 6], [0, 19, 1, 3, 4, 5, 29, 6]]
  | _ => []
def Sd1_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 1, 3, 31, 4, 5, 6], [10, 0, 1, 3, 4, 6], [0, 1, 28, 3, 4, 5, 6], [0, 1, 3, 4, 5, 15, 6], [9, 1, 3, 4, 5, 6], [0, 17, 1, 3, 4, 5, 6], [10, 0, 1, 3, 4, 5, 6], [22, 0, 1, 3, 4, 5, 6], [8, 0, 1, 3, 4, 5, 6], [18, 0, 1, 3, 4, 5, 6], [0, 23, 1, 3, 4, 5, 6], [0, 1, 14, 3, 4, 5, 6], [11, 0, 1, 3, 5, 6], [27, 0, 1, 3, 4, 5, 6], [8, 0, 3, 4, 5, 6], [32, 0, 1, 3, 4, 5, 6], [0, 19, 1, 3, 4, 5, 6], [7, 0, 1, 4, 5, 6]]
  | _ => []
def Sd1_1_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 1, 3, 4, 5, 6]]
  | _ => []
def Sd1_1_stT : Nat → Nat → List (List Nat)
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
  | 6 => 17
  | 7 => 79
  | 8 => 28
  | 9 => 2
  | _ => 1
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3, 3, 5, 5, 5, 6, 6, 6, 7, 7, 7, 9, 9]
  | _ => []
def Sd1_1_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 6, 6, 7, 7, 8, 9, 10, 11, 13, 13, 13, 13, 14, 15, 15, 16, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 20, 22, 22, 22, 23, 24, 24, 25, 25, 26, 26, 26, 26, 26, 26, 28, 30, 31, 31, 32, 32, 34, 37, 38, 38, 40]
  | 1 => [41, 42, 42, 42, 43, 44, 44, 45, 45, 45, 47, 48, 50, 51, 52]
  | _ => []
def Sd1_1_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 11, 11, 13, 13, 14, 14, 15, 17]
  | _ => []
def Sd1_1_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_1_btT : Nat → Nat → List Nat
  | 6 => Sd1_1_btT_L6
  | 7 => Sd1_1_btT_L7
  | 8 => Sd1_1_btT_L8
  | 9 => Sd1_1_btT_L9
  | _ => fun _ => []
def Sd1_1_btAt (s b : Nat) : Nat := (Sd1_1_btT s (b / 64)).getD (b % 64) 0
def Sd1_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_1_htAt s) (Sd1_1_NN s) h1 4 (Sd1_1_btAt s (h1 % Sd1_1_BM s))
def Sd1_1_idx (s : Nat) (zs : List Nat) : Nat := Sd1_1_idxH s (hk 0 zs)
def Sd1_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1161847296, 0), (58794496, 0), (4, 0), (3, 0), (24832, 0), (352395776, 0), (6, 0), (57603, 0), (9, 0), (1095778816, 0), (42000896, 0), (807170, 0), (1376801280, 0), (41219, 0), (25240064, 0), (807169, 0), (786688, 0), (73984, 0), (8446464, 0), (2, 0), (25207296, 0), (1, 0), (810287617, 0), (41216, 0), (42017280, 0), (92815872, 0), (1162347008, 0), (803072, 0), (8449, 0), (827081219, 0), (8462848, 0), (8450, 0), (1065216, 0), (8430080, 0), (5, 0), (24834, 0), (1162363392, 0), (827081218, 0), (41217, 0), (262400, 0), (13, 0), (57602, 0), (41218, 0), (14, 0), (803073, 0), (889266688, 0), (8413696, 0), (57601, 0), (524545, 0), (524544, 0), (819456, 0), (25223680, 0), (540930, 0), (24833, 0), (83960320, 0), (8448, 0), (540928, 0), (819459, 0), (790786, 0), (11, 0), (1081600, 0), (57600, 0), (24835, 0)]
  | 1 => [(262402, 0), (7, 0), (786689, 0), (786690, 0), (803074, 0), (1048832, 0), (790785, 0), (1069312, 0), (819458, 0), (1097984, 0), (803075, 0), (8451, 0), (12, 0), (8, 0), (540931, 0), (524547, 0), (262401, 0), (807171, 0), (262403, 0), (10, 0), (819457, 0), (786691, 0), (524546, 0), (540929, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 5 => 1
  | 6 => 121
  | 7 => 439
  | 8 => 14
  | _ => 1
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [59148087263232]
  | _ => []
def Sd1_1_cpT_L6 : Nat → List Nat
  | 0 => [1046363701255, 1737079193654, 2200048500745, 1451546116106, 2053518983227, 209111547921, 648600354850, 1122291875843, 17622827011, 1823266701319, 2005723971585, 2122727817229, 514042036227, 482507489290, 1072597237803, 1581486768148, 2284487114782, 522605035531, 548213686294, 1529803571210, 1753371377672, 2152050982973, 61347659785, 864861159440, 19798032388, 125274030093, 4248436737, 33784987653, 380826681354, 1604067590179, 1981451403294, 486160597001, 1475787882544, 1907174866954, 164382900234, 705902542875, 607122751511, 1337279774768, 1470767235075, 2021413027849, 436231864323, 702303174665, 335394045955, 1488365289509, 302315601940, 693956509731, 1401649233962, 556975980544, 851657031705, 1276464791555, 2180859166722, 2292113670180, 567320772640, 1057034731530, 1424446455858, 85962981386, 9798549506, 1976296538122, 701202497539, 204350095376, 1687419289600, 2086563741730, 1987257237507, 28759752707]
  | 1 => [280227414038, 1291558453260, 145693081610, 1733332172852, 1995108188183, 1011086196780, 1984882933794, 520102871043, 639102156832, 1418312089619, 1884273442838, 2025805316105, 1552674717744, 1869708656675, 353092698135, 1345525448708, 1788109848620, 1891316137993, 216150179858, 561298538522, 1992286273594, 2164064976911, 464545316873, 1199361294342, 2028718718986, 1612668010549, 1284518379529, 2062384168975, 2121351823369, 512211157004, 1405401301041, 166611189775, 921068634115, 1939683803141, 1412175364134, 40202797062, 350086823937, 597800910881, 1407030329392, 2247234158595, 1438771970096, 2065228103683, 2242979823638, 1069520977927, 1314302787593, 930447360035, 1304860426284, 1452367872027, 2149208096804, 384079298564, 1409232928771, 891398258697, 1401517899823, 213131984899, 949998125059, 49290149895, 1299837091887, 2263199121419, 1668822794260, 884885946377, 431545122834, 528645357571, 92138504203, 237208338451]
  | 2 => [242051973140, 916207501352, 112983015424, 679940259849, 489283649563, 1462968647683, 811293147146, 1915597946937, 146350735363, 1101253378052, 1771778932752, 2101821440003, 2192362700822, 56385470472, 488827125760, 727161962532, 1622425272368, 522871308313, 2200952897539, 519895253021, 987776614441, 1654739173424, 1994975150103, 1288549498889, 1597124247561, 1761897218103, 421190500377, 566260334623, 498950340636, 1905265672205, 2110894637116, 112896507916, 905855107075, 298490134552, 1817150947365, 2179268149249, 1899387092996, 2031973171203, 2246404931605, 275656998928, 440265015298, 784098983974, 1939768606720, 662392602644, 1756387803171, 2213337628734, 113989713920, 168850358285, 2144724123669, 2289793957935, 745875177472, 248951144469, 1578153279540, 2176806158348, 1378345680900, 701159505930, 390936264713, 734759026725, 980613005332, 1549741457459, 2163798638644, 514315583510, 1147502592036, 1206143549452]
  | 3 => [2309022220297, 361745678339, 940235882525, 1625669632012, 271780413448, 1804738494476, 1562801733652, 1573490917395, 1870134116400, 1622124855316, 2187975524390, 281785729047, 944225910787, 744531951628, 1537976369160, 302730772487, 1264400465965, 2276904861699, 890084196378, 318197989383, 835075964938, 1021639655459, 1528146952198, 2004223721503, 308092928016, 430920957978, 882471075843, 1123582148635, 991307104268, 1178453213192, 1264415146030, 1709959806983, 1889883717670, 1915822014484, 2074352877627, 1000815788075, 1249739407396, 1744833151011, 1902542913567, 442363215875, 793549078567, 989908631594, 678872481793, 945121787926, 1779842547768, 38227673091, 109346947082, 138725425166, 556425936926]
  | _ => []
def Sd1_1_cpT_L7_g0 : Nat → List Nat
  | 0 => [423133380613, 504373444644, 606609932342, 554638114858, 247363993603, 306526748681, 349232365610, 383229689891, 639138660356, 188812296197, 143533604931, 581974818838, 492802867229, 543067537456, 438684876851, 33199030323, 334209155094, 362124673067, 368803315783, 414223761465, 135696089110, 149700411401, 340165525507, 133998706697, 339912294422, 266239475715, 177106845746, 345232441364, 447333466141, 114440732729, 454892978230, 13362921476, 149059076124, 392394113057, 11876892675, 289830273027, 329494167576, 55357997065, 384085065733, 421344706595, 614006652970, 310889086996, 71070122012, 123413528579, 253606756360, 346297335812, 408600903722, 538648117252, 246235922452, 350543937558, 304859054097, 403993329748, 90990182429, 205480263764, 309658058766, 499063914500, 523931877379, 141254852656, 289767882776, 149027356676, 602436075568, 21263286325, 96865157124, 264066170920]
  | 1 => [264468496387, 433594957831, 545273937991, 167934558211, 285022945284, 286698438692, 529837981716, 639837470770, 53321269293, 443746615318, 51070238729, 390488457219, 146028560453, 88991399997, 179232374804, 290911354937, 502106816568, 96620970040, 457185755143, 568864735265, 143969157123, 582549110870, 63184896071, 445322493966, 612844568580, 620001361999, 322496692267, 76784861259, 136270381120, 220252209192, 582615957526, 167559954439, 312975294472, 420687380484, 515168075837, 86775693345, 305604460564, 333850345545, 475527512084, 20847198213, 212954185732, 250155368519, 281120342066, 71111868434, 200623390768, 2110324784, 374311026720, 46799257650, 258976251907, 354862628884, 450892398595, 175328395335, 292982685703, 313384042547, 441402720259, 30457397253, 273746165793, 295487668267, 398949285921, 110438776841, 212449296459, 4613668867, 454522765315, 497016897539]
  | 2 => [13601013811, 282567049219, 511794610211, 558042120197, 206054555720, 608306790418, 23758241820, 231233290296, 22716153925, 88114200598, 266050469891, 537418334215, 305320427542, 345712885788, 456634073093, 609679179800, 50128617534, 247070457892, 213507506179, 44192825348, 578953871369, 328760426503, 15757279235, 33236385853, 309896151064, 585044066321, 130480406546, 484632690695, 207332311105, 423302463492, 152534188052, 430567981059, 485625430019, 74397843463, 324054351875, 564144111677, 37711249437, 138765336616, 285261037585, 352351223815, 39348076547, 264109621334, 518005129225, 89612746761, 508294397955, 182697197590, 435899531284, 481744060466, 578828697622, 368610902085, 190071636019, 563188727836, 144685400084, 376805982264, 620239454258, 527537995833, 610976923651, 2684616746, 427726209024, 517675614230, 639518703694, 636240330764, 13048676414, 374687793172]
  | 3 => [444023898147, 486366773272, 543574327365, 208549511241, 612616568895, 125390487561, 555151458373, 381877747732, 6085345283, 78810775587, 350052679684, 461731659793, 624669753414, 577373667337, 4277731352, 47439020088, 148981284873, 348506226723, 149280784387, 362038362145, 15452930088, 179656851463, 370307170384, 528470048819, 60426878980, 184052482048, 42743431190, 191248203800, 141814595619, 395405295619, 434976849925, 200069087297, 314621034546, 485241520146, 105057419284, 166613090321, 312528535622, 629321629776, 5179572242, 520491892814, 222857068614, 24344002630, 85237104713, 175433973782, 432881139740, 493219414055, 341206630420, 353095516163, 28132376579, 113682546755, 399871311917, 475242233859, 501591506994, 545328726077, 116936343585, 30209540154, 246447865922, 415694716931, 476327182381, 47934799938, 413474619414, 510412390422, 126451515449, 102111969302]
  | 4 => [269853261833, 589418201091, 531246809110, 87524900886, 116968259619, 547888234536, 143139471363, 245218148356, 544610058258, 441015140352, 152714084423, 408906563623, 155120107555, 249053184004, 281038028820, 621589495870, 155831959570, 216103649342, 28587917334, 361126428694, 616306245661, 252296691797, 417793179677, 580196565027, 267193417731, 396209225737, 396796559429, 604697264189, 111846424579, 176304881697, 176707207171, 199211417661, 538990346245, 589255016466, 4203610169, 36980064291, 78817132579, 269467451479, 560478224468, 530767282229, 617672409161, 304669261829, 354933932050, 609236746297, 24918294540, 33578287107, 179375308858, 66483322889, 79376285731, 613409620035, 16245719044, 174856273942, 552698052694, 427567808547, 435546423353, 368913219617, 376971526211, 565762588726, 476901474324, 48509091908, 118551150595, 528481910871, 419652173828, 461488521236]
  | 5 => [106419322944, 563190431773, 616499576839, 215200497682, 370286657576, 546163261445, 564152041523, 613455102000, 140677414917, 168883126343, 541127475222, 315039744058, 376826626057, 599607345161, 155356430415, 171214962691, 238856110129, 344459968544, 492791726083, 130026373124, 400860971012, 94848745494, 243098451971, 295906836502, 339911376931, 610840150025, 120841306175, 274526240796, 345244762132, 414302470162, 529929732161, 623198142473, 485876039702, 14504099891, 418367471652, 572156805177, 69607686147, 69852397641, 176203497544, 341041545285, 105715662909, 283791523843, 9312010245, 402555404324, 452820074538, 491139301429, 353863204886, 506345422851, 167351222341, 245033467986, 27413250119, 77511721026, 139314790422, 256505741375, 389533335592, 412293070884, 496288661566, 541073342467, 164632920148, 325367431173, 238126366768, 618566582275, 483074113611, 479396429885]
  | 6 => [51004047393, 90698285060, 196505632830, 474293207062, 563027312669, 627573981240, 275780141078, 591555133496, 93941792845, 606146396224, 179613401149, 508397027379, 170350870593, 423647379540, 545244577814, 77049561153, 93806919704, 110644232221, 314817642500, 523443961929, 1814495295, 160908902448, 52079165448, 334706704435, 361288368150, 424389312532, 459317510217, 460995231764, 146314362885, 118945218578, 195648159747, 196579033106, 303961604165, 512188612650, 566843736135, 141125877764, 218771226652, 332002295808, 69171806225, 427574165539, 420862427141, 45080903708, 312481153081, 297494904880, 471720525846, 486952796180, 543784042568, 590434533409, 572491038725, 631001841688, 261297274884, 362927423524, 372976255038, 404150222898, 622755708946, 258270494781, 413192093738, 428133318691, 121079398405, 599594369033, 88913608780, 18515558403, 244405043220, 356084023357]
  | 7 => [606366728209, 333778321448, 294579798033, 383424528444, 146704695379, 471317086259, 509506682880, 125002711043, 220277440560, 98452373554, 111447703560, 160087998504, 233763176483, 328763703300, 143938617400, 306083266582, 571818967096, 255947571218, 276354433044, 64081887235, 540700180500, 112307798025, 532957298692, 77857685566, 181691285532, 398128644152, 114492702799, 244823162889, 516065067073, 60965453885, 73860317212, 86678568967, 87672684547, 126227185673, 266759766038, 399060303875, 403562496073, 44285952069, 90559348741, 185871040519, 297550020613, 472560631850, 506356826132, 140824018962, 363261132851, 410739539988, 441703661588, 537981354006, 69786337345, 229872173129, 144697720852, 422651101187, 436536148039, 416494649401, 121942310915, 296698380328, 428095504393, 64234717187, 182173564985, 146671140867, 460126945313, 374700113927, 534739025976, 156462743556]
  | _ => []
def Sd1_1_cpT_L7_g1 : Nat → List Nat
  | 0 => [252120924160, 457531064323, 616861204483, 2431451141, 211641434163, 507016577093, 140510167075, 139570511881, 11252334595, 278849388594, 200192557074, 440694734928, 366482554953, 501072199700, 53479407621, 487180468309, 103744077842, 371676807168, 26502234130, 507936571416, 541628170290, 11945771011, 152045748297, 148299448389, 182365913095, 338049499176, 483301457937, 12398624788, 298555146321, 463942647851, 534422290444, 323605364739, 81036509191, 90904395825, 622844903509, 269222019092, 37022728232, 107080253452, 447050416148, 18658033732, 163132866582, 273043030019, 280059707412, 558013087812, 452372070439, 384746258460, 37724880900, 84088782853, 286014111764, 163112615954, 435479838765, 7087456322, 43858001940, 155536982066, 172499533846, 47475654678, 315654930483, 348001927188, 364910149636, 5174722625, 74510827523, 383847759875, 442168442889, 605637312512]
  | 1 => [242511118406, 533650145309, 133681381457, 583914815536, 81333846067, 106806902857, 509004349475, 278181249095, 285278208020, 384575471638, 388516413476, 421837078550, 499753353256, 26029129756, 340153139220, 409489244163, 342922625024, 266101915714, 585664561210, 157272178762, 23818666041, 50559385639, 73747529802, 283746762752, 301772046369, 500574584836, 315518025750, 479917244498, 524969771030, 376945836061, 377628983320, 11864506435, 339855016023, 494794309644, 587314954257, 33667153965, 487418560581, 535321509895, 298366730297, 394867048451, 478156029955, 19839057942, 576320110625, 530779602951, 88085823491, 131032809476, 191624183869, 352993869841, 449995341881, 577345486868, 625997316100, 141036224552, 240431726612, 518385107012, 569537527881, 50229215281, 256534380549, 306799050770, 107279941654, 636150153270, 489267200003, 615581679698, 635960295453, 379076870200]
  | 2 => [527130558527, 268228034565, 636965814329, 549701419012, 236698271807, 286962941960, 611515039766, 144755785784, 350140039171, 179219988500, 1522270212, 304487006211, 534224437284, 165236310038, 210820399177, 552210202659, 584489107498, 222426234951, 130197225552, 352569196562, 365148241948, 48735912007, 151607836675, 372362707007, 422627377160, 517611323454, 528150036516, 198993772547, 246017032225, 262584401923, 181800140869, 366167588882, 319635128323, 3146055697, 450880012374, 500719091773, 72326709281, 206555250692, 243550322757, 402567725059, 469836955657, 230988906514, 235020484692, 346331480072, 368770613317, 534037004323, 4601282624, 246503374868, 236053987328, 480155336744, 377591496726, 7450460178, 242641928224, 372896694294, 418513747968, 183603953718, 411937734674, 615875411973, 74774216718, 164034707465, 185346293831, 234932797462, 429939884036, 541618864156]
  | 3 => [349155622963, 25342115843, 139592007700, 219274084376, 615632142358, 481995915272, 442185089029, 536719392773, 158968840214, 586984062994, 50139103236, 637329473597, 165330550806, 208937091105, 74385457224, 194638970897, 467642417156, 46605598723, 59529822236, 536126095411, 549939511369, 236936364037, 512200933385, 98379956302, 287201034258, 476970614804, 447375671331, 493947256854, 134372524035, 385117519951, 31650545712, 35086270526, 184637194249, 332717752329, 544946978851, 529617387570, 246500294684, 620815646737, 411252031574, 201830825993, 152329846819, 255321178115, 174536917032, 462971666454, 312371904515, 578795470853, 332444991491, 409213140995, 493361823779, 80243064849, 134043009106, 134733627392, 252489302016, 292109877252, 412577562680, 527977021464, 203013947424, 527010955268, 614731153412, 301728006151, 361507389480, 413406986245, 631767040003, 463671656466]
  | 4 => [211383943190, 346569572370, 394546053182, 27588755518, 100634984468, 609667514448, 163519070232, 411154448464, 244005732361, 313283313686, 320708673539, 496759537727, 266186391637, 599548035128, 325105352708, 377653821501, 12102205443, 244321091657, 266020716564, 526047510590, 34757476424, 138883956753, 384898629700, 608368918550, 362437738531, 615149273123, 431291564105, 573388029955, 118288416773, 473862373426, 127236112446, 168553086994, 18133090307, 43711463428, 388401266759, 440112447523, 127109300227, 300172050482, 411361214473, 523040194578, 331036491785, 539524530233, 613941270, 134038683705, 319119818757, 608989872137, 368565157969, 394638524436, 411992064033, 632585257013, 365149945859, 430679916579, 341472313366, 356202512404, 142959247382, 40951152658, 114202574926, 388421779459, 226762621005, 251910946836, 392155955274, 29684138055, 17789812745, 101804015633]
  | 5 => [430364360739, 498559549502, 621014679601, 381329604643, 352634404888, 196893474823, 209870389268, 411728740372, 489742991413, 247158145033, 504229593169, 227921625106, 279620616249, 481667317821, 613401886723, 53274935329, 436782432306, 602101448726, 199945748485, 247346233405, 249867010126, 527820390474, 534434611203, 508827795543, 310314729559, 378114539542, 386214723619, 189295230979, 53884223558, 271329329221, 271731654659, 456376254499, 155725987843, 177784815625, 522759634983, 558025408521, 559175762007, 6462177344, 219201994801, 20688928817, 151336386563, 190497685575, 505867403309, 77475020866, 276252721174]
  | _ => []
def Sd1_1_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L7_g0 (c % 8)
  | 1 => Sd1_1_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_1_cpT_L8 : Nat → List Nat
  | 0 => [5609827139584, 1326115782656, 4224863371264, 15609096634372, 1779193282560, 728706973696, 7402352410646, 8520865808384, 11362513584128, 3989762801668, 13486422753280, 16896128188416, 657497325568, 1487552577558, 11977051144192, 15313232527380, 4586573266944, 16555852627988, 17572496211968, 561254170646, 11355047460868, 579262480404, 6772547977216, 19385754386454, 6786056716310, 7642053083136, 19748574593044]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 5 => Sd1_1_cpT_L5
  | 6 => Sd1_1_cpT_L6
  | 7 => Sd1_1_cpT_L7
  | 8 => Sd1_1_cpT_L8
  | _ => fun _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 5, 6, 8, 9, 12, 13, 13, 17, 22, 24, 26, 31, 34, 36, 38, 40, 40, 41, 42, 44, 47, 52, 54, 54, 55, 56, 57, 58, 58, 59, 60, 62, 63, 66, 69, 71, 73, 76, 77, 78, 79, 82, 85, 86, 86, 89, 90, 93, 95, 97, 98, 99, 104, 107, 109, 112, 113, 113, 115, 117, 119, 120]
  | 1 => [120, 122, 123, 124, 126, 126, 130, 132, 132, 134, 136, 138, 139, 141, 145, 147, 151, 151, 154, 156, 159, 161, 164, 167, 167, 171, 174, 178, 179, 182, 182, 183, 184, 189, 193, 194, 196, 196, 198, 200, 201, 203, 205, 207, 210, 211, 212, 213, 216, 220, 220, 227, 231, 231, 234, 237, 241, 241]
  | _ => []
def Sd1_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 4, 4, 9, 9, 10, 12, 12, 13, 14, 15, 20, 23, 25, 26, 26, 29, 31, 34, 34, 35, 37, 39, 41, 42, 48, 50, 52, 57, 59, 59, 61, 67, 68, 72, 74, 76, 77, 81, 84, 86, 90, 90, 91, 91, 91, 95, 99, 103, 107, 108, 109, 111, 111, 115, 119, 123, 123, 124, 125, 128, 132, 134]
  | 1 => [136, 140, 144, 146, 147, 147, 149, 150, 154, 156, 156, 158, 161, 164, 168, 171, 173, 177, 178, 180, 182, 183, 185, 187, 188, 189, 189, 190, 191, 195, 197, 199, 199, 200, 201, 205, 205, 206, 210, 212, 212, 215, 216, 217, 218, 219, 220, 221, 221, 221, 223, 226, 229, 230, 232, 233, 234, 238, 240, 245, 246, 247, 251, 253]
  | 2 => [254, 255, 255, 258, 258, 259, 260, 262, 262, 265, 266, 266, 268, 272, 274, 277, 280, 281, 284, 289, 290, 295, 296, 297, 298, 300, 303, 305, 306, 309, 311, 314, 315, 318, 320, 323, 328, 331, 331, 332, 334, 339, 341, 346, 348, 348, 349, 352, 352, 353, 356, 360, 362, 364, 366, 368, 370, 374, 378, 380, 380, 382, 383, 384]
  | 3 => [390, 391, 392, 393, 394, 396, 397, 399, 404, 406, 412, 413, 419, 422, 423, 423, 424, 425, 427, 432, 434, 439, 442, 443, 444, 445, 449, 450, 451, 452, 455, 457, 462, 465, 466, 467, 469, 471, 474, 474, 474, 474, 477, 485, 491, 494, 495, 496, 498, 499, 501, 502, 504, 504, 504, 505, 507, 509, 511, 512, 515, 516, 518, 519]
  | 4 => [520, 520, 522, 524, 526, 528, 529, 530, 533, 533, 533, 534, 535, 537, 539, 543, 544, 544, 547, 548, 551, 555, 556, 557, 558, 560, 561, 561, 563, 567, 567, 571, 574, 576, 578, 580, 583, 584, 589, 592, 593, 595, 596, 599, 602, 605, 607, 611, 614, 617, 619, 620, 627, 629, 631, 633, 634, 636, 639, 641, 643, 644, 645, 647]
  | 5 => [649, 650, 650, 650, 653, 657, 658, 659, 660, 660, 661, 664, 667, 670, 672, 673, 673, 676, 680, 681, 682, 684, 686, 688, 690, 690, 690, 691, 691, 695, 698, 704, 705, 709, 710, 712, 714, 716, 718, 721, 725, 727, 730, 732, 734, 739, 740, 740, 742, 743, 744, 745, 745, 746, 748, 750, 751, 751, 751, 753, 760, 763, 767, 768]
  | 6 => [771, 774, 776, 780, 782, 784, 788, 789, 791, 792, 792, 792, 793, 794, 796, 798, 800, 803, 803, 804, 806, 808, 810, 814, 817, 818, 820, 822, 823, 823, 826, 829, 830, 835, 836, 837, 841, 843, 847, 848, 850, 850, 850, 853, 855, 856, 859, 860, 864, 867, 867, 868, 869, 871, 875, 877]
  | _ => []
def Sd1_1_cbT_L8 : Nat → List Nat
  | 0 => [0, 1, 4, 5, 9, 12, 15, 16, 18, 19, 21, 22, 22, 24, 27]
  | _ => []
def Sd1_1_cbT : Nat → Nat → List Nat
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
  | 1 => checkCutEntry dom_d3_3 roots_d3_3 7 s ws hint
  | 2 => checkCutEntry dom_d9_9 roots_d9_9 7 s ws hint
  | 3 => checkCutEntry dom_d17_17 roots_d17_17 7 s ws hint
  | 4 => checkCutEntry dom_d7_5 roots_d7_5 5 s ws hint
  | 5 => checkCutEntry dom_d19_3 roots_d19_3 5 s ws hint
  | 6 => checkCutEntry dom_d23_7 roots_d23_7 4 s ws hint
  | 7 => checkCutEntry dom_d11_9 roots_d11_9 5 s ws hint
  | 8 => checkCutEntry dom_d19_17 roots_d19_17 5 s ws hint
  | 9 => checkCutEntry dom_d41_9 roots_d41_9 5 s ws hint
  | 10 => checkCutEntry dom_d19_19 roots_d19_19 5 s ws hint
  | 11 => checkCutEntry dom_d23_21 roots_d23_21 4 s ws hint
  | 12 => checkCutEntry dom_d25_25 roots_d25_25 5 s ws hint
  | 13 => checkCutEntry dom_d27_25 roots_d27_25 4 s ws hint
  | 14 => checkCutEntry dom_d33_33 roots_d33_33 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d27_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_33 _ hc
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
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 4 i = true := by omega
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 5 i = true := by omega
theorem Sd1_1_z6_0 : span (Sd1_1_Z 6) 4 0 = true := by decide +kernel
theorem Sd1_1_z6_1 : span (Sd1_1_Z 6) 4 4 = true := by decide +kernel
theorem Sd1_1_z6_2 : span (Sd1_1_Z 6) 3 8 = true := by decide +kernel
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 11 → Sd1_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_1_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd1_1_z6_1 i (by omega) (by omega) else span_ok Sd1_1_z6_2 i (by omega) (by omega)))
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
theorem Sd1_1_z7 : ∀ i, 0 ≤ i → i < 52 → Sd1_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 24 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd1_1_z7_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd1_1_z7_1 i (by omega) (by omega) else span_ok Sd1_1_z7_2 i (by omega) (by omega))) else (if h2 : i < 16 then span_ok Sd1_1_z7_3 i (by omega) (by omega) else (if h3 : i < 20 then span_ok Sd1_1_z7_4 i (by omega) (by omega) else span_ok Sd1_1_z7_5 i (by omega) (by omega)))) else (if h1 : i < 36 then (if h2 : i < 28 then span_ok Sd1_1_z7_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd1_1_z7_7 i (by omega) (by omega) else span_ok Sd1_1_z7_8 i (by omega) (by omega))) else (if h2 : i < 44 then (if h3 : i < 40 then span_ok Sd1_1_z7_9 i (by omega) (by omega) else span_ok Sd1_1_z7_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok Sd1_1_z7_11 i (by omega) (by omega) else span_ok Sd1_1_z7_12 i (by omega) (by omega)))))
theorem Sd1_1_z8_0 : span (Sd1_1_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_1_z8_1 : span (Sd1_1_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_1_z8_2 : span (Sd1_1_Z 8) 4 8 = true := by decide +kernel
theorem Sd1_1_z8_3 : span (Sd1_1_Z 8) 4 12 = true := by decide +kernel
theorem Sd1_1_z8_4 : span (Sd1_1_Z 8) 2 16 = true := by decide +kernel
theorem Sd1_1_z8 : ∀ i, 0 ≤ i → i < 18 → Sd1_1_Z 8 i = true := fun i _ hi =>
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
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 44, 45)] (by decide +kernel) (by decide +kernel) low_d1_1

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112628__k11_aux

theorem PEqualNP.Outside.V_meta_112628__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733173629478529546918338620293120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733173629478529546918338620293120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112628__k11_aux.upper, PEqualNP.Outside.V_meta_112628__k11_aux.lower⟩
