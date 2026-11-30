import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_114000__k11_aux

def tabT : ℕ := 0xffffffecffecf0a0 * 2 ^ 64 + 0xff00000000000000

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

def dom_d39_32 : Nat := (72340172821233664 * 18446744073709551616 + 72340172821233664)
set_option maxRecDepth 100000 in
def roots_d39_32 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_32 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d39_32 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d39_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d39_32 : Lower dom_d39_32 roots_d39_32 goalT 4 :=
  lower_iso isoMv_d39_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_32

def dom_d7_0 : Nat := (72340172838076673 * 18446744073709551616 + 72340172838076673)
set_option maxRecDepth 100000 in
def roots_d7_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd7_0_pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (40, 56), (40, 104), (48, 56), (48, 112), (72, 88), (72, 104), (80, 88), (80, 112), (96, 104), (96, 112)]
set_option maxRecDepth 100000 in
def Sd7_0_r1sG : List Nat := [24, 24, 40, 40, 48, 48, 72, 72, 80, 80, 96, 96]
set_option maxRecDepth 100000 in
def Sd7_0_r2sG : List Nat := [56, 88, 56, 104, 56, 112, 88, 104, 88, 112, 104, 112]
def Sd7_0_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd7_0_pool6G : List Nat := []
def Sd7_0_xsM : List Nat := roots_d7_0.map (· &&& dom_d7_0)
def Sd7_0_goalM : Nat := goalT &&& dom_d7_0
def Sd7_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd7_0_dictT : Nat → List Nat
  | 0 => [(72058693566333184 * 18446744073709551616 + 72058693566333184), (72339069014638592 * 18446744073709551616 + 72339069014638592), (72339069031481344 * 18446744073709551616 + 0), (72340172821233664 * 18446744073709551616 + 0), (72057594037927936 * 18446744073709551616 + 72057594037927936), (72339069031481344 * 18446744073709551616 + 72339069031481344), (72340172821233664 * 18446744073709551616 + 72340172821233664), (72340172838076673 * 18446744073709551616 + 0), (1103806595329 * 18446744073709551616 + 1103806595329), (281479271743489 * 18446744073709551616 + 281479271743489), (16843009 * 18446744073709551616 + 72340172838076673)]
  | _ => []
def Sd7_0_wireAt (i : Nat) : Nat := (Sd7_0_dictT (i / 64)).getD (i % 64) 0
def Sd7_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd7_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[4, 0, 5, 6, 7], [0, 2, 5, 3, 6], [8, 9, 6, 7], [10, 0, 5, 6, 7]]
  | _ => []
def Sd7_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 5, 6, 7], [0, 5, 6, 7], [0, 5, 3, 6, 7]]
  | _ => []
def Sd7_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 5, 6, 7]]
  | _ => []
def Sd7_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd7_0_stT_L3
  | 4 => Sd7_0_stT_L4
  | 5 => Sd7_0_stT_L5
  | 6 => Sd7_0_stT_L6
  | _ => fun _ => []
def Sd7_0_SS (s j : Nat) : List Nat := ((Sd7_0_stT s (j / 64)).getD (j % 64) []).map Sd7_0_wireAt
def Sd7_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd7_0_SS s j).map (fun w => (w, projBit Sd7_0_r1sG w, projBit Sd7_0_r2sG w))
theorem Sd7_0_SD_eq (s j : Nat) :
    Sd7_0_SD s j = (Sd7_0_SS s j).map (fun w => (w, projBit Sd7_0_r1sG w, projBit Sd7_0_r2sG w)) := rfl
def Sd7_0_htAt (s i : Nat) : Nat := hk 0 (Sd7_0_SS s i)
def Sd7_0_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd7_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd7_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 4, 4, 4, 4, 4]
  | _ => []
def Sd7_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2]
  | _ => []
def Sd7_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd7_0_btT : Nat → Nat → List Nat
  | 3 => Sd7_0_btT_L3
  | 4 => Sd7_0_btT_L4
  | 5 => Sd7_0_btT_L5
  | 6 => Sd7_0_btT_L6
  | _ => fun _ => []
def Sd7_0_btAt (s b : Nat) : Nat := (Sd7_0_btT s (b / 64)).getD (b % 64) 0
def Sd7_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd7_0_htAt s) (Sd7_0_NN s) h1 4 (Sd7_0_btAt s (h1 % Sd7_0_BM s))
def Sd7_0_idx (s : Nat) (zs : List Nat) : Nat := Sd7_0_idxH s (hk 0 zs)
def Sd7_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0)]
  | _ => []
def Sd7_0_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd7_0_cpT_L2 : Nat → List Nat
  | 0 => [223229984964608]
  | _ => []
def Sd7_0_cpT_L3 : Nat → List Nat
  | 0 => [89428822261761, 20300181340161, 21862054821889, 25528586338304]
  | _ => []
def Sd7_0_cpT_L4 : Nat → List Nat
  | 0 => [32140172656640, 54183035731969, 11060047642624, 13117232906241, 3147678941185, 38026197794816, 21765283774465, 23077812830208]
  | _ => []
def Sd7_0_cpT_L5 : Nat → List Nat
  | 0 => [54413209567233, 95065494585344]
  | _ => []
def Sd7_0_cpT : Nat → Nat → List Nat
  | 2 => Sd7_0_cpT_L2
  | 3 => Sd7_0_cpT_L3
  | 4 => Sd7_0_cpT_L4
  | 5 => Sd7_0_cpT_L5
  | _ => fun _ => []
def Sd7_0_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd7_0_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd7_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 6, 8]
  | _ => []
def Sd7_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd7_0_cbT : Nat → Nat → List Nat
  | 2 => Sd7_0_cbT_L2
  | 3 => Sd7_0_cbT_L3
  | 4 => Sd7_0_cbT_L4
  | 5 => Sd7_0_cbT_L5
  | _ => fun _ => []
def Sd7_0_cbAt (s b : Nat) : Nat := (Sd7_0_cbT s (b / 64)).getD (b % 64) 0
def Sd7_0_cpAt (s i : Nat) : Nat := (Sd7_0_cpT s (i / 64)).getD (i % 64) 0
def Sd7_0_cvAt (k : Nat) : Nat :=
  let e := (Sd7_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd7_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d15_8 roots_d15_8 4 s ws hint
  | 1 => checkCutEntry dom_d39_32 roots_d39_32 4 s ws hint
  | _ => false
def Sd7_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd7_0_cpAt s) (fun k => Sd7_0_checkCutByIdx s ws (Sd7_0_cvAt k)) (h1 / Sd7_0_CM s) 12
    (Sd7_0_cbAt s (h1 % Sd7_0_CM s)) (Sd7_0_cbAt s (h1 % Sd7_0_CM s + 1))
def Sd7_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd7_0_cutHitH s (hk 0 ws) ws
theorem Sd7_0_cutHitH_sound {u ys} (h : Sd7_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d7_0 Sd7_0_goalM u ys := by
  unfold Sd7_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd7_0_checkCutByIdx u ys (Sd7_0_cvAt k) = true := hk1
  unfold Sd7_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_32 _ hc
  · contradiction
theorem Sd7_0_cutHit_sound {u ys} (h : Sd7_0_cutHit u ys = true) : ¬ RunD dom_d7_0 Sd7_0_goalM u ys := Sd7_0_cutHitH_sound h
def Sd7_0_symsG : List (List (Nat × Nat)) := []
theorem Sd7_0_symsG_ok : Sd7_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d7_0 == dom_d7_0) && (applyMoves ms Sd7_0_goalM == Sd7_0_goalM)) = true := by decide +kernel
def Sd7_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (2, 3, 18446744069414584320, 32), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd7_0_xsG : List Nat := [(72058693566333184 * 18446744073709551616 + 72058693566333184), (72339069031481344 * 18446744073709551616 + 72339069031481344), (72340172821233664 * 18446744073709551616 + 72340172821233664), (72340172838076673 * 18446744073709551616 + 0)]
def Sd7_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd7_0_symsG cz (hk 0 cz)
def Sd7_0_oriC (zs : List Nat) : List Nat := capply dom_d7_0 Sd7_0_goalM (csel (ckeys Sd7_0_xsG Sd7_0_goalM zs) Sd7_0_netG) zs
def Sd7_0_ori (zs : List Nat) : List Nat := Sd7_0_oriP (Sd7_0_oriC zs)
theorem Sd7_0_ori_ok {u ys} (h : RunD dom_d7_0 Sd7_0_goalM u ys) : RunD dom_d7_0 Sd7_0_goalM u (Sd7_0_ori ys) :=
  pickMin_runD 0 (Sd7_0_oriC ys) (capply_runD (csel (ckeys Sd7_0_xsG Sd7_0_goalM ys) Sd7_0_netG) ys h) Sd7_0_symsG (Sd7_0_oriC ys) (hk 0 (Sd7_0_oriC ys)) Sd7_0_symsG_ok (capply_runD (csel (ckeys Sd7_0_xsG Sd7_0_goalM ys) Sd7_0_netG) ys h)
def Sd7_0_Z (s : Nat) := bar dom_d7_0 Sd7_0_goalM Sd7_0_pairsG Sd7_0_r1sG Sd7_0_r2sG Sd7_0_mpG Sd7_0_SD Sd7_0_SS Sd7_0_NN Sd7_0_htAt Sd7_0_idxH Sd7_0_ori 0 Sd7_0_pool6G Sd7_0_cutHitH s
theorem Sd7_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd7_0_Z 0 i = true := by omega
theorem Sd7_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd7_0_Z 1 i = true := by omega
theorem Sd7_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd7_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd7_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd7_0_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_0_z4 : ∀ i, 0 ≤ i → i < 4 → Sd7_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd7_0_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_0_z5 : ∀ i, 0 ≤ i → i < 3 → Sd7_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd7_0_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd7_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd7_0_Z 6) 1 0 = true)
theorem Sd7_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd7_0_NN s, Sd7_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd7_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_0_z6 i (Nat.zero_le i) hi
def Sd7_0_RootG (s : Nat) : Bool :=
  scr dom_d7_0 Sd7_0_goalM s Sd7_0_pool6G Sd7_0_xsM || Sd7_0_cutHit s (Sd7_0_ori Sd7_0_xsM) || found Sd7_0_SS Sd7_0_NN Sd7_0_idx s (Sd7_0_ori Sd7_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_0_rootChecked : span Sd7_0_RootG 4 3 = true := by decide +kernel
theorem Sd7_0_proper_failG : ∀ zs ∈ Sd7_0_xsM.sublists, zs ≠ Sd7_0_xsM → unorientedCov Sd7_0_pairsG zs = false := by decide +kernel
theorem Sd7_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d7_0 Sd7_0_goalM s Sd7_0_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd7_0_rootChecked s hmin (by omega)
  unfold Sd7_0_RootG at hr
  rw [scr_no Sd7_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd7_0_cutHit_sound hcut (Sd7_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd7_0_SD_eq (by decide +kernel) Sd7_0_ori_ok Sd7_0_cutHitH_sound Sd7_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd7_0_ori_ok h))
theorem Sd7_0_noCircuit : Lower dom_d7_0 roots_d7_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd7_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd7_0_proper_failG Sd7_0_noRunFull
theorem low_d7_0 : Lower dom_d7_0 roots_d7_0 goalT 7 := Sd7_0_noCircuit

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765409226768 * 18446744073709551616 + 1157442765409226768), 72, 76)] (by decide +kernel) (by decide +kernel) low_d7_0

def dom_d5_0 : Nat := (361700864190383365 * 18446744073709551616 + 361700864190383365)
set_option maxRecDepth 100000 in
def roots_d5_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_0 : Lower dom_d5_0 roots_d5_0 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((289360691352306692 * 18446744073709551616 + 289360691352306692), 80, 82)] (by decide +kernel) (by decide +kernel) low_d7_0

def dom_d7_6 : Nat := (4629771061636907072 * 18446744073709551616 + 4629771061636907072)
set_option maxRecDepth 100000 in
def roots_d7_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd7_6_pairsG : List (Nat × Nat) := [(14, 78), (22, 86), (30, 62), (30, 94), (38, 102), (46, 62), (46, 110), (54, 62), (54, 118), (70, 78), (70, 86), (70, 102)]
set_option maxRecDepth 100000 in
def Sd7_6_r1sG : List Nat := [14, 22, 30, 30, 38, 46, 46, 54, 54, 70, 70, 70]
set_option maxRecDepth 100000 in
def Sd7_6_r2sG : List Nat := [78, 86, 62, 94, 102, 62, 110, 62, 118, 78, 86, 102]
def Sd7_6_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd7_6_pool6G : List Nat := []
def Sd7_6_xsM : List Nat := roots_d7_6.map (· &&& dom_d7_6)
def Sd7_6_goalM : Nat := goalT &&& dom_d7_6
def Sd7_6_NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def Sd7_6_dictT : Nat → List Nat
  | 0 => [(4611756388245323776 * 18446744073709551616 + 4611756388245323776), (4629700418014806016 * 18446744073709551616 + 4629700418014806016), (4629771060558954496 * 18446744073709551616 + 0), (4629771061636907072 * 18446744073709551616 + 4629771060558954496), (4629700416936869888 * 18446744073709551616 + 4629700416936869888), (4629771061636890624 * 18446744073709551616 + 4629771061636890624), (4629771061636907072 * 18446744073709551616 + 0), (4629771060558954496 * 18446744073709551616 + 4629771060558954496), (4629771060558954496 * 18446744073709551616 + 4629700416936869888), (4629771061632712704 * 18446744073709551616 + 4629771060558954496), 4629771061636907072, (4629771061636907072 * 18446744073709551616 + 4611756388245323776), (1077952576 * 18446744073709551616 + 1077952576)]
  | _ => []
def Sd7_6_wireAt (i : Nat) : Nat := (Sd7_6_dictT (i / 64)).getD (i % 64) 0
def Sd7_6_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 4, 5, 6], [0, 1, 7, 6], [0, 1, 8, 6], [0, 1, 9, 6]]
  | _ => []
def Sd7_6_stT_L4 : Nat → List (List Nat)
  | 0 => [[10, 0, 1, 7, 6], [0, 1, 7, 6, 11], [0, 4, 1, 7, 6], [0, 1, 7, 5, 6], [12, 0, 1, 6], [0, 1, 7, 6], [10, 0, 1, 7], [12, 0, 1, 7, 6], [0, 1, 2, 7, 6]]
  | _ => []
def Sd7_6_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 7, 6]]
  | _ => []
def Sd7_6_stT : Nat → Nat → List (List Nat)
  | 3 => Sd7_6_stT_L3
  | 4 => Sd7_6_stT_L4
  | 5 => Sd7_6_stT_L5
  | _ => fun _ => []
def Sd7_6_SS (s j : Nat) : List Nat := ((Sd7_6_stT s (j / 64)).getD (j % 64) []).map Sd7_6_wireAt
def Sd7_6_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd7_6_SS s j).map (fun w => (w, projBit Sd7_6_r1sG w, projBit Sd7_6_r2sG w))
theorem Sd7_6_SD_eq (s j : Nat) :
    Sd7_6_SD s j = (Sd7_6_SS s j).map (fun w => (w, projBit Sd7_6_r1sG w, projBit Sd7_6_r2sG w)) := rfl
def Sd7_6_htAt (s i : Nat) : Nat := hk 0 (Sd7_6_SS s i)
def Sd7_6_BM : Nat → Nat
  | 3 => 8
  | 4 => 14
  | 5 => 2
  | _ => 1
def Sd7_6_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 3, 3, 3, 4]
  | _ => []
def Sd7_6_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 3, 5, 6, 6, 6, 6, 6, 6, 6, 8]
  | _ => []
def Sd7_6_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd7_6_btT : Nat → Nat → List Nat
  | 3 => Sd7_6_btT_L3
  | 4 => Sd7_6_btT_L4
  | 5 => Sd7_6_btT_L5
  | _ => fun _ => []
def Sd7_6_btAt (s b : Nat) : Nat := (Sd7_6_btT s (b / 64)).getD (b % 64) 0
def Sd7_6_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd7_6_htAt s) (Sd7_6_NN s) h1 4 (Sd7_6_btAt s (h1 % Sd7_6_BM s))
def Sd7_6_idx (s : Nat) (zs : List Nat) : Nat := Sd7_6_idxH s (hk 0 zs)
def Sd7_6_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd7_6_CM : Nat → Nat
  | _ => 1
def Sd7_6_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd7_6_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd7_6_cbAt (s b : Nat) : Nat := (Sd7_6_cbT s (b / 64)).getD (b % 64) 0
def Sd7_6_cpAt (s i : Nat) : Nat := (Sd7_6_cpT s (i / 64)).getD (i % 64) 0
def Sd7_6_cvAt (k : Nat) : Nat :=
  let e := (Sd7_6_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd7_6_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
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
  · contradiction
theorem Sd7_6_cutHit_sound {u ys} (h : Sd7_6_cutHit u ys = true) : ¬ RunD dom_d7_6 Sd7_6_goalM u ys := Sd7_6_cutHitH_sound h
def Sd7_6_symsG : List (List (Nat × Nat)) := []
theorem Sd7_6_symsG_ok : Sd7_6_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d7_6 == dom_d7_6) && (applyMoves ms Sd7_6_goalM == Sd7_6_goalM)) = true := by decide +kernel
def Sd7_6_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd7_6_xsG : List Nat := [(4611756388245323776 * 18446744073709551616 + 4611756388245323776), (4629700418014806016 * 18446744073709551616 + 4629700418014806016), (4629771060558954496 * 18446744073709551616 + 4629771060558954496)]
def Sd7_6_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd7_6_symsG cz (hk 0 cz)
def Sd7_6_oriC (zs : List Nat) : List Nat := capply dom_d7_6 Sd7_6_goalM (csel (ckeys Sd7_6_xsG Sd7_6_goalM zs) Sd7_6_netG) zs
def Sd7_6_ori (zs : List Nat) : List Nat := Sd7_6_oriP (Sd7_6_oriC zs)
theorem Sd7_6_ori_ok {u ys} (h : RunD dom_d7_6 Sd7_6_goalM u ys) : RunD dom_d7_6 Sd7_6_goalM u (Sd7_6_ori ys) :=
  pickMin_runD 0 (Sd7_6_oriC ys) (capply_runD (csel (ckeys Sd7_6_xsG Sd7_6_goalM ys) Sd7_6_netG) ys h) Sd7_6_symsG (Sd7_6_oriC ys) (hk 0 (Sd7_6_oriC ys)) Sd7_6_symsG_ok (capply_runD (csel (ckeys Sd7_6_xsG Sd7_6_goalM ys) Sd7_6_netG) ys h)
def Sd7_6_Z (s : Nat) := bar dom_d7_6 Sd7_6_goalM Sd7_6_pairsG Sd7_6_r1sG Sd7_6_r2sG Sd7_6_mpG Sd7_6_SD Sd7_6_SS Sd7_6_NN Sd7_6_htAt Sd7_6_idxH Sd7_6_ori 0 Sd7_6_pool6G Sd7_6_cutHitH s
theorem Sd7_6_z0 : ∀ i, 0 ≤ i → i < 0 → Sd7_6_Z 0 i = true := by omega
theorem Sd7_6_z1 : ∀ i, 0 ≤ i → i < 0 → Sd7_6_Z 1 i = true := by omega
theorem Sd7_6_z2 : ∀ i, 0 ≤ i → i < 0 → Sd7_6_Z 2 i = true := by omega
theorem Sd7_6_z3_0 : span (Sd7_6_Z 3) 4 0 = true := by decide +kernel
theorem Sd7_6_z3_1 : span (Sd7_6_Z 3) 1 4 = true := by decide +kernel
theorem Sd7_6_z3 : ∀ i, 0 ≤ i → i < 5 → Sd7_6_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd7_6_z3_0 i (by omega) (by omega) else span_ok Sd7_6_z3_1 i (by omega) (by omega))
theorem Sd7_6_z4_0 : span (Sd7_6_Z 4) 4 0 = true := by decide +kernel
theorem Sd7_6_z4_1 : span (Sd7_6_Z 4) 4 4 = true := by decide +kernel
theorem Sd7_6_z4_2 : span (Sd7_6_Z 4) 1 8 = true := by decide +kernel
theorem Sd7_6_z4 : ∀ i, 0 ≤ i → i < 9 → Sd7_6_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd7_6_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd7_6_z4_1 i (by omega) (by omega) else span_ok Sd7_6_z4_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_6_z5 : ∀ i, 0 ≤ i → i < 1 → Sd7_6_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd7_6_Z 5) 1 0 = true)
theorem Sd7_6_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd7_6_NN s, Sd7_6_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd7_6_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_6_z5 i (Nat.zero_le i) hi
def Sd7_6_RootG (s : Nat) : Bool :=
  scr dom_d7_6 Sd7_6_goalM s Sd7_6_pool6G Sd7_6_xsM || Sd7_6_cutHit s (Sd7_6_ori Sd7_6_xsM) || found Sd7_6_SS Sd7_6_NN Sd7_6_idx s (Sd7_6_ori Sd7_6_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_6_rootChecked : span Sd7_6_RootG 3 3 = true := by decide +kernel
theorem Sd7_6_proper_failG : ∀ zs ∈ Sd7_6_xsM.sublists, zs ≠ Sd7_6_xsM → unorientedCov Sd7_6_pairsG zs = false := by decide +kernel
theorem Sd7_6_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d7_6 Sd7_6_goalM s Sd7_6_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd7_6_rootChecked s hmin (by omega)
  unfold Sd7_6_RootG at hr
  rw [scr_no Sd7_6_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd7_6_cutHit_sound hcut (Sd7_6_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd7_6_SD_eq (by decide +kernel) Sd7_6_ori_ok Sd7_6_cutHitH_sound Sd7_6_checked s hs _ hf.1 (Run.perm hf.2 (Sd7_6_ori_ok h))
theorem Sd7_6_noCircuit : Lower dom_d7_6 roots_d7_6 goalT 6 :=
  noCircuit_gen (cap := 5) (pairs := Sd7_6_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd7_6_proper_failG Sd7_6_noRunFull
theorem low_d7_6 : Lower dom_d7_6 roots_d7_6 goalT 6 := Sd7_6_noCircuit

def dom_d77_68 : Nat := (22518341739479120 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d77_68 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd77_68_pairsG : List (Nat × Nat) := [(70, 86), (70, 102), (84, 86), (84, 116), (100, 102), (100, 116)]
set_option maxRecDepth 100000 in
def Sd77_68_r1sG : List Nat := [70, 70, 84, 84, 100, 100]
set_option maxRecDepth 100000 in
def Sd77_68_r2sG : List Nat := [86, 102, 86, 116, 102, 116]
def Sd77_68_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd77_68_pool6G : List Nat := []
def Sd77_68_xsM : List Nat := roots_d77_68.map (· &&& dom_d77_68)
def Sd77_68_goalM : Nat := goalT &&& dom_d77_68
def Sd77_68_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd77_68_dictT : Nat → List Nat
  | 0 => [(18014673391583296 * 18446744073709551616 + 0), (22517998142095360 * 18446744073709551616 + 0), (22518341734236160 * 18446744073709551616 + 0)]
  | _ => []
def Sd77_68_wireAt (i : Nat) : Nat := (Sd77_68_dictT (i / 64)).getD (i % 64) 0
def Sd77_68_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd77_68_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd77_68_stT : Nat → Nat → List (List Nat)
  | 2 => Sd77_68_stT_L2
  | 3 => Sd77_68_stT_L3
  | _ => fun _ => []
def Sd77_68_SS (s j : Nat) : List Nat := ((Sd77_68_stT s (j / 64)).getD (j % 64) []).map Sd77_68_wireAt
def Sd77_68_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd77_68_SS s j).map (fun w => (w, projBit Sd77_68_r1sG w, projBit Sd77_68_r2sG w))
theorem Sd77_68_SD_eq (s j : Nat) :
    Sd77_68_SD s j = (Sd77_68_SS s j).map (fun w => (w, projBit Sd77_68_r1sG w, projBit Sd77_68_r2sG w)) := rfl
def Sd77_68_htAt (s i : Nat) : Nat := hk 0 (Sd77_68_SS s i)
def Sd77_68_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd77_68_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd77_68_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd77_68_btT : Nat → Nat → List Nat
  | 2 => Sd77_68_btT_L2
  | 3 => Sd77_68_btT_L3
  | _ => fun _ => []
def Sd77_68_btAt (s b : Nat) : Nat := (Sd77_68_btT s (b / 64)).getD (b % 64) 0
def Sd77_68_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd77_68_htAt s) (Sd77_68_NN s) h1 4 (Sd77_68_btAt s (h1 % Sd77_68_BM s))
def Sd77_68_idx (s : Nat) (zs : List Nat) : Nat := Sd77_68_idxH s (hk 0 zs)
def Sd77_68_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd77_68_CM : Nat → Nat
  | _ => 1
def Sd77_68_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd77_68_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd77_68_cbAt (s b : Nat) : Nat := (Sd77_68_cbT s (b / 64)).getD (b % 64) 0
def Sd77_68_cpAt (s i : Nat) : Nat := (Sd77_68_cpT s (i / 64)).getD (i % 64) 0
def Sd77_68_cvAt (k : Nat) : Nat :=
  let e := (Sd77_68_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd77_68_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd77_68_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd77_68_cpAt s) (fun k => Sd77_68_checkCutByIdx s ws (Sd77_68_cvAt k)) (h1 / Sd77_68_CM s) 12
    (Sd77_68_cbAt s (h1 % Sd77_68_CM s)) (Sd77_68_cbAt s (h1 % Sd77_68_CM s + 1))
def Sd77_68_cutHit (s : Nat) (ws : List Nat) : Bool := Sd77_68_cutHitH s (hk 0 ws) ws
theorem Sd77_68_cutHitH_sound {u ys} (h : Sd77_68_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d77_68 Sd77_68_goalM u ys := by
  unfold Sd77_68_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd77_68_checkCutByIdx u ys (Sd77_68_cvAt k) = true := hk1
  unfold Sd77_68_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd77_68_cutHit_sound {u ys} (h : Sd77_68_cutHit u ys = true) : ¬ RunD dom_d77_68 Sd77_68_goalM u ys := Sd77_68_cutHitH_sound h
def Sd77_68_symsG : List (List (Nat × Nat)) := []
theorem Sd77_68_symsG_ok : Sd77_68_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d77_68 == dom_d77_68) && (applyMoves ms Sd77_68_goalM == Sd77_68_goalM)) = true := by decide +kernel
def Sd77_68_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (225176545447116 * 18446744073709551616 + 225176545447116), 14)]
set_option maxRecDepth 100000 in
def Sd77_68_xsG : List Nat := [(18014673391583296 * 18446744073709551616 + 0), (22517998142095360 * 18446744073709551616 + 0), (22518341734236160 * 18446744073709551616 + 0)]
def Sd77_68_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd77_68_symsG cz (hk 0 cz)
def Sd77_68_oriC (zs : List Nat) : List Nat := capply dom_d77_68 Sd77_68_goalM (csel (ckeys Sd77_68_xsG Sd77_68_goalM zs) Sd77_68_netG) zs
def Sd77_68_ori (zs : List Nat) : List Nat := Sd77_68_oriP (Sd77_68_oriC zs)
theorem Sd77_68_ori_ok {u ys} (h : RunD dom_d77_68 Sd77_68_goalM u ys) : RunD dom_d77_68 Sd77_68_goalM u (Sd77_68_ori ys) :=
  pickMin_runD 0 (Sd77_68_oriC ys) (capply_runD (csel (ckeys Sd77_68_xsG Sd77_68_goalM ys) Sd77_68_netG) ys h) Sd77_68_symsG (Sd77_68_oriC ys) (hk 0 (Sd77_68_oriC ys)) Sd77_68_symsG_ok (capply_runD (csel (ckeys Sd77_68_xsG Sd77_68_goalM ys) Sd77_68_netG) ys h)
def Sd77_68_Z (s : Nat) := bar dom_d77_68 Sd77_68_goalM Sd77_68_pairsG Sd77_68_r1sG Sd77_68_r2sG Sd77_68_mpG Sd77_68_SD Sd77_68_SS Sd77_68_NN Sd77_68_htAt Sd77_68_idxH Sd77_68_ori 0 Sd77_68_pool6G Sd77_68_cutHitH s
theorem Sd77_68_z0 : ∀ i, 0 ≤ i → i < 0 → Sd77_68_Z 0 i = true := by omega
theorem Sd77_68_z1 : ∀ i, 0 ≤ i → i < 0 → Sd77_68_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd77_68_z2 : ∀ i, 0 ≤ i → i < 1 → Sd77_68_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd77_68_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd77_68_z3 : ∀ i, 0 ≤ i → i < 1 → Sd77_68_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd77_68_Z 3) 1 0 = true)
theorem Sd77_68_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd77_68_NN s, Sd77_68_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd77_68_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd77_68_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd77_68_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd77_68_z3 i (Nat.zero_le i) hi
def Sd77_68_RootG (s : Nat) : Bool :=
  scr dom_d77_68 Sd77_68_goalM s Sd77_68_pool6G Sd77_68_xsM || Sd77_68_cutHit s (Sd77_68_ori Sd77_68_xsM) || found Sd77_68_SS Sd77_68_NN Sd77_68_idx s (Sd77_68_ori Sd77_68_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd77_68_rootChecked : span Sd77_68_RootG 2 2 = true := by decide +kernel
theorem Sd77_68_proper_failG : ∀ zs ∈ Sd77_68_xsM.sublists, zs ≠ Sd77_68_xsM → unorientedCov Sd77_68_pairsG zs = false := by decide +kernel
theorem Sd77_68_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d77_68 Sd77_68_goalM s Sd77_68_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd77_68_rootChecked s hmin (by omega)
  unfold Sd77_68_RootG at hr
  rw [scr_no Sd77_68_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd77_68_cutHit_sound hcut (Sd77_68_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd77_68_SD_eq (by decide +kernel) Sd77_68_ori_ok Sd77_68_cutHitH_sound Sd77_68_checked s hs _ hf.1 (Run.perm hf.2 (Sd77_68_ori_ok h))
theorem Sd77_68_noCircuit : Lower dom_d77_68 roots_d77_68 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd77_68_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd77_68_proper_failG Sd77_68_noRunFull
theorem low_d77_68 : Lower dom_d77_68 roots_d77_68 goalT 4 := Sd77_68_noCircuit

def dom_d13_4 : Nat := (22518341739479120 * 18446744073709551616 + 22518341739479120)
set_option maxRecDepth 100000 in
def roots_d13_4 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_4 : Lower dom_d13_4 roots_d13_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((22518341739479120 * 18446744073709551616 + 0), 22, 86)] (by decide +kernel) (by decide +kernel) low_d77_68

def dom_d39_36 : Nat := (1157442765139738624 * 18446744073709551616 + 1157442765139738624)
set_option maxRecDepth 100000 in
def roots_d39_36 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_36 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (18446744069414584320, 32)]
theorem lowT_d39_36 : Lower dom_d77_68 roots_d77_68 (applyMoves isoMv_d39_36 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d77_68
theorem low_d39_36 : Lower dom_d39_36 roots_d39_36 goalT 4 :=
  lower_iso isoMv_d39_36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_36

def dom_d37_36 : Nat := (5787213825698693120 * 18446744073709551616 + 5787213825698693120)
set_option maxRecDepth 100000 in
def roots_d37_36 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_36 : Lower dom_d37_36 roots_d37_36 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771060558954496 * 18446744073709551616 + 4629771060558954496), 100, 102)] (by decide +kernel) (by decide +kernel) low_d39_36

def dom_d69_68 : Nat := (5787213827046133840 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_68 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_68 : Lower dom_d69_68 roots_d69_68 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5764695485306654720 * 18446744073709551616 + 0), 68, 76)] (by decide +kernel) (by decide +kernel) low_d77_68

def dom_d23_20 : Nat := (1157425104503701504 * 18446744073709551616 + 1157425104503701504)
set_option maxRecDepth 100000 in
def roots_d23_20 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_20 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (18446462603027742720, 48), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d23_20 : Lower dom_d77_68 roots_d77_68 (applyMoves isoMv_d23_20 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d77_68
theorem low_d23_20 : Lower dom_d23_20 roots_d23_20 goalT 4 :=
  lower_iso isoMv_d23_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_20

def dom_d7_4 : Nat := (1157442765409226768 * 18446744073709551616 + 1157442765409226768)
set_option maxRecDepth 100000 in
def roots_d7_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_4 : Lower dom_d7_4 roots_d7_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157425104503701504 * 18446744073709551616 + 1157425104503701504), 44, 60)] (by decide +kernel) (by decide +kernel) low_d23_20

def dom_d21_20 : Nat := (5787125522518507520 * 18446744073709551616 + 5787125522518507520)
set_option maxRecDepth 100000 in
def roots_d21_20 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_20 : Lower dom_d21_20 roots_d21_20 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629700418014806016 * 18446744073709551616 + 4629700418014806016), 84, 86)] (by decide +kernel) (by decide +kernel) low_d23_20

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_4_pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (22, 86), (28, 60), (28, 92), (30, 62), (30, 94), (38, 102), (44, 60), (44, 108), (46, 62), (46, 110), (52, 60), (52, 116), (54, 62), (54, 118), (68, 76), (70, 78), (70, 86), (70, 102), (84, 86), (84, 92), (84, 116), (100, 102), (100, 108), (100, 116)]
set_option maxRecDepth 100000 in
def Sd5_4_r1sG : List Nat := [12, 14, 22, 28, 28, 30, 30, 38, 44, 44, 46, 46, 52, 52, 54, 54, 68, 70, 70, 70, 84, 84, 84, 100, 100, 100]
set_option maxRecDepth 100000 in
def Sd5_4_r2sG : List Nat := [76, 78, 86, 60, 92, 62, 94, 102, 60, 108, 62, 110, 60, 116, 62, 118, 76, 78, 86, 102, 86, 92, 116, 102, 108, 116]
def Sd5_4_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd5_4_pool6G : List Nat := []
def Sd5_4_xsM : List Nat := roots_d5_4.map (· &&& dom_d5_4)
def Sd5_4_goalM : Nat := goalT &&& dom_d5_4
def Sd5_4_NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 6
  | 7 => 1
  | _ => 0
def Sd5_4_dictT : Nat → List Nat
  | 0 => [(4629771061636907072 * 18446744073709551616 + 4629771061636907072), (5787125522518507520 * 18446744073709551616 + 5787125522518507520), (5787213483443507200 * 18446744073709551616 + 5764695485306654720), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (5787213827046133840 * 18446744073709551616 + 0), (5764695485306654720 * 18446744073709551616 + 5764695485306654720), (5787125521171087360 * 18446744073709551616 + 0), (88305875046480 * 18446744073709551616 + 88305875046480), 5787213827046133840, (1347440720 * 18446744073709551616 + 1347440720), (88304527626320 * 18446744073709551616 + 5787213827046133840), (5787213483443507200 * 18446744073709551616 + 5787213483443507200), (5787125521171087360 * 18446744073709551616 + 5787125521171087360), (5787213825698693120 * 18446744073709551616 + 0), (88304527626320 * 18446744073709551616 + 88304527626320), (22518341739479120 * 18446744073709551616 + 22518341739479120), (5787125522518507520 * 18446744073709551616 + 0), (4629771061636907072 * 18446744073709551616 + 0)]
  | _ => []
def Sd5_4_wireAt (i : Nat) : Nat := (Sd5_4_dictT (i / 64)).getD (i % 64) 0
def Sd5_4_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd5_4_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 5, 6, 1, 3, 4], [7, 0, 5, 1, 3, 4], [8, 9, 0, 5, 1], [10, 0, 5, 1, 3, 4], [0, 5, 1, 11, 3, 4], [0, 5, 12, 1, 13, 4], [9, 14, 0, 5, 4], [9, 15, 0, 1, 4]]
  | _ => []
def Sd5_4_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 5, 16, 1, 3, 4], [0, 5, 12, 1, 3, 4], [8, 0, 5, 1, 3], [17, 5, 1, 3, 4], [15, 0, 1, 3, 4], [9, 0, 5, 1, 4]]
  | _ => []
def Sd5_4_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 5, 1, 3, 4]]
  | _ => []
def Sd5_4_stT : Nat → Nat → List (List Nat)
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
  | 4 => 2
  | 5 => 13
  | 6 => 10
  | 7 => 2
  | _ => 1
def Sd5_4_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_4_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 2, 5, 5, 6, 7, 7, 7, 8]
  | _ => []
def Sd5_4_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3, 4, 4, 4, 5, 5]
  | _ => []
def Sd5_4_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_4_btT : Nat → Nat → List Nat
  | 4 => Sd5_4_btT_L4
  | 5 => Sd5_4_btT_L5
  | 6 => Sd5_4_btT_L6
  | 7 => Sd5_4_btT_L7
  | _ => fun _ => []
def Sd5_4_btAt (s b : Nat) : Nat := (Sd5_4_btT s (b / 64)).getD (b % 64) 0
def Sd5_4_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_4_htAt s) (Sd5_4_NN s) h1 4 (Sd5_4_btAt s (h1 % Sd5_4_BM s))
def Sd5_4_idx (s : Nat) (zs : List Nat) : Nat := Sd5_4_idxH s (hk 0 zs)
def Sd5_4_hdT : Nat → List (Nat × Nat)
  | 0 => [(4, 0), (7, 0), (0, 0), (3, 0), (57600, 0), (41216, 0), (786690, 0), (803072, 0), (8448, 0), (819456, 0), (5, 0), (2, 0), (6, 0), (786689, 0), (803073, 0), (1, 0), (540928, 0), (295168, 0)]
  | _ => []
def Sd5_4_CM : Nat → Nat
  | 4 => 4
  | 5 => 28
  | 6 => 10
  | _ => 1
def Sd5_4_cpT_L4 : Nat → List Nat
  | 0 => [41571960422401, 44610612166658, 45794498117635, 3731377618944, 42818535227394, 67326444503042, 44891077935107]
  | _ => []
def Sd5_4_cpT_L5 : Nat → List Nat
  | 0 => [922273316870, 1087515721731, 1024469762052, 4908599345155, 446896996357, 7511350378499, 7753717055491, 3601297768458, 5250464612367, 5490826477584, 6297561661442, 9618063491074, 1698390147080, 6070807101450, 7123149062155, 7286548004880, 7473227890703, 6988584910861, 8898172157969, 904185708551, 5159305543691, 2311093747722, 3376355672066, 3151057387534, 8226215034893, 5996175097869, 6243092856838, 5876890861576, 806478282758, 2391290871819, 5677397901313, 5850339344388, 8826006274048, 797296295939, 1569975631875, 3337479454720, 3025097392140, 8224571523088, 1720123195396, 6238124113932, 1149476995075, 3363282157570, 7867744583680, 9803921227781, 5441439334415, 224734740484, 1992238563337, 6695412826115, 8081959354371, 9513915121669, 3039775358976, 3043630972941, 5162206887936, 7566576582666]
  | _ => []
def Sd5_4_cpT_L6 : Nat → List Nat
  | 0 => [10881417281538, 20087862198274, 26963188514827, 13022615896079, 26930577801218, 4755492438031, 14481816223746, 19266727706639, 27425867235331, 629257404419, 12533986492418, 22661192941570, 5117767647234, 10729131278338, 26638962458635, 17772182765570, 20713363210242, 13713985568779, 17943733272579]
  | _ => []
def Sd5_4_cpT : Nat → Nat → List Nat
  | 4 => Sd5_4_cpT_L4
  | 5 => Sd5_4_cpT_L5
  | 6 => Sd5_4_cpT_L6
  | _ => fun _ => []
def Sd5_4_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 6, 6, 7]
  | _ => []
def Sd5_4_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 4, 7, 12, 13, 17, 19, 21, 23, 25, 27, 28, 33, 34, 36, 38, 40, 41, 42, 44, 45, 48, 49, 50, 51, 54]
  | _ => []
def Sd5_4_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 5, 9, 10, 10, 12, 12, 15, 17, 19]
  | _ => []
def Sd5_4_cbT : Nat → Nat → List Nat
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
  | 0 => checkCutEntry dom_d7_6 roots_d7_6 6 s ws hint
  | 1 => checkCutEntry dom_d13_4 roots_d13_4 5 s ws hint
  | 2 => checkCutEntry dom_d37_36 roots_d37_36 5 s ws hint
  | 3 => checkCutEntry dom_d69_68 roots_d69_68 5 s ws hint
  | 4 => checkCutEntry dom_d7_4 roots_d7_4 5 s ws hint
  | 5 => checkCutEntry dom_d77_68 roots_d77_68 4 s ws hint
  | 6 => checkCutEntry dom_d39_36 roots_d39_36 4 s ws hint
  | 7 => checkCutEntry dom_d21_20 roots_d21_20 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d77_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_20 _ hc
  · contradiction
theorem Sd5_4_cutHit_sound {u ys} (h : Sd5_4_cutHit u ys = true) : ¬ RunD dom_d5_4 Sd5_4_goalM u ys := Sd5_4_cutHitH_sound h
def Sd5_4_symsG : List (List (Nat × Nat)) := []
theorem Sd5_4_symsG_ok : Sd5_4_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_4 == dom_d5_4) && (applyMoves ms Sd5_4_goalM == Sd5_4_goalM)) = true := by decide +kernel
def Sd5_4_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd5_4_xsG : List Nat := [(5787125522518507520 * 18446744073709551616 + 5787125522518507520), (5787213825698693120 * 18446744073709551616 + 5787213825698693120)]
def Sd5_4_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_4_symsG cz (hk 0 cz)
def Sd5_4_oriC (zs : List Nat) : List Nat := capply dom_d5_4 Sd5_4_goalM (csel (ckeys Sd5_4_xsG Sd5_4_goalM zs) Sd5_4_netG) zs
def Sd5_4_ori (zs : List Nat) : List Nat := Sd5_4_oriP (Sd5_4_oriC zs)
theorem Sd5_4_ori_ok {u ys} (h : RunD dom_d5_4 Sd5_4_goalM u ys) : RunD dom_d5_4 Sd5_4_goalM u (Sd5_4_ori ys) :=
  pickMin_runD 0 (Sd5_4_oriC ys) (capply_runD (csel (ckeys Sd5_4_xsG Sd5_4_goalM ys) Sd5_4_netG) ys h) Sd5_4_symsG (Sd5_4_oriC ys) (hk 0 (Sd5_4_oriC ys)) Sd5_4_symsG_ok (capply_runD (csel (ckeys Sd5_4_xsG Sd5_4_goalM ys) Sd5_4_netG) ys h)
def Sd5_4_Z (s : Nat) := bar dom_d5_4 Sd5_4_goalM Sd5_4_pairsG Sd5_4_r1sG Sd5_4_r2sG Sd5_4_mpG Sd5_4_SD Sd5_4_SS Sd5_4_NN Sd5_4_htAt Sd5_4_idxH Sd5_4_ori 0 Sd5_4_pool6G Sd5_4_cutHitH s
theorem Sd5_4_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 0 i = true := by omega
theorem Sd5_4_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 1 i = true := by omega
theorem Sd5_4_z2 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 2 i = true := by omega
theorem Sd5_4_z3 : ∀ i, 0 ≤ i → i < 0 → Sd5_4_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_4_z4 : ∀ i, 0 ≤ i → i < 1 → Sd5_4_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd5_4_Z 4) 1 0 = true)
theorem Sd5_4_z5_0 : span (Sd5_4_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_4_z5_1 : span (Sd5_4_Z 5) 4 4 = true := by decide +kernel
theorem Sd5_4_z5 : ∀ i, 0 ≤ i → i < 8 → Sd5_4_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_4_z5_0 i (by omega) (by omega) else span_ok Sd5_4_z5_1 i (by omega) (by omega))
theorem Sd5_4_z6_0 : span (Sd5_4_Z 6) 4 0 = true := by decide +kernel
theorem Sd5_4_z6_1 : span (Sd5_4_Z 6) 2 4 = true := by decide +kernel
theorem Sd5_4_z6 : ∀ i, 0 ≤ i → i < 6 → Sd5_4_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_4_z6_0 i (by omega) (by omega) else span_ok Sd5_4_z6_1 i (by omega) (by omega))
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

def dom_d71_64 : Nat := (72340172838076673 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d71_64 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d71_64 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), ((4278255360 * 18446744073709551616 + 4278255360), 24), (18374966859414961920, 56)]
theorem lowT_d71_64 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d71_64 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d71_64 : Lower dom_d71_64 roots_d71_64 goalT 4 :=
  lower_iso isoMv_d71_64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d71_64

def dom_d67_64 : Nat := (1229782938247303441 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_64 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_64 : Lower dom_d67_64 roots_d67_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765409226768 * 18446744073709551616 + 0), 72, 76)] (by decide +kernel) (by decide +kernel) low_d71_64

def dom_d77_64 : Nat := (1407396358717445 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d77_64 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d77_64 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((3435973836 * 18446744073709551616 + 3435973836), 30), (14757395258967641292, 62), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d77_64 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d77_64 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d77_64 : Lower dom_d77_64 roots_d77_64 goalT 4 :=
  lower_iso isoMv_d77_64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d77_64

def dom_d97_64 : Nat := (1431655765 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d97_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def Sd97_64_pairsG : List (Nat × Nat) := [(66, 82), (68, 76), (70, 78), (70, 86), (72, 76), (72, 88), (74, 78), (74, 90), (80, 82), (80, 88), (84, 86), (84, 92)]
set_option maxRecDepth 100000 in
def Sd97_64_r1sG : List Nat := [66, 68, 70, 70, 72, 72, 74, 74, 80, 80, 84, 84]
set_option maxRecDepth 100000 in
def Sd97_64_r2sG : List Nat := [82, 76, 78, 86, 76, 88, 78, 90, 82, 88, 86, 92]
def Sd97_64_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd97_64_pool6G : List Nat := []
def Sd97_64_xsM : List Nat := roots_d97_64.map (· &&& dom_d97_64)
def Sd97_64_goalM : Nat := goalT &&& dom_d97_64
def Sd97_64_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd97_64_dictT : Nat → List Nat
  | 0 => [(1145324612 * 18446744073709551616 + 0), (1347440720 * 18446744073709551616 + 0), (1426085120 * 18446744073709551616 + 0), (1431633920 * 18446744073709551616 + 0)]
  | _ => []
def Sd97_64_wireAt (i : Nat) : Nat := (Sd97_64_dictT (i / 64)).getD (i % 64) 0
def Sd97_64_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd97_64_stT : Nat → Nat → List (List Nat)
  | 3 => Sd97_64_stT_L3
  | _ => fun _ => []
def Sd97_64_SS (s j : Nat) : List Nat := ((Sd97_64_stT s (j / 64)).getD (j % 64) []).map Sd97_64_wireAt
def Sd97_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd97_64_SS s j).map (fun w => (w, projBit Sd97_64_r1sG w, projBit Sd97_64_r2sG w))
theorem Sd97_64_SD_eq (s j : Nat) :
    Sd97_64_SD s j = (Sd97_64_SS s j).map (fun w => (w, projBit Sd97_64_r1sG w, projBit Sd97_64_r2sG w)) := rfl
def Sd97_64_htAt (s i : Nat) : Nat := hk 0 (Sd97_64_SS s i)
def Sd97_64_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd97_64_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd97_64_btT : Nat → Nat → List Nat
  | 3 => Sd97_64_btT_L3
  | _ => fun _ => []
def Sd97_64_btAt (s b : Nat) : Nat := (Sd97_64_btT s (b / 64)).getD (b % 64) 0
def Sd97_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd97_64_htAt s) (Sd97_64_NN s) h1 4 (Sd97_64_btAt s (h1 % Sd97_64_BM s))
def Sd97_64_idx (s : Nat) (zs : List Nat) : Nat := Sd97_64_idxH s (hk 0 zs)
def Sd97_64_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd97_64_CM : Nat → Nat
  | _ => 1
def Sd97_64_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd97_64_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd97_64_cbAt (s b : Nat) : Nat := (Sd97_64_cbT s (b / 64)).getD (b % 64) 0
def Sd97_64_cpAt (s i : Nat) : Nat := (Sd97_64_cpT s (i / 64)).getD (i % 64) 0
def Sd97_64_cvAt (k : Nat) : Nat :=
  let e := (Sd97_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd97_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd97_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd97_64_cpAt s) (fun k => Sd97_64_checkCutByIdx s ws (Sd97_64_cvAt k)) (h1 / Sd97_64_CM s) 12
    (Sd97_64_cbAt s (h1 % Sd97_64_CM s)) (Sd97_64_cbAt s (h1 % Sd97_64_CM s + 1))
def Sd97_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd97_64_cutHitH s (hk 0 ws) ws
theorem Sd97_64_cutHitH_sound {u ys} (h : Sd97_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d97_64 Sd97_64_goalM u ys := by
  unfold Sd97_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd97_64_checkCutByIdx u ys (Sd97_64_cvAt k) = true := hk1
  unfold Sd97_64_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd97_64_cutHit_sound {u ys} (h : Sd97_64_cutHit u ys = true) : ¬ RunD dom_d97_64 Sd97_64_goalM u ys := Sd97_64_cutHitH_sound h
def Sd97_64_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
theorem Sd97_64_symsG_ok : Sd97_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d97_64 == dom_d97_64) && (applyMoves ms Sd97_64_goalM == Sd97_64_goalM)) = true := by decide +kernel
def Sd97_64_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd97_64_xsG : List Nat := []
def Sd97_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd97_64_symsG cz (hk 0 cz)
def Sd97_64_oriC (zs : List Nat) : List Nat := capply dom_d97_64 Sd97_64_goalM (csel (ckeys Sd97_64_xsG Sd97_64_goalM zs) Sd97_64_netG) zs
def Sd97_64_ori (zs : List Nat) : List Nat := Sd97_64_oriP (Sd97_64_oriC zs)
theorem Sd97_64_ori_ok {u ys} (h : RunD dom_d97_64 Sd97_64_goalM u ys) : RunD dom_d97_64 Sd97_64_goalM u (Sd97_64_ori ys) :=
  pickMin_runD 0 (Sd97_64_oriC ys) (capply_runD (csel (ckeys Sd97_64_xsG Sd97_64_goalM ys) Sd97_64_netG) ys h) Sd97_64_symsG (Sd97_64_oriC ys) (hk 0 (Sd97_64_oriC ys)) Sd97_64_symsG_ok (capply_runD (csel (ckeys Sd97_64_xsG Sd97_64_goalM ys) Sd97_64_netG) ys h)
def Sd97_64_Z (s : Nat) := bar dom_d97_64 Sd97_64_goalM Sd97_64_pairsG Sd97_64_r1sG Sd97_64_r2sG Sd97_64_mpG Sd97_64_SD Sd97_64_SS Sd97_64_NN Sd97_64_htAt Sd97_64_idxH Sd97_64_ori 0 Sd97_64_pool6G Sd97_64_cutHitH s
theorem Sd97_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd97_64_Z 0 i = true := by omega
theorem Sd97_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd97_64_Z 1 i = true := by omega
theorem Sd97_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd97_64_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd97_64_z3 : ∀ i, 0 ≤ i → i < 1 → Sd97_64_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd97_64_Z 3) 1 0 = true)
theorem Sd97_64_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd97_64_NN s, Sd97_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd97_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd97_64_z3 i (Nat.zero_le i) hi
def Sd97_64_RootG (s : Nat) : Bool :=
  scr dom_d97_64 Sd97_64_goalM s Sd97_64_pool6G Sd97_64_xsM || Sd97_64_cutHit s (Sd97_64_ori Sd97_64_xsM) || found Sd97_64_SS Sd97_64_NN Sd97_64_idx s (Sd97_64_ori Sd97_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd97_64_rootChecked : span Sd97_64_RootG 1 3 = true := by decide +kernel
theorem Sd97_64_proper_failG : ∀ zs ∈ Sd97_64_xsM.sublists, zs ≠ Sd97_64_xsM → unorientedCov Sd97_64_pairsG zs = false := by decide +kernel
theorem Sd97_64_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d97_64 Sd97_64_goalM s Sd97_64_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd97_64_rootChecked s hmin (by omega)
  unfold Sd97_64_RootG at hr
  rw [scr_no Sd97_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd97_64_cutHit_sound hcut (Sd97_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd97_64_SD_eq (by decide +kernel) Sd97_64_ori_ok Sd97_64_cutHitH_sound Sd97_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd97_64_ori_ok h))
theorem Sd97_64_noCircuit : Lower dom_d97_64 roots_d97_64 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd97_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd97_64_proper_failG Sd97_64_noRunFull
theorem low_d97_64 : Lower dom_d97_64 roots_d97_64 goalT 4 := Sd97_64_noCircuit

def dom_d65_64 : Nat := (6148914691236517205 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d65_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd65_64_pairsG : List (Nat × Nat) := [(66, 82), (66, 98), (68, 76), (70, 78), (70, 86), (70, 102), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
set_option maxRecDepth 100000 in
def Sd65_64_r1sG : List Nat := [66, 66, 68, 70, 70, 70, 72, 72, 72, 74, 74, 74, 80, 80, 80, 84, 84, 84, 96, 96, 96, 100, 100, 100]
set_option maxRecDepth 100000 in
def Sd65_64_r2sG : List Nat := [82, 98, 76, 78, 86, 102, 76, 88, 104, 78, 90, 106, 82, 88, 112, 86, 92, 116, 98, 104, 112, 102, 108, 116]
def Sd65_64_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd65_64_pool6G : List Nat := []
def Sd65_64_xsM : List Nat := roots_d65_64.map (· &&& dom_d65_64)
def Sd65_64_goalM : Nat := goalT &&& dom_d65_64
def Sd65_64_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd65_64_dictT : Nat → List Nat
  | 0 => [(1431655765 * 18446744073709551616 + 0), (4919131752989213764 * 18446744073709551616 + 0), (5787213827046133840 * 18446744073709551616 + 0), (6124988953138320640 * 18446744073709551616 + 0), (6148820867675914240 * 18446744073709551616 + 0), (6148914689804861440 * 18446744073709551616 + 0), (6148914691236495360 * 18446744073709551616 + 0)]
  | _ => []
def Sd65_64_wireAt (i : Nat) : Nat := (Sd65_64_dictT (i / 64)).getD (i % 64) 0
def Sd65_64_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [1, 2, 3, 4, 5, 6]]
  | _ => []
def Sd65_64_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd65_64_stT : Nat → Nat → List (List Nat)
  | 5 => Sd65_64_stT_L5
  | 6 => Sd65_64_stT_L6
  | _ => fun _ => []
def Sd65_64_SS (s j : Nat) : List Nat := ((Sd65_64_stT s (j / 64)).getD (j % 64) []).map Sd65_64_wireAt
def Sd65_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd65_64_SS s j).map (fun w => (w, projBit Sd65_64_r1sG w, projBit Sd65_64_r2sG w))
theorem Sd65_64_SD_eq (s j : Nat) :
    Sd65_64_SD s j = (Sd65_64_SS s j).map (fun w => (w, projBit Sd65_64_r1sG w, projBit Sd65_64_r2sG w)) := rfl
def Sd65_64_htAt (s i : Nat) : Nat := hk 0 (Sd65_64_SS s i)
def Sd65_64_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd65_64_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1]
  | _ => []
def Sd65_64_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd65_64_btT : Nat → Nat → List Nat
  | 5 => Sd65_64_btT_L5
  | 6 => Sd65_64_btT_L6
  | _ => fun _ => []
def Sd65_64_btAt (s b : Nat) : Nat := (Sd65_64_btT s (b / 64)).getD (b % 64) 0
def Sd65_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd65_64_htAt s) (Sd65_64_NN s) h1 4 (Sd65_64_btAt s (h1 % Sd65_64_BM s))
def Sd65_64_idx (s : Nat) (zs : List Nat) : Nat := Sd65_64_idxH s (hk 0 zs)
def Sd65_64_hdT : Nat → List (Nat × Nat)
  | 0 => [(2, 0), (3, 0), (0, 0), (1, 0)]
  | _ => []
def Sd65_64_CM : Nat → Nat
  | 4 => 3
  | 5 => 13
  | _ => 1
def Sd65_64_cpT_L4 : Nat → List Nat
  | 0 => [25676537659392, 93281262174210, 83662539194369, 86847590760450]
  | _ => []
def Sd65_64_cpT_L5 : Nat → List Nat
  | 0 => [208275898371, 6776061624323, 9102291435523, 13005082984448, 20606392926210, 12334063419395, 16405652307970, 247177216003, 595259162627, 12596629995523, 14138419707906, 20247830134787, 21526445096962, 9063793950722, 2833542676481, 13408185483266, 863141429250, 20927103238145, 15631175778307, 8120974311427, 10430994513922, 2848720683010, 19901446488067, 16626616107011]
  | _ => []
def Sd65_64_cpT : Nat → Nat → List Nat
  | 4 => Sd65_64_cpT_L4
  | 5 => Sd65_64_cpT_L5
  | _ => fun _ => []
def Sd65_64_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd65_64_cbT_L5 : Nat → List Nat
  | 0 => [0, 4, 5, 5, 7, 11, 13, 14, 16, 18, 19, 21, 23, 24]
  | _ => []
def Sd65_64_cbT : Nat → Nat → List Nat
  | 4 => Sd65_64_cbT_L4
  | 5 => Sd65_64_cbT_L5
  | _ => fun _ => []
def Sd65_64_cbAt (s b : Nat) : Nat := (Sd65_64_cbT s (b / 64)).getD (b % 64) 0
def Sd65_64_cpAt (s i : Nat) : Nat := (Sd65_64_cpT s (i / 64)).getD (i % 64) 0
def Sd65_64_cvAt (k : Nat) : Nat :=
  let e := (Sd65_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd65_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d67_64 roots_d67_64 5 s ws hint
  | 1 => checkCutEntry dom_d77_64 roots_d77_64 4 s ws hint
  | 2 => checkCutEntry dom_d69_68 roots_d69_68 5 s ws hint
  | 3 => checkCutEntry dom_d97_64 roots_d97_64 4 s ws hint
  | _ => false
def Sd65_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd65_64_cpAt s) (fun k => Sd65_64_checkCutByIdx s ws (Sd65_64_cvAt k)) (h1 / Sd65_64_CM s) 12
    (Sd65_64_cbAt s (h1 % Sd65_64_CM s)) (Sd65_64_cbAt s (h1 % Sd65_64_CM s + 1))
def Sd65_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd65_64_cutHitH s (hk 0 ws) ws
theorem Sd65_64_cutHitH_sound {u ys} (h : Sd65_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d65_64 Sd65_64_goalM u ys := by
  unfold Sd65_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd65_64_checkCutByIdx u ys (Sd65_64_cvAt k) = true := hk1
  unfold Sd65_64_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d77_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_64 _ hc
  · contradiction
theorem Sd65_64_cutHit_sound {u ys} (h : Sd65_64_cutHit u ys = true) : ¬ RunD dom_d65_64 Sd65_64_goalM u ys := Sd65_64_cutHitH_sound h
def Sd65_64_symsG : List (List (Nat × Nat)) := []
theorem Sd65_64_symsG_ok : Sd65_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d65_64 == dom_d65_64) && (applyMoves ms Sd65_64_goalM == Sd65_64_goalM)) = true := by decide +kernel
def Sd65_64_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd65_64_xsG : List Nat := [(6148820867675914240 * 18446744073709551616 + 0), (6148914689804861440 * 18446744073709551616 + 0)]
def Sd65_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd65_64_symsG cz (hk 0 cz)
def Sd65_64_oriC (zs : List Nat) : List Nat := capply dom_d65_64 Sd65_64_goalM (csel (ckeys Sd65_64_xsG Sd65_64_goalM zs) Sd65_64_netG) zs
def Sd65_64_ori (zs : List Nat) : List Nat := Sd65_64_oriP (Sd65_64_oriC zs)
theorem Sd65_64_ori_ok {u ys} (h : RunD dom_d65_64 Sd65_64_goalM u ys) : RunD dom_d65_64 Sd65_64_goalM u (Sd65_64_ori ys) :=
  pickMin_runD 0 (Sd65_64_oriC ys) (capply_runD (csel (ckeys Sd65_64_xsG Sd65_64_goalM ys) Sd65_64_netG) ys h) Sd65_64_symsG (Sd65_64_oriC ys) (hk 0 (Sd65_64_oriC ys)) Sd65_64_symsG_ok (capply_runD (csel (ckeys Sd65_64_xsG Sd65_64_goalM ys) Sd65_64_netG) ys h)
def Sd65_64_Z (s : Nat) := bar dom_d65_64 Sd65_64_goalM Sd65_64_pairsG Sd65_64_r1sG Sd65_64_r2sG Sd65_64_mpG Sd65_64_SD Sd65_64_SS Sd65_64_NN Sd65_64_htAt Sd65_64_idxH Sd65_64_ori 0 Sd65_64_pool6G Sd65_64_cutHitH s
theorem Sd65_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd65_64_Z 0 i = true := by omega
theorem Sd65_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd65_64_Z 1 i = true := by omega
theorem Sd65_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd65_64_Z 2 i = true := by omega
theorem Sd65_64_z3 : ∀ i, 0 ≤ i → i < 0 → Sd65_64_Z 3 i = true := by omega
theorem Sd65_64_z4 : ∀ i, 0 ≤ i → i < 0 → Sd65_64_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_64_z5 : ∀ i, 0 ≤ i → i < 2 → Sd65_64_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd65_64_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_64_z6 : ∀ i, 0 ≤ i → i < 1 → Sd65_64_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd65_64_Z 6) 1 0 = true)
theorem Sd65_64_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd65_64_NN s, Sd65_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd65_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_64_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_64_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_64_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_64_z6 i (Nat.zero_le i) hi
def Sd65_64_RootG (s : Nat) : Bool :=
  scr dom_d65_64 Sd65_64_goalM s Sd65_64_pool6G Sd65_64_xsM || Sd65_64_cutHit s (Sd65_64_ori Sd65_64_xsM) || found Sd65_64_SS Sd65_64_NN Sd65_64_idx s (Sd65_64_ori Sd65_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_64_rootChecked : span Sd65_64_RootG 3 4 = true := by decide +kernel
theorem Sd65_64_proper_failG : ∀ zs ∈ Sd65_64_xsM.sublists, zs ≠ Sd65_64_xsM → unorientedCov Sd65_64_pairsG zs = false := by decide +kernel
theorem Sd65_64_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d65_64 Sd65_64_goalM s Sd65_64_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd65_64_rootChecked s hmin (by omega)
  unfold Sd65_64_RootG at hr
  rw [scr_no Sd65_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd65_64_cutHit_sound hcut (Sd65_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd65_64_SD_eq (by decide +kernel) Sd65_64_ori_ok Sd65_64_cutHitH_sound Sd65_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd65_64_ori_ok h))
theorem Sd65_64_noCircuit : Lower dom_d65_64 roots_d65_64 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd65_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd65_64_proper_failG Sd65_64_noRunFull
theorem low_d65_64 : Lower dom_d65_64 roots_d65_64 goalT 7 := Sd65_64_noCircuit

def dom_d13_0 : Nat := (1407396358717445 * 18446744073709551616 + 1407396358717445)
set_option maxRecDepth 100000 in
def roots_d13_0 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_0 : Lower dom_d13_0 roots_d13_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1407396358717445 * 18446744073709551616 + 0), 18, 82)] (by decide +kernel) (by decide +kernel) low_d77_64

def dom_d11_8 : Nat := (1224997790627664128 * 18446744073709551616 + 1224997790627664128)
set_option maxRecDepth 100000 in
def roots_d11_8 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_8 : Lower dom_d11_8 roots_d11_8 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1152939097061330944 * 18446744073709551616 + 1152939097061330944), 72, 76)] (by decide +kernel) (by decide +kernel) low_d15_8

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 74, 78)] (by decide +kernel) (by decide +kernel) low_d7_6

def dom_d37_32 : Nat := (361700864106168320 * 18446744073709551616 + 361700864106168320)
set_option maxRecDepth 100000 in
def roots_d37_32 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d37_32 : Lower dom_d37_32 roots_d37_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((289360691284934656 * 18446744073709551616 + 289360691284934656), 96, 98)] (by decide +kernel) (by decide +kernel) low_d39_32

def dom_d23_16 : Nat := (72339069031481344 * 18446744073709551616 + 72339069031481344)
set_option maxRecDepth 100000 in
def roots_d23_16 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_16 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d23_16 : Lower dom_d15_8 roots_d15_8 (applyMoves isoMv_d23_16 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_8
theorem low_d23_16 : Lower dom_d23_16 roots_d23_16 goalT 4 :=
  lower_iso isoMv_d23_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_16

def dom_d21_16 : Nat := (361695345157406720 * 18446744073709551616 + 361695345157406720)
set_option maxRecDepth 100000 in
def roots_d21_16 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_16 : Lower dom_d21_16 roots_d21_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((289356276125925376 * 18446744073709551616 + 289356276125925376), 80, 82)] (by decide +kernel) (by decide +kernel) low_d23_16

def dom_d81_64 : Nat := (93823560602965 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d81_64 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def isoMv_d81_64 : List (Nat × Nat) := [((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d81_64 : Lower dom_d97_64 roots_d97_64 (applyMoves isoMv_d81_64 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d97_64
theorem low_d81_64 : Lower dom_d81_64 roots_d81_64 goalT 4 :=
  lower_iso isoMv_d81_64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d81_64

def dom_d17_0 : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
set_option maxRecDepth 100000 in
def roots_d17_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_0 : Lower dom_d17_0 roots_d17_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((93823560602965 * 18446744073709551616 + 0), 12, 76)] (by decide +kernel) (by decide +kernel) low_d81_64

def dom_d33_0 : Nat := (1431655765 * 18446744073709551616 + 1431655765)
set_option maxRecDepth 100000 in
def roots_d33_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d33_0 : Lower dom_d33_0 roots_d33_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1431655765 * 18446744073709551616 + 0), 12, 76)] (by decide +kernel) (by decide +kernel) low_d97_64

def dom_d15_10 : Nat := (288234774265332736 * 18446744073709551616 + 288234774265332736)
set_option maxRecDepth 100000 in
def roots_d15_10 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_10 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (14757395258967641292, 62), ((3435973836 * 18446744073709551616 + 3435973836), 30), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d15_10 : Lower dom_d77_68 roots_d77_68 (applyMoves isoMv_d15_10 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d77_68
theorem low_d15_10 : Lower dom_d15_10 roots_d15_10 goalT 4 :=
  lower_iso isoMv_d15_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_10

def dom_d11_10 : Nat := (4899991162510656512 * 18446744073709551616 + 4899991162510656512)
set_option maxRecDepth 100000 in
def roots_d11_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_10 : Lower dom_d11_10 roots_d11_10 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 74, 78)] (by decide +kernel) (by decide +kernel) low_d15_10

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (18, 82), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 82), (66, 98), (68, 76), (70, 78), (70, 86), (70, 102), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [12, 14, 18, 22, 24, 24, 26, 26, 28, 28, 30, 30, 34, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 66, 66, 68, 70, 70, 70, 72, 72, 72, 74, 74, 74, 80, 80, 80, 84, 84, 84, 96, 96, 96, 100, 100, 100]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [76, 78, 82, 86, 56, 88, 58, 90, 60, 92, 62, 94, 98, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 82, 98, 76, 78, 86, 102, 76, 88, 104, 78, 90, 106, 82, 88, 112, 86, 92, 116, 98, 104, 112, 102, 108, 116]
def Sd1_0_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 17
  | 6 => 38
  | 7 => 55
  | 8 => 12
  | 9 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(5787213827046133840 * 18446744073709551616 + 5787213827046133840), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148914618220937216 * 18446744073709551616 + 6148820866244280320), (6148914691236517205 * 18446744073709551616 + 0), (6148914618220959044 * 18446744073709551616 + 6148820866244280320), (6148914691236495360 * 18446744073709551616 + 0), (6144129543616877892 * 18446744073709551616 + 0), (6148820866244280320 * 18446744073709551616 + 6148820866244280320), (6148914618222051328 * 18446744073709551616 + 6148820867675914240), (6148914691235403076 * 18446744073709551616 + 6148914689804861440), (6144129543616856064 * 18446744073709551616 + 0), (6148820867675914240 * 18446744073709551616 + 0), (6148914616790417408 * 18446744073709551616 + 6148820866244280320), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (4919131752989213764 * 18446744073709551616 + 4919131752989213764), (6148914326158726400 * 18446744073709551616 + 6148820866244280320), (6144129542186336256 * 18446744073709551616 + 0), (6148820867674800128 * 18446744073709551616 + 6148820866244280320), (6148914691236495360 * 18446744073709551616 + 6148914691236495360), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6144129543616877892 * 18446744073709551616 + 6144129543616877892), (93824992215040 * 18446744073709551616 + 93824992215040), (6144129543616856064 * 18446744073709551616 + 6144129543616856064), (6124988953138320640 * 18446744073709551616 + 0), (6148914326164296960 * 18446744073709551616 + 6124988953138320640), (93751976678724 * 18446744073709551616 + 93751976678724), (6148914618222073156 * 18446744073709551616 + 6148820867675914240), (6148820866244280320 * 18446744073709551616 + 0), (6148914691235381248 * 18446744073709551616 + 6148914689804861440), (93824992236885 * 18446744073709551616 + 93824992236885), (6148914326158726400 * 18446744073709551616 + 6148914326158726400), (6148914691230946560 * 18446744073709551616 + 0), 6148914691236517205, (1431655765 * 18446744073709551616 + 1431655765), (23925738098196565 * 18446744073709551616 + 23925738098196565), (6148895926238069828 * 18446744073709551616 + 6148895926238069828), (93823560602965 * 18446744073709551616 + 93823560602965), (4785147619639313 * 18446744073709551616 + 6148914691236517205), (6124895494649937920 * 18446744073709551616 + 6124895494649937920), (6148914326164296960 * 18446744073709551616 + 6148914326164296960), (21845 * 18446744073709551616 + 6148914691236517205), (1431655765 * 18446744073709551616 + 6148914691236517205), (365072220245 * 18446744073709551616 + 6148914691236517205), (6148914691236495360 * 18446744073709551616 + 6148914689804861440), (6148914324732641280 * 18446744073709551616 + 6148914324732641280), (6148914691230946560 * 18446744073709551616 + 6148914691230946560), (6148820867675936085 * 18446744073709551616 + 6148820867675936085), (6124989318210540885 * 18446744073709551616 + 6124989318210540885)]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 1, 4, 5]]
  | _ => []
def Sd1_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 6, 7, 5], [0, 1, 8, 9, 3], [0, 1, 10, 7, 3], [0, 1, 6, 11, 12], [0, 1, 11, 4, 13], [14, 0, 1, 15, 5], [0, 1, 16, 17, 3], [0, 1, 4, 18, 3]]
  | _ => []
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 6, 7, 18, 3], [0, 1, 6, 19, 13, 5], [0, 1, 16, 19, 9, 3], [0, 1, 20, 7, 5, 3], [21, 14, 0, 1, 3], [0, 1, 6, 7, 11, 13], [0, 1, 22, 7, 3], [14, 0, 23, 1, 7, 5], [0, 6, 11, 19, 24, 13], [0, 1, 10, 19, 13, 3], [0, 1, 6, 17, 13, 3], [25, 0, 1, 19, 13, 3], [14, 0, 1, 15, 18, 3], [0, 1, 6, 11, 26, 13], [0, 1, 19, 4, 13, 3], [0, 1, 6, 27, 19, 13], [0, 1, 6, 19, 28, 3]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[29, 0, 1, 20, 19, 13, 3], [14, 0, 1, 7, 30, 18, 3], [14, 0, 1, 11, 19, 13, 31], [0, 1, 20, 7, 18, 3], [0, 1, 16, 6, 19, 13, 3], [29, 14, 0, 1, 18, 3], [32, 33, 34, 14, 0, 19], [32, 14, 0, 1, 7, 18], [34, 14, 0, 1, 7, 18, 3], [0, 1, 7, 35, 18, 3], [0, 1, 6, 19, 13, 18, 3], [33, 0, 1, 6, 19, 3], [33, 34, 0, 20, 19, 3], [32, 33, 36, 14, 0, 1], [34, 14, 0, 7, 18, 3], [37, 0, 1, 6, 19, 13, 3], [33, 14, 0, 38, 39, 3], [0, 1, 6, 19, 13, 9, 3], [33, 0, 1, 6, 19, 13, 3], [0, 1, 20, 19, 13, 5, 3], [37, 0, 1, 19, 13, 3], [33, 36, 0, 1, 20, 3], [33, 36, 34, 14, 0, 3], [0, 1, 20, 7, 11, 13, 3], [14, 0, 1, 7, 5, 3], [40, 14, 0, 1, 19, 13, 3], [33, 14, 0, 38, 39, 13, 3], [0, 1, 6, 11, 19, 13], [14, 0, 23, 1, 19, 13, 5], [0, 20, 11, 19, 24, 13, 3], [41, 0, 1, 20, 19, 13, 3], [14, 0, 1, 19, 15, 13, 3], [0, 1, 20, 27, 19, 13, 3], [0, 1, 6, 7, 19, 13, 3], [32, 33, 0, 1, 20, 19], [42, 14, 0, 1, 19, 13, 3], [14, 0, 23, 1, 7, 18, 3], [0, 1, 22, 19, 13, 3]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[14, 0, 1, 11, 19, 13, 43, 3], [14, 0, 23, 1, 7, 19, 13, 3], [14, 0, 1, 19, 13, 5, 3], [33, 36, 14, 0, 1, 13, 3], [14, 0, 1, 7, 18, 3], [14, 0, 1, 11, 19, 24, 13, 3], [33, 36, 14, 0, 1, 3], [14, 0, 23, 1, 19, 13, 18, 3], [33, 14, 0, 1, 11, 19, 13, 3], [36, 14, 0, 1, 11, 13, 3], [0, 1, 6, 19, 13, 3], [32, 33, 14, 0, 1, 19, 13], [33, 14, 0, 1, 11, 19, 3], [32, 33, 14, 0, 1, 19], [0, 1, 20, 7, 19, 13, 3], [14, 0, 1, 19, 44, 13, 3], [0, 1, 20, 19, 13, 18, 3], [34, 0, 20, 19, 13, 3], [33, 36, 14, 0, 1, 19, 13, 3], [14, 0, 1, 11, 19, 13, 45, 3], [29, 14, 0, 1, 19, 13, 3], [34, 14, 0, 7, 19, 13, 3], [34, 14, 0, 19, 13, 18, 3], [33, 14, 0, 23, 1, 19, 3], [33, 14, 0, 23, 1, 19, 13, 3], [14, 0, 1, 7, 11, 13, 3], [34, 14, 0, 1, 7, 19, 13, 3], [34, 14, 0, 1, 19, 13, 18, 3], [33, 14, 0, 1, 19, 39, 3], [33, 0, 1, 20, 19, 3], [33, 14, 0, 1, 19, 39, 13, 3], [33, 0, 1, 20, 19, 13, 3], [33, 14, 0, 1, 7, 19, 3], [33, 34, 14, 0, 19, 13, 3], [33, 34, 14, 0, 19, 3], [33, 14, 0, 1, 19, 46, 3], [14, 0, 1, 19, 13, 31, 3], [0, 1, 20, 11, 19, 13, 3], [32, 14, 0, 1, 19, 39, 13], [41, 14, 0, 1, 19, 13, 3], [32, 0, 1, 20, 19, 13], [34, 14, 0, 11, 19, 13, 3], [32, 14, 0, 1, 7, 19, 13], [33, 14, 0, 38, 1, 19, 13, 3], [36, 14, 0, 38, 1, 13, 3], [33, 34, 14, 0, 1, 19, 13, 3], [33, 14, 0, 38, 1, 19, 3], [14, 0, 1, 7, 19, 30, 13, 3], [14, 0, 1, 27, 19, 13, 3], [33, 34, 14, 0, 1, 19, 3], [0, 1, 7, 19, 35, 13, 3], [32, 14, 0, 1, 19, 13, 18], [32, 34, 14, 0, 19, 13], [14, 0, 38, 39, 13, 3], [36, 14, 0, 1, 47, 13, 3]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[14, 0, 1, 19, 39, 13, 3], [34, 14, 0, 19, 13, 3], [33, 14, 0, 1, 19, 3], [0, 1, 20, 19, 13, 3], [14, 0, 1, 11, 19, 13, 3], [14, 0, 23, 1, 19, 13, 3], [32, 14, 0, 1, 19, 13], [33, 14, 0, 1, 19, 13, 3], [14, 0, 1, 7, 19, 13, 3], [14, 0, 38, 1, 19, 13, 3], [34, 14, 0, 1, 19, 13, 3], [14, 0, 1, 19, 13, 18, 3]]
  | _ => []
def Sd1_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[14, 0, 1, 19, 13, 3]]
  | _ => []
def Sd1_0_stT : Nat → Nat → List (List Nat)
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
  | 3 => 4
  | 4 => 13
  | 5 => 26
  | 6 => 58
  | 7 => 83
  | 8 => 19
  | 9 => 2
  | _ => 1
def Sd1_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 1, 1]
  | _ => []
def Sd1_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 6, 8]
  | _ => []
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 4, 4, 4, 4, 4, 4, 5, 6, 7, 7, 8, 9, 9, 11, 13, 14, 14, 14, 15, 15, 17]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 8, 8, 10, 10, 11, 12, 12, 12, 12, 13, 14, 15, 16, 16, 18, 18, 18, 18, 19, 22, 22, 23, 25, 25, 25, 25, 26, 28, 28, 28, 28, 28, 28, 29, 30, 31, 31, 31, 31, 33, 36, 36, 37, 38, 38]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 2, 2, 3, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 8, 9, 11, 12, 13, 13, 14, 14, 14, 16, 19, 20, 20, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 25, 26, 27, 28, 28, 28, 28, 29, 29, 30, 31, 31, 33, 33, 33, 33, 34, 34, 34, 35, 35, 35]
  | 1 => [37, 37, 39, 40, 41, 41, 42, 43, 44, 45, 46, 48, 48, 51, 54, 54, 54, 54, 54]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 4, 4, 5, 6, 6, 7, 7, 7, 8, 8, 10, 11, 12, 12]
  | _ => []
def Sd1_0_btT_L9 : Nat → List Nat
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
  | _ => fun _ => []
def Sd1_0_btAt (s b : Nat) : Nat := (Sd1_0_btT s (b / 64)).getD (b % 64) 0
def Sd1_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_0_htAt s) (Sd1_0_NN s) h1 4 (Sd1_0_btAt s (h1 % Sd1_0_BM s))
def Sd1_0_idx (s : Nat) (zs : List Nat) : Nat := Sd1_0_idxH s (hk 0 zs)
def Sd1_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(1249909336708097, 0), (881345312330754, 0), (5, 0), (528643, 0), (881345312330753, 0), (1993450098791426, 0), (1156727227139, 0), (0, 0), (1203434717953, 0), (843874822, 0), (1158451713, 0), (864127554305, 0), (839684614, 0), (3, 0), (1736010109697, 0), (266497, 0), (864635618049, 0), (9, 0), (1157894658, 0), (1736010109698, 0), (1065216, 0), (1203434164993, 0), (864127554306, 0), (1, 0), (843874816, 0), (266504, 0), (558383617, 0), (843874817, 0), (10, 0), (1203434717952, 0), (1157894657, 0), (843874818, 0), (6, 0), (1381024259, 0), (864635618050, 0), (1129366019, 0), (558383616, 0), (1156693672707, 0), (8, 0), (1135029261057, 0), (4, 0), (7, 0), (1135029261058, 0), (266498, 0), (2, 0), (843584003, 0), (13, 0), (1203434717954, 0), (822870532, 0), (1671849841410, 0), (839127554, 0), (1158435328, 0), (25223682, 0), (93094400, 0), (73987, 0), (41219, 0), (42000897, 0), (57601, 0), (41217, 0), (272687617, 0), (93094401, 0), (621564417, 0), (1158451714, 0), (24832, 0)]
  | 1 => [(1107563010, 0), (1102083, 0), (1107563009, 0), (73985, 0), (42000896, 0), (1097987, 0), (25223681, 0), (272654849, 0), (1158447617, 0), (889737730, 0), (1108115970, 0), (819457, 0), (272654850, 0), (57602, 0), (1085699, 0), (889737728, 0), (25223680, 0), (42017282, 0), (819462, 0), (93372929, 0), (41222, 0), (843874819, 0), (24838, 0), (25240064, 0), (786692, 0), (57606, 0), (93094402, 0), (25240066, 0), (545025, 0), (24834, 0), (1081606, 0), (843321857, 0), (823558, 0), (889737729, 0), (528648, 0), (1065217, 0), (1158447618, 0), (1097990, 0), (266505, 0), (894468610, 0), (819458, 0), (73984, 0), (839127553, 0), (272687618, 0), (1347191298, 0), (41218, 0), (57600, 0), (93372928, 0), (1158435329, 0), (356557312, 0), (73986, 0), (42000898, 0), (843321858, 0), (11, 0), (823555, 0), (93356545, 0), (803076, 0), (1347469827, 0), (93356544, 0), (1108115968, 0), (1158451712, 0), (272671234, 0), (58794497, 0), (823553, 0)]
  | 2 => [(272704001, 0), (545024, 0), (1081601, 0), (1065218, 0), (58794496, 0), (540929, 0), (1158435330, 0), (73990, 0), (1347191297, 0), (58794498, 0), (1158447616, 0), (823554, 0), (819456, 0), (272704002, 0), (1065222, 0), (1081600, 0), (856323, 0), (1081602, 0), (540928, 0), (1108115969, 0), (93372930, 0), (1364230658, 0), (558383618, 0), (1363968514, 0), (625009152, 0), (24833, 0), (25207298, 0), (823552, 0), (545026, 0), (25240065, 0), (12, 0), (621564416, 0), (1158173184, 0), (819459, 0), (41216, 0), (57603, 0), (540930, 0), (807169, 0), (1097984, 0), (807168, 0), (573696, 0), (852227, 0), (803072, 0), (577792, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 4 => 8
  | 5 => 47
  | 6 => 257
  | 7 => 278
  | 8 => 14
  | _ => 1
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [7823672082436, 27382745595911, 32981528084489, 11764340948994, 31182364016644, 2221484802050, 30492660989960, 2044580528130, 17691016232965, 18920063434758, 327130021888, 620013813761, 6111280365571, 27195664564225]
  | _ => []
def Sd1_0_cpT_L5 : Nat → List Nat
  | 0 => [5391108341783, 186781073416, 218899611660, 1000107671574, 2126496661534, 5543184629802, 2307555131421, 2373546803233, 2888574304294, 3050757292072, 3808067715090, 453414879241, 946489982996, 488385871879, 539029536771, 4260720279576, 1980734111751, 119015211018, 3039836110851, 3446664921108, 3873749991468, 3665167843371, 3077359009794, 3496492597266, 4126607933485, 5331514490910, 4364482576406, 5179014774799, 426956685327, 1135667773463, 1349113348122, 4162728624136, 5950251073582, 787220398098, 2317023969282, 3047247642626, 473109102594, 2226262245387, 4130876030979, 5667700473858, 3418526580738, 5191535296546, 944756621331, 2246209372192, 2669281607716, 2812201336834, 1319929118722, 3663419605034, 1298045206553, 1625595772956, 3281304158216, 232907866125, 1256413462552, 4830463131673, 5735317176352, 2249293168654, 3466864164905, 213380497419, 2567080902690, 4208517251118, 5399045079042, 973286014997, 1896895217693, 4539426603016]
  | 1 => [21929066505, 428860571664, 2079849054233, 551902183441, 4949455732783, 4774962724907, 5718077669404, 2851624910885, 5452387385379, 2173546594335, 2847696420899, 5710470709297, 1371991375899, 5288111570992, 5590617161767, 2677131968539, 4404808122384, 5546653581331, 236411420686, 2228539293699, 4857424838667, 1150454988802, 2955074404391, 3602818990097, 5398021013551, 2640684056611, 4022932602904, 5637573443626, 3411674726418]
  | _ => []
def Sd1_0_cpT_L6 : Nat → List Nat
  | 0 => [50589794317, 450182250626, 464823386136, 818334924906, 1045739208769, 844678955146, 867503636539, 993443971075, 91827339315, 352743129207, 568732614712, 697320210495, 93653041226, 437223882821, 812796936228, 925700325404, 41596026940, 381041377332, 1011784876034, 301455114353, 93183213641, 162046541887, 580832788620, 674012069926, 1067479662685, 212827766841, 91817508891, 697118425126, 1030392184895, 543960530969, 597993324616, 752335192213, 592211607555, 1038176944158, 889259425820, 6505889818, 219103821847, 415619547164, 864711606296, 1041278042138, 1091659759764, 108291686443, 589815152764, 1012824604679, 210160517133, 563087999030, 489301934164, 191986663487, 819686801559, 842250584133, 550899089446, 609590509586, 70976274460, 409361580034, 929514061826, 378458603560, 412363784317, 1016531648544, 223016976424, 558837530670, 604405497881, 520119386249, 692092338179, 412134998080]
  | 1 => [519653490729, 504408309788, 585593323589, 912168452140, 1023804309511, 126932746299, 714721460361, 305926373490, 705030520926, 1056133742687, 226568503397, 495726624903, 911400960089, 959955468365, 275041812515, 649478275095, 684018565193, 126167875587, 456833105992, 687012970640, 217388482659, 277500395583, 825019596815, 934947848235, 80384950287, 257713831949, 265928441896, 788122959938, 99071950886, 767893766154, 485717901446, 506046251085, 695846502489, 784192962586, 346797965352, 468958773358, 437566439554, 891963441237, 917750480950, 1016999575639, 866315272194, 155271102550, 163048259655, 201969303562, 251499642950, 96030294091, 927026446374, 568219729998, 252258812010, 564332331033, 236590530586, 944365109330, 701818208327, 853333573635, 338376327263, 881753325596, 321734443036, 730376568886, 441801441303, 946688884738, 121886081104, 614772375598, 839675150366, 183677157468]
  | 2 => [1002711613598, 34484060218, 109461635128, 458820026381, 628922712091, 711166197801, 359628668930, 436283047971, 480048775198, 170830069849, 219384578125, 275029491737, 287409111043, 797556408373, 587521065053, 917370109954, 788107689986, 947008766107, 747889492116, 129664942095, 158168449111, 846256340994, 58998784054, 102277775436, 47019720765, 145241735253, 204563546140, 499309150232, 780211650668, 336375513204, 763360313368, 339117604981, 340420001910, 619899715591, 678997983375, 870376931368, 891593162906, 20146683957, 237788135526, 279295557672, 488951185543, 496728342656, 585179725950, 879562915863, 190187044958, 207129935900, 328750333982, 368497000476, 57451937794, 69799116866, 823621255278, 208267837476, 651808669732, 68364730432, 358288326736, 365487390840, 412036563062, 864929316902, 962035187742, 283607367704, 544333758484, 624004169745, 334713585739, 353217675279]
  | 3 => [997978406922, 904874819620, 242618204264, 457618030594, 455566164100, 514713911420, 667981381655, 1045907636226, 164950048812, 318943854685, 340248297545, 425108701313, 695332438019, 935666778262, 142366605352, 356176167024, 689071063129, 696848220219, 791875878939, 643001942046, 1085039050806, 159631736920, 967411892241, 772798873631, 793531056152, 921201148018, 1022543528095, 1079389651001, 693472591895, 827687960728, 946659852305, 140384796731, 523931877412, 610895855657, 341370273827, 500834566170, 760515723389, 170981457958, 717158547573, 823815176232, 130039873617, 409710559292, 59764244542, 584253374504, 671886082071, 375273881709, 75560976444, 715574411411, 859007352859, 510463311874, 710133415966, 2228158488, 701702799505, 970232954920, 76679741468, 83509575747, 240161652839, 594649219079, 827285504038, 1007460024400, 1024026280096, 622208745589, 330159751283, 386881355900]
  | 4 => [618347757651, 259542548588, 265286582274, 308862779420, 185587662941, 398109179906, 806420217892, 29287972904, 205433208870, 650669916296, 206833778783, 423694761986, 289649721368, 544356892732, 17821466664, 96886456350, 955744321656, 55247241257, 78277771333, 338818760761, 733444178026, 87770202183, 89315672071, 130744189005, 583302316047, 495047278651, 725831516249, 1009625268226, 373711241240, 852743815245, 975957721245, 1034056368194, 521824239623, 70518046746, 898066022423, 395034689546, 1093841780772, 859450572874, 210706563169, 345925287943, 832447053977, 1002883514395, 525531283594, 890839826460, 991615254554, 80844226630, 582827638835, 732994863192, 207843098720, 86714613798, 299626266736, 827416903718, 854421012520, 619614175302, 218260242532, 794546077804, 16903176243, 790111911964, 915187236955, 932611227650, 462679310454, 292840275999, 250731102304, 421450285184]
  | 5 => [458267295771, 309393358878, 767282511875, 134629752870, 236185911298, 489627189384, 776347189307, 200618016824, 485406670925, 997037244443, 112172925005, 563007193126, 624319201420, 848163307550, 20073742388, 21610102838, 70893764675, 167225983002, 368612474966, 625115136085, 452421025923, 1073878597695, 135508262994, 376301420667, 598775955492, 1046077243433, 1058629812286, 621570162747, 13685948466, 405196570649, 414524309630, 705995931674, 983367483416, 903522287771, 71004454980, 215252795490, 463245344844, 114100994126, 959047794729, 279074766959, 826085736450, 692326170660, 1009568186395, 109479264258, 52425261058, 264933539867, 800862437469, 820279115778, 69706711105, 1042475384860, 645291966467, 914935971924, 64158957631, 251734392937, 1042224054298, 1066613866608, 142409269276, 995096395920, 724290699376, 999828226068, 350870372407, 8308785176, 312325308521, 79367503875]
  | 6 => [35776299067, 128899350535, 191871123484, 270793310210, 477530619928, 602323353741, 1041620664463, 497885904913, 955092238492, 240305242152, 88718508104, 116938637391, 920251138101, 522924916763, 759822548994, 966666944591, 688351936539, 796925427853, 124772810755, 141149929556, 496311861384, 539477999646, 812500844580, 268062228589, 472425300101, 1064766668841, 186489307172, 890992394242, 976232644667, 640272039949, 1083688943763, 131888513051, 512445186158, 675818242126, 218577240087, 459578081318, 1078247948318, 397310623770, 1071902294056, 1083356414082, 635445837966, 706988408873, 725852684328, 397839040617, 824237228152, 160343195718, 997045305451, 588250218539, 704028672002, 717532168277, 929088077834, 936080572442, 965984714868, 986462290003, 30794514489, 966116900866, 418719793279, 925822156807, 171137695834, 396942966797, 979377586282, 156821618691, 1018784448648, 110914764874]
  | 7 => [574948311135, 92956131368, 277207842926, 777840427010, 942054375431, 517586616420, 956578398276, 367908618284, 632014438420, 108047433752, 1067695800451, 1069218267153, 136530165843, 300641746984, 306937528386, 391265845278, 775648968761, 966389137448, 424974286888, 713856843922, 997453660173, 811193335958, 879881027619, 884670332982, 390041370660, 864012271633, 29287972919, 578821095521, 244425556008, 418310455328, 930449457155, 124314124328, 431529197581, 867107668078, 20884553730, 233339617293, 494023278718, 335109095431, 400596008998, 1051202945049, 288742572034, 367935029330, 582006538247, 771828809787, 893882728472, 256474415211, 429396721728, 369438031994, 667383693440, 28020375602, 1081552732251, 385456996409, 781565427770, 806788595714, 829488103558, 180921434203, 602841415716, 928875806748, 1045788426393, 565307703435, 1023274909778, 366624702585, 29962600504, 498107875356]
  | _ => []
def Sd1_0_cpT_L7_g0 : Nat → List Nat
  | 0 => [737416249506, 887192486015, 82521686079, 820947648550, 35709124646, 298279043212, 381139615877, 522727391342, 145281581076, 297403809815, 636914958343, 770695364683, 995143712825, 596592754843, 617697902691, 624767270950, 644140695554, 645450432556, 670236082245, 400448684045, 437463810088, 454568116301, 495259484289, 810626056230, 600956862471, 399841558591, 445708566566, 486985826414, 600348164150, 59833188515, 459094163566, 540190441535, 279836033056, 302367440963, 938134142993, 675747135543, 543723356290, 231185121335, 426676256781, 588575932521, 48465117186, 398578090025, 866096054313, 701487513730, 149809004611, 401186422930, 265366536194, 705853325430, 832436699153, 952928239745, 481263419405, 255020171419, 690314477581, 192321093672, 278683320322, 871380615308, 169005154367, 279747362879, 396154699791, 718383153172, 21167472750, 177484070975, 666670137436, 683180097676]
  | 1 => [907628445806, 530182635540, 639890817117, 963817766927, 156724166710, 981493809307, 9939583043, 985316196392, 61520609413, 355141681219, 722622021673, 634689486888, 850779308089, 581742952577, 811222368402, 860157050882, 597067235391, 6579683330, 339069370388, 465746264079, 958567219364, 799592939558, 557991198824, 737416118335, 782439546957, 404993736835, 765164781585, 773362876429, 42367320071, 623510421519, 856304910475, 872972812343, 773579997222, 590408908940, 703771246761, 814857257070, 928219594806, 437411446804, 550773784589, 829090693250, 954526204059, 173795311769, 562517246092, 666927431738, 786965594222, 888722620571, 1002084958352, 409519783956, 404716519516, 860830957723, 762195738770, 29986390121, 648507097128, 89663275122, 286531649676, 114116788353, 246364373049, 331019190402, 366230831167, 109796458524, 285837492367, 586533109852, 871874822167, 927550275727]
  | 2 => [644644929576, 408110170129, 129775698066, 488783347842, 837116493917, 161634451469, 895209046056, 970235576360, 124590555276, 349038903406, 763683602434, 112860201093, 426069065857, 972789579937, 183450533903, 260147249221, 422904266907, 484595597366, 107149787149, 766078156828, 558460960833, 189204398233, 259724935209, 595960004640, 642789474414, 954202390603, 751113601039, 801204928611, 948278657123, 274480562239, 348913926274, 908774867097, 970588553229, 86280044607, 371020988569, 206170357800, 253042098191, 848679207058, 887823401017, 51718979739, 687218360449, 390995705961, 793384976424, 410806255631, 83657359363, 499017842817, 357336350882, 671966887964, 724045266946, 243647709201, 451238756365, 389751898169, 107135041576, 833870364685, 474616758427, 106871193655, 368960733327, 547516055609, 800211009553, 671652774021, 270936834063, 373828944028, 158771445893, 400055140479]
  | 3 => [381053042834, 916769144834, 406246654081, 471706239039, 519608991862, 853469364357, 56509137023, 221649960967, 378354991233, 952556781631, 29294919810, 283505721407, 970660905070, 956078489710, 415563514018, 708978475141, 1009977131028, 778996678799, 4950589453, 136269856781, 295850803213, 500615807131, 926341529745, 954905395353, 477479174249, 696070701209, 289357365323, 321850507304, 72079048727, 991246483531, 357302337689, 838249021539, 853834858649, 966359384104, 158316822621, 526685962295, 609865564290, 37320720537, 142352252956, 675119235129, 919927259174, 82568806407, 190734532671, 304096870455, 75984994422, 729970049167, 887585767441, 162842869823, 594782322711, 734588305448, 804441948300, 83329024110, 493174980683, 717623328825, 340177518691, 389211226277, 770040135772, 954154614930, 157194387611, 539774222376, 791488692351, 939423760502, 195032252456, 392871936038]
  | 4 => [650939138123, 713965437081, 875387486265, 148482883683, 177047732281, 497941676131, 765954097298, 502151970879, 773578817646, 852138983427, 949252849791, 97550008463, 136319139878, 254138712102, 334811889721, 482269331523, 637530865721, 7662993462, 778057547881, 448609976378, 679207829666, 80634511490, 940563890189, 273842176133, 665209143319, 804298883112, 778232004646, 883537608727, 227499245581, 640765198500, 893296378009, 380911484930, 451387588640, 906504110100, 296437416035, 486582452264, 519076184104, 295537082391, 966646038535, 194942468153, 554528014489, 673182908562, 786545246369, 723911639095, 496274309164, 645291245714, 734012244031, 742201229356, 816453517455, 76653199404, 159646023813, 524918980774, 778542317643, 1002990665785, 192570458153, 625544855651, 234647126056, 397161398316, 582954582121, 911191113881, 245852405792, 195093332121, 394346430617, 942299349137]
  | 5 => [875073372162, 937884712962, 207364554898, 280470814795, 504919162937, 127473352803, 214989275246, 283696431142, 619651727383, 639427084418, 877001900172, 342921248929, 578784526463, 724004438036, 357561794598, 498646384703, 582010142758, 1001524559912, 166150799417, 290685714434, 438234972235, 662683320377, 883217661993, 965402296377, 111086075973, 126545756290, 285237510243, 335534424118, 240016162943, 736548683903, 807084228700, 175646441485, 348827353231, 409399787585, 821243674754, 269565165682, 54039085209, 91588067366, 1004365152263, 235905810541, 715529781276, 720212393991, 301982875753, 638557945983, 931237920831, 61138010276, 274091212905, 309012725852, 114593366056, 298365550667, 381685858467, 522813898809, 12219777026, 145368088675, 252819538083, 596679262335, 466776883292, 660262551592, 462601519167, 926553014381, 392319008921, 561449992207, 960229081180, 591572107417]
  | 6 => [463245541433, 773134090257, 943466741923, 455872282637, 575998591086, 865940013096, 35483615394, 695872061503, 743266582543, 819390644247, 875339317377, 921928925327, 487911391272, 1004544720963, 83741835287, 129386020877, 643724017704, 93500604569, 429781090344, 630324527117, 318412357772, 542860705902, 733728407695, 165414895636, 181642264729, 665776357443, 616726069403, 858423820380, 582811650, 251264762009, 969176186985, 569228853394, 32672055442, 57343148175, 345049399334, 252116008992, 594380062812, 605044867190, 967345176675, 54542008358, 161622851591, 280101847103, 119004594316, 557621968936, 608539508881, 80315285517, 203194892345, 529859346594, 277060255871, 563242074132, 640957218959, 659827195967, 754319556621, 988780101690, 225126252584, 425853780107, 613065556111, 96308559964, 142503575682, 51126861953, 692839645313, 970359767080, 1004478595225, 173399539729]
  | 7 => [693113323649, 254072717404, 575948980357, 662482059374, 20735983777, 430803714088, 783946940491, 101494882344, 713878863935, 733713137797, 791116972089, 862047633423, 378867941529, 679421673640, 903870021742, 137282519103, 526424211476, 250541375545, 977735385259, 801606729838, 904335065180, 114203295836, 175138865295, 40959017070, 530562416683, 606686478359, 310695559181, 470717825089, 485455626297, 537957040295, 969298870285, 47001632908, 271449981038, 197847154818, 477327523903, 676342464515, 1004750700674, 345315344539, 754847645736, 922409238530, 38560596121, 858154532991, 194855895150, 667272216633, 965035032608, 126757240890, 984092966932, 160433307740, 618711154701, 482754560038, 570241581069, 471702765606, 579996287014, 861316317317, 64356089983, 134250102913, 204748947523, 792979701800, 565500379153, 790126657611, 911104540735, 838425510058, 362513104963, 765905141900]
  | _ => []
def Sd1_0_cpT_L7_g1 : Nat → List Nat
  | 0 => [990353490030, 612907679764, 39544750087, 232718467075, 985265733737, 891321778216, 88950308974, 363244814469, 142022082588, 184504221724, 318063116434, 926773608463, 959775899794, 162815672475, 584682700943, 440335794193, 571242774632, 759540219917, 1005117898754, 24476450949, 33959378999, 521008971909, 578412806201, 193860075681, 973591019613, 767957467246, 852594917529, 251622916103, 544286048385, 284037677069, 451187507217, 771075539049, 1006008729663, 383647612969, 564645986306, 579756949614, 588878708811, 675612393510, 813327056953, 435881246819, 691630899356, 978117066815]
  | _ => []
def Sd1_0_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L7_g0 (c % 8)
  | 1 => Sd1_0_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_0_cpT_L8 : Nat → List Nat
  | 0 => [12758231875591, 15450000523277, 1348849172487, 15853568917527, 1639581155335, 7593616408583, 9862187188247, 3104655671319, 5638490357783, 5482671570967, 16207188656135, 1258974740524, 3670237904903, 3744868532231, 4153749995533, 16606979686407, 1872313516055, 5387552620551, 7481993068551, 9126597099543, 16208907272215, 18986314301463, 11217538318343, 12490071932941, 1902697840647, 20077265682455]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 4 => Sd1_0_cpT_L4
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | 7 => Sd1_0_cpT_L7
  | 8 => Sd1_0_cpT_L8
  | _ => fun _ => []
def Sd1_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 5, 7, 7, 8, 9, 10, 14]
  | _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 6, 11, 13, 16, 17, 21, 22, 26, 28, 33, 36, 39, 40, 42, 46, 48, 50, 50, 50, 51, 51, 52, 55, 55, 55, 57, 60, 61, 64, 67, 69, 69, 71, 73, 76, 79, 79, 79, 79, 82, 85, 89, 91, 92, 93]
  | _ => []
def Sd1_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 4, 5, 8, 11, 12, 15, 16, 19, 20, 25, 26, 29, 32, 34, 35, 37, 41, 44, 46, 47, 50, 52, 52, 53, 55, 56, 58, 60, 61, 63, 64, 64, 65, 69, 71, 74, 78, 81, 84, 85, 87, 88, 90, 92, 94, 94, 94, 95, 96, 98, 100, 104, 105, 109, 111, 112, 112, 114, 116, 118, 120, 122]
  | 1 => [124, 126, 127, 129, 134, 137, 142, 144, 146, 147, 150, 151, 152, 154, 157, 159, 165, 165, 172, 174, 176, 179, 181, 187, 190, 193, 194, 196, 197, 200, 206, 211, 213, 215, 220, 223, 224, 224, 226, 229, 230, 232, 234, 237, 238, 240, 240, 241, 243, 243, 245, 246, 253, 253, 254, 257, 258, 260, 262, 263, 266, 267, 268, 268]
  | 2 => [270, 273, 276, 277, 281, 284, 288, 289, 291, 293, 293, 294, 296, 298, 298, 298, 301, 301, 304, 305, 307, 307, 309, 309, 310, 310, 312, 316, 316, 317, 318, 321, 323, 323, 325, 326, 327, 330, 334, 340, 342, 346, 347, 347, 348, 353, 354, 357, 358, 359, 359, 361, 361, 363, 364, 368, 370, 370, 372, 374, 374, 376, 378, 378]
  | 3 => [380, 381, 383, 384, 387, 391, 393, 394, 397, 400, 402, 407, 410, 413, 415, 418, 418, 421, 422, 422, 424, 427, 429, 431, 438, 438, 440, 442, 445, 447, 449, 453, 453, 453, 455, 455, 457, 460, 466, 469, 470, 472, 474, 474, 474, 476, 479, 480, 482, 482, 485, 487, 488, 493, 493, 495, 497, 499, 499, 503, 503, 507, 509, 510]
  | 4 => [511, 512]
  | _ => []
def Sd1_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 5, 8, 13, 16, 16, 19, 21, 23, 24, 25, 27, 29, 30, 32, 35, 36, 37, 37, 40, 43, 44, 46, 50, 51, 51, 53, 56, 60, 60, 60, 65, 68, 70, 72, 75, 77, 78, 79, 80, 81, 85, 86, 89, 92, 96, 97, 101, 105, 111, 112, 114, 115, 115, 117, 118, 119, 123, 128, 129, 130]
  | 1 => [133, 136, 136, 136, 136, 139, 142, 146, 148, 149, 154, 157, 161, 161, 161, 161, 162, 163, 164, 164, 167, 169, 169, 171, 172, 174, 175, 177, 179, 180, 182, 183, 185, 187, 188, 188, 189, 190, 191, 192, 194, 198, 200, 201, 202, 205, 206, 209, 210, 213, 214, 216, 218, 218, 220, 222, 226, 229, 231, 231, 233, 236, 239, 243]
  | 2 => [246, 250, 254, 254, 259, 263, 267, 269, 270, 273, 274, 275, 277, 279, 282, 282, 284, 287, 290, 293, 295, 299, 300, 302, 303, 303, 303, 305, 305, 305, 307, 310, 312, 316, 317, 317, 318, 320, 322, 322, 325, 331, 334, 338, 344, 348, 351, 354, 355, 356, 359, 359, 362, 365, 366, 368, 372, 375, 376, 377, 377, 377, 378, 379]
  | 3 => [380, 383, 384, 384, 386, 387, 388, 390, 396, 398, 401, 404, 407, 410, 412, 415, 415, 416, 417, 419, 419, 420, 423, 426, 429, 431, 432, 434, 438, 440, 441, 443, 445, 447, 449, 451, 452, 453, 455, 460, 460, 460, 463, 465, 467, 468, 469, 471, 474, 476, 479, 481, 485, 488, 488, 490, 491, 493, 495, 497, 497, 497, 497, 498]
  | 4 => [499, 501, 502, 506, 509, 510, 510, 513, 514, 517, 518, 520, 525, 527, 531, 535, 537, 539, 539, 541, 545, 551, 554]
  | _ => []
def Sd1_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 5, 7, 8, 9, 10, 11, 16, 18, 22, 24, 26]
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
  | 0 => checkCutEntry dom_d3_0 roots_d3_0 8 s ws hint
  | 1 => checkCutEntry dom_d5_0 roots_d5_0 8 s ws hint
  | 2 => checkCutEntry dom_d5_4 roots_d5_4 8 s ws hint
  | 3 => checkCutEntry dom_d65_64 roots_d65_64 7 s ws hint
  | 4 => checkCutEntry dom_d13_0 roots_d13_0 5 s ws hint
  | 5 => checkCutEntry dom_d11_8 roots_d11_8 5 s ws hint
  | 6 => checkCutEntry dom_d3_2 roots_d3_2 7 s ws hint
  | 7 => checkCutEntry dom_d77_64 roots_d77_64 4 s ws hint
  | 8 => checkCutEntry dom_d37_32 roots_d37_32 5 s ws hint
  | 9 => checkCutEntry dom_d21_16 roots_d21_16 5 s ws hint
  | 10 => checkCutEntry dom_d17_0 roots_d17_0 5 s ws hint
  | 11 => checkCutEntry dom_d33_0 roots_d33_0 5 s ws hint
  | 12 => checkCutEntry dom_d11_10 roots_d11_10 5 s ws hint
  | 13 => checkCutEntry dom_d81_64 roots_d81_64 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d77_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_64 _ hc
  · contradiction
theorem Sd1_0_cutHit_sound {u ys} (h : Sd1_0_cutHit u ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := Sd1_0_cutHitH_sound h
def Sd1_0_symsG : List (List (Nat × Nat)) := []
theorem Sd1_0_symsG_ok : Sd1_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_0 == dom_d1_0) && (applyMoves ms Sd1_0_goalM == Sd1_0_goalM)) = true := by decide +kernel
def Sd1_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd1_0_xsG : List Nat := [(6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148914689804861440 * 18446744073709551616 + 6148914689804861440)]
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
theorem Sd1_0_z3 : ∀ i, 0 ≤ i → i < 2 → Sd1_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 3) 2 0 = true)
theorem Sd1_0_z4_0 : span (Sd1_0_Z 4) 4 0 = true := by decide +kernel
theorem Sd1_0_z4_1 : span (Sd1_0_Z 4) 4 4 = true := by decide +kernel
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 8 → Sd1_0_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_0_z4_0 i (by omega) (by omega) else span_ok Sd1_0_z4_1 i (by omega) (by omega))
theorem Sd1_0_z5_0 : span (Sd1_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_0_z5_1 : span (Sd1_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_0_z5_2 : span (Sd1_0_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_0_z5_3 : span (Sd1_0_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_0_z5_4 : span (Sd1_0_Z 5) 1 16 = true := by decide +kernel
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 17 → Sd1_0_Z 5 i = true := fun i _ hi =>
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
theorem Sd1_0_z6_9 : span (Sd1_0_Z 6) 2 36 = true := by decide +kernel
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 38 → Sd1_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 20 then (if h1 : i < 8 then (if h2 : i < 4 then span_ok Sd1_0_z6_0 i (by omega) (by omega) else span_ok Sd1_0_z6_1 i (by omega) (by omega)) else (if h2 : i < 12 then span_ok Sd1_0_z6_2 i (by omega) (by omega) else (if h3 : i < 16 then span_ok Sd1_0_z6_3 i (by omega) (by omega) else span_ok Sd1_0_z6_4 i (by omega) (by omega)))) else (if h1 : i < 28 then (if h2 : i < 24 then span_ok Sd1_0_z6_5 i (by omega) (by omega) else span_ok Sd1_0_z6_6 i (by omega) (by omega)) else (if h2 : i < 32 then span_ok Sd1_0_z6_7 i (by omega) (by omega) else (if h3 : i < 36 then span_ok Sd1_0_z6_8 i (by omega) (by omega) else span_ok Sd1_0_z6_9 i (by omega) (by omega)))))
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
theorem Sd1_0_z7_13 : span (Sd1_0_Z 7) 3 52 = true := by decide +kernel
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 55 → Sd1_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 28 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd1_0_z7_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd1_0_z7_1 i (by omega) (by omega) else span_ok Sd1_0_z7_2 i (by omega) (by omega))) else (if h2 : i < 20 then (if h3 : i < 16 then span_ok Sd1_0_z7_3 i (by omega) (by omega) else span_ok Sd1_0_z7_4 i (by omega) (by omega)) else (if h3 : i < 24 then span_ok Sd1_0_z7_5 i (by omega) (by omega) else span_ok Sd1_0_z7_6 i (by omega) (by omega)))) else (if h1 : i < 40 then (if h2 : i < 32 then span_ok Sd1_0_z7_7 i (by omega) (by omega) else (if h3 : i < 36 then span_ok Sd1_0_z7_8 i (by omega) (by omega) else span_ok Sd1_0_z7_9 i (by omega) (by omega))) else (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd1_0_z7_10 i (by omega) (by omega) else span_ok Sd1_0_z7_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd1_0_z7_12 i (by omega) (by omega) else span_ok Sd1_0_z7_13 i (by omega) (by omega)))))
theorem Sd1_0_z8_0 : span (Sd1_0_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_0_z8_1 : span (Sd1_0_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_0_z8_2 : span (Sd1_0_Z 8) 4 8 = true := by decide +kernel
theorem Sd1_0_z8 : ∀ i, 0 ≤ i → i < 12 → Sd1_0_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_0_z8_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd1_0_z8_1 i (by omega) (by omega) else span_ok Sd1_0_z8_2 i (by omega) (by omega)))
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
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 68, 69)] (by decide +kernel) (by decide +kernel) low_d1_0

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_114000__k11_aux

theorem PEqualNP.Outside.V_meta_114000__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415580333513769527558990200832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415580333513769527558990200832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_114000__k11_aux.upper, PEqualNP.Outside.V_meta_114000__k11_aux.lower⟩
