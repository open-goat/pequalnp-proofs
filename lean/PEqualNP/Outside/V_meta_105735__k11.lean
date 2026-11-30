import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105735__k11_aux

def tabT : ℕ := 0xffffffffffeac0c0 * 2 ^ 64 + 0xff00c000f0000000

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

def dom_d15_10 : Nat := (288234774265332736 * 18446744073709551616 + 288234774265332736)
set_option maxRecDepth 100000 in
def roots_d15_10 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_10_pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (42, 58), (42, 106), (74, 90), (74, 106)]
set_option maxRecDepth 100000 in
def Sd15_10_r1sG : List Nat := [26, 26, 42, 42, 74, 74]
set_option maxRecDepth 100000 in
def Sd15_10_r2sG : List Nat := [58, 90, 58, 106, 90, 106]
def Sd15_10_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_10_pool6G : List Nat := []
def Sd15_10_xsM : List Nat := roots_d15_10.map (· &&& dom_d15_10)
def Sd15_10_goalM : Nat := goalT &&& dom_d15_10
def Sd15_10_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_10_dictT : Nat → List Nat
  | 0 => [(288230376218820608 * 18446744073709551616 + 288230376218820608), (288234774198222848 * 18446744073709551616 + 288234774198222848), (288234774265332736 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_10_wireAt (i : Nat) : Nat := (Sd15_10_dictT (i / 64)).getD (i % 64) 0
def Sd15_10_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_10_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_10_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_10_stT_L2
  | 3 => Sd15_10_stT_L3
  | _ => fun _ => []
def Sd15_10_SS (s j : Nat) : List Nat := ((Sd15_10_stT s (j / 64)).getD (j % 64) []).map Sd15_10_wireAt
def Sd15_10_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_10_SS s j).map (fun w => (w, projBit Sd15_10_r1sG w, projBit Sd15_10_r2sG w))
theorem Sd15_10_SD_eq (s j : Nat) :
    Sd15_10_SD s j = (Sd15_10_SS s j).map (fun w => (w, projBit Sd15_10_r1sG w, projBit Sd15_10_r2sG w)) := rfl
def Sd15_10_htAt (s i : Nat) : Nat := hk 0 (Sd15_10_SS s i)
def Sd15_10_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_10_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_10_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_10_btT : Nat → Nat → List Nat
  | 2 => Sd15_10_btT_L2
  | 3 => Sd15_10_btT_L3
  | _ => fun _ => []
def Sd15_10_btAt (s b : Nat) : Nat := (Sd15_10_btT s (b / 64)).getD (b % 64) 0
def Sd15_10_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_10_htAt s) (Sd15_10_NN s) h1 4 (Sd15_10_btAt s (h1 % Sd15_10_BM s))
def Sd15_10_idx (s : Nat) (zs : List Nat) : Nat := Sd15_10_idxH s (hk 0 zs)
def Sd15_10_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_10_CM : Nat → Nat
  | _ => 1
def Sd15_10_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_10_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_10_cbAt (s b : Nat) : Nat := (Sd15_10_cbT s (b / 64)).getD (b % 64) 0
def Sd15_10_cpAt (s i : Nat) : Nat := (Sd15_10_cpT s (i / 64)).getD (i % 64) 0
def Sd15_10_cvAt (k : Nat) : Nat :=
  let e := (Sd15_10_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_10_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_10_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_10_cpAt s) (fun k => Sd15_10_checkCutByIdx s ws (Sd15_10_cvAt k)) (h1 / Sd15_10_CM s) 12
    (Sd15_10_cbAt s (h1 % Sd15_10_CM s)) (Sd15_10_cbAt s (h1 % Sd15_10_CM s + 1))
def Sd15_10_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_10_cutHitH s (hk 0 ws) ws
theorem Sd15_10_cutHitH_sound {u ys} (h : Sd15_10_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_10 Sd15_10_goalM u ys := by
  unfold Sd15_10_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_10_checkCutByIdx u ys (Sd15_10_cvAt k) = true := hk1
  unfold Sd15_10_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_10_cutHit_sound {u ys} (h : Sd15_10_cutHit u ys = true) : ¬ RunD dom_d15_10 Sd15_10_goalM u ys := Sd15_10_cutHitH_sound h
def Sd15_10_symsG : List (List (Nat × Nat)) := []
theorem Sd15_10_symsG_ok : Sd15_10_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_10 == dom_d15_10) && (applyMoves ms Sd15_10_goalM == Sd15_10_goalM)) = true := by decide +kernel
def Sd15_10_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_10_xsG : List Nat := [(288230376218820608 * 18446744073709551616 + 288230376218820608), (288234774198222848 * 18446744073709551616 + 288234774198222848), (288234774265332736 * 18446744073709551616 + 0)]
def Sd15_10_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_10_symsG cz (hk 0 cz)
def Sd15_10_oriC (zs : List Nat) : List Nat := capply dom_d15_10 Sd15_10_goalM (csel (ckeys Sd15_10_xsG Sd15_10_goalM zs) Sd15_10_netG) zs
def Sd15_10_ori (zs : List Nat) : List Nat := Sd15_10_oriP (Sd15_10_oriC zs)
theorem Sd15_10_ori_ok {u ys} (h : RunD dom_d15_10 Sd15_10_goalM u ys) : RunD dom_d15_10 Sd15_10_goalM u (Sd15_10_ori ys) :=
  pickMin_runD 0 (Sd15_10_oriC ys) (capply_runD (csel (ckeys Sd15_10_xsG Sd15_10_goalM ys) Sd15_10_netG) ys h) Sd15_10_symsG (Sd15_10_oriC ys) (hk 0 (Sd15_10_oriC ys)) Sd15_10_symsG_ok (capply_runD (csel (ckeys Sd15_10_xsG Sd15_10_goalM ys) Sd15_10_netG) ys h)
def Sd15_10_Z (s : Nat) := bar dom_d15_10 Sd15_10_goalM Sd15_10_pairsG Sd15_10_r1sG Sd15_10_r2sG Sd15_10_mpG Sd15_10_SD Sd15_10_SS Sd15_10_NN Sd15_10_htAt Sd15_10_idxH Sd15_10_ori 0 Sd15_10_pool6G Sd15_10_cutHitH s
theorem Sd15_10_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_10_Z 0 i = true := by omega
theorem Sd15_10_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_10_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_10_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_10_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_10_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_10_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_10_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_10_Z 3) 1 0 = true)
theorem Sd15_10_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_10_NN s, Sd15_10_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_10_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_10_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_10_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_10_z3 i (Nat.zero_le i) hi
def Sd15_10_RootG (s : Nat) : Bool :=
  scr dom_d15_10 Sd15_10_goalM s Sd15_10_pool6G Sd15_10_xsM || Sd15_10_cutHit s (Sd15_10_ori Sd15_10_xsM) || found Sd15_10_SS Sd15_10_NN Sd15_10_idx s (Sd15_10_ori Sd15_10_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_10_rootChecked : span Sd15_10_RootG 2 2 = true := by decide +kernel
theorem Sd15_10_proper_failG : ∀ zs ∈ Sd15_10_xsM.sublists, zs ≠ Sd15_10_xsM → unorientedCov Sd15_10_pairsG zs = false := by decide +kernel
theorem Sd15_10_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_10 Sd15_10_goalM s Sd15_10_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_10_rootChecked s hmin (by omega)
  unfold Sd15_10_RootG at hr
  rw [scr_no Sd15_10_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_10_cutHit_sound hcut (Sd15_10_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_10_SD_eq (by decide +kernel) Sd15_10_ori_ok Sd15_10_cutHitH_sound Sd15_10_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_10_ori_ok h))
theorem Sd15_10_noCircuit : Lower dom_d15_10 roots_d15_10 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_10_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_10_proper_failG Sd15_10_noRunFull
theorem low_d15_10 : Lower dom_d15_10 roots_d15_10 goalT 4 := Sd15_10_noCircuit

def dom_d43_10 : Nat := (1140868096 * 18446744073709551616 + 1140868096)
set_option maxRecDepth 100000 in
def roots_d43_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d43_10 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d43_10 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d43_10 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d43_10 : Lower dom_d43_10 roots_d43_10 goalT 4 :=
  lower_iso isoMv_d43_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d43_10

def dom_d75_10 : Nat := 4899991162510656512
set_option maxRecDepth 100000 in
def roots_d75_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_10 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4042322160 * 18446744073709551616 + 4042322160), 28), (17361641481138401520, 60)]
theorem lowT_d75_10 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d75_10 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d75_10 : Lower dom_d75_10 roots_d75_10 goalT 4 :=
  lower_iso isoMv_d75_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_10

def dom_d11_10 : Nat := (4899991162510656512 * 18446744073709551616 + 4899991162510656512)
set_option maxRecDepth 100000 in
def roots_d11_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd11_10_pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (14, 78), (26, 30), (26, 58), (26, 90), (42, 46), (42, 58), (42, 106), (74, 78), (74, 90), (74, 106)]
set_option maxRecDepth 100000 in
def Sd11_10_r1sG : List Nat := [14, 14, 14, 26, 26, 26, 42, 42, 42, 74, 74, 74]
set_option maxRecDepth 100000 in
def Sd11_10_r2sG : List Nat := [30, 46, 78, 30, 58, 90, 46, 58, 106, 78, 90, 106]
def Sd11_10_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd11_10_pool6G : List Nat := []
def Sd11_10_xsM : List Nat := roots_d11_10.map (· &&& dom_d11_10)
def Sd11_10_goalM : Nat := goalT &&& dom_d11_10
def Sd11_10_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd11_10_dictT : Nat → List Nat
  | 0 => [(4611756388245323776 * 18446744073709551616 + 4611756388245323776), (4899991162510639104 * 18446744073709551616 + 4899991162510639104), (4899991162510656512 * 18446744073709551616 + 4899916395719950336), (4899991162510656512 * 18446744073709551616 + 4899991161369788416), (4899916395719950336 * 18446744073709551616 + 4899916395719950336), (4899991161369788416 * 18446744073709551616 + 4899991161369788416), 1140868096, (4899991162510656512 * 18446744073709551616 + 0), (4899991162510656512 * 18446744073709551616 + 4899991162510639104), (74766790706176 * 18446744073709551616 + 74766790706176), (288234774265332736 * 18446744073709551616 + 288234774265332736)]
  | _ => []
def Sd11_10_wireAt (i : Nat) : Nat := (Sd11_10_dictT (i / 64)).getD (i % 64) 0
def Sd11_10_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd11_10_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 2, 3], [6, 0, 4, 5, 7], [0, 4, 5, 7, 8], [9, 10, 5, 7]]
  | _ => []
def Sd11_10_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 7], [10, 4, 5, 7], [0, 4, 5, 7, 3]]
  | _ => []
def Sd11_10_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 7]]
  | _ => []
def Sd11_10_stT : Nat → Nat → List (List Nat)
  | 3 => Sd11_10_stT_L3
  | 4 => Sd11_10_stT_L4
  | 5 => Sd11_10_stT_L5
  | 6 => Sd11_10_stT_L6
  | _ => fun _ => []
def Sd11_10_SS (s j : Nat) : List Nat := ((Sd11_10_stT s (j / 64)).getD (j % 64) []).map Sd11_10_wireAt
def Sd11_10_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd11_10_SS s j).map (fun w => (w, projBit Sd11_10_r1sG w, projBit Sd11_10_r2sG w))
theorem Sd11_10_SD_eq (s j : Nat) :
    Sd11_10_SD s j = (Sd11_10_SS s j).map (fun w => (w, projBit Sd11_10_r1sG w, projBit Sd11_10_r2sG w)) := rfl
def Sd11_10_htAt (s i : Nat) : Nat := hk 0 (Sd11_10_SS s i)
def Sd11_10_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd11_10_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd11_10_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 4, 4]
  | _ => []
def Sd11_10_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 3]
  | _ => []
def Sd11_10_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_10_btT : Nat → Nat → List Nat
  | 3 => Sd11_10_btT_L3
  | 4 => Sd11_10_btT_L4
  | 5 => Sd11_10_btT_L5
  | 6 => Sd11_10_btT_L6
  | _ => fun _ => []
def Sd11_10_btAt (s b : Nat) : Nat := (Sd11_10_btT s (b / 64)).getD (b % 64) 0
def Sd11_10_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd11_10_htAt s) (Sd11_10_NN s) h1 4 (Sd11_10_btAt s (h1 % Sd11_10_BM s))
def Sd11_10_idx (s : Nat) (zs : List Nat) : Nat := Sd11_10_idxH s (hk 0 zs)
def Sd11_10_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (2, 0), (0, 0)]
  | _ => []
def Sd11_10_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd11_10_cpT_L2 : Nat → List Nat
  | 0 => [29987554197504]
  | _ => []
def Sd11_10_cpT_L3 : Nat → List Nat
  | 0 => [25539928260610, 23155034947585, 38507140612096, 41575424065538]
  | _ => []
def Sd11_10_cpT_L4 : Nat → List Nat
  | 0 => [24945254465538, 49419854413824, 15985071030272, 23524899422210, 55538378342400, 618894196737, 6398985764864, 36194274508802]
  | _ => []
def Sd11_10_cpT_L5 : Nat → List Nat
  | 0 => [90485686403074, 123549636034560]
  | _ => []
def Sd11_10_cpT : Nat → Nat → List Nat
  | 2 => Sd11_10_cpT_L2
  | 3 => Sd11_10_cpT_L3
  | 4 => Sd11_10_cpT_L4
  | 5 => Sd11_10_cpT_L5
  | _ => fun _ => []
def Sd11_10_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd11_10_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 1, 4]
  | _ => []
def Sd11_10_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 5, 8]
  | _ => []
def Sd11_10_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd11_10_cbT : Nat → Nat → List Nat
  | 2 => Sd11_10_cbT_L2
  | 3 => Sd11_10_cbT_L3
  | 4 => Sd11_10_cbT_L4
  | 5 => Sd11_10_cbT_L5
  | _ => fun _ => []
def Sd11_10_cbAt (s b : Nat) : Nat := (Sd11_10_cbT s (b / 64)).getD (b % 64) 0
def Sd11_10_cpAt (s i : Nat) : Nat := (Sd11_10_cpT s (i / 64)).getD (i % 64) 0
def Sd11_10_cvAt (k : Nat) : Nat :=
  let e := (Sd11_10_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd11_10_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d15_10 roots_d15_10 4 s ws hint
  | 1 => checkCutEntry dom_d43_10 roots_d43_10 4 s ws hint
  | 2 => checkCutEntry dom_d75_10 roots_d75_10 4 s ws hint
  | _ => false
def Sd11_10_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd11_10_cpAt s) (fun k => Sd11_10_checkCutByIdx s ws (Sd11_10_cvAt k)) (h1 / Sd11_10_CM s) 12
    (Sd11_10_cbAt s (h1 % Sd11_10_CM s)) (Sd11_10_cbAt s (h1 % Sd11_10_CM s + 1))
def Sd11_10_cutHit (s : Nat) (ws : List Nat) : Bool := Sd11_10_cutHitH s (hk 0 ws) ws
theorem Sd11_10_cutHitH_sound {u ys} (h : Sd11_10_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d11_10 Sd11_10_goalM u ys := by
  unfold Sd11_10_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd11_10_checkCutByIdx u ys (Sd11_10_cvAt k) = true := hk1
  unfold Sd11_10_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_10 _ hc
  · contradiction
theorem Sd11_10_cutHit_sound {u ys} (h : Sd11_10_cutHit u ys = true) : ¬ RunD dom_d11_10 Sd11_10_goalM u ys := Sd11_10_cutHitH_sound h
def Sd11_10_symsG : List (List (Nat × Nat)) := []
theorem Sd11_10_symsG_ok : Sd11_10_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d11_10 == dom_d11_10) && (applyMoves ms Sd11_10_goalM == Sd11_10_goalM)) = true := by decide +kernel
def Sd11_10_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (2, 3, 18446744069414584320, 32), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd11_10_xsG : List Nat := [(4611756388245323776 * 18446744073709551616 + 4611756388245323776), (4899916395719950336 * 18446744073709551616 + 4899916395719950336), (4899991161369788416 * 18446744073709551616 + 4899991161369788416), (4899991162510656512 * 18446744073709551616 + 0)]
def Sd11_10_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd11_10_symsG cz (hk 0 cz)
def Sd11_10_oriC (zs : List Nat) : List Nat := capply dom_d11_10 Sd11_10_goalM (csel (ckeys Sd11_10_xsG Sd11_10_goalM zs) Sd11_10_netG) zs
def Sd11_10_ori (zs : List Nat) : List Nat := Sd11_10_oriP (Sd11_10_oriC zs)
theorem Sd11_10_ori_ok {u ys} (h : RunD dom_d11_10 Sd11_10_goalM u ys) : RunD dom_d11_10 Sd11_10_goalM u (Sd11_10_ori ys) :=
  pickMin_runD 0 (Sd11_10_oriC ys) (capply_runD (csel (ckeys Sd11_10_xsG Sd11_10_goalM ys) Sd11_10_netG) ys h) Sd11_10_symsG (Sd11_10_oriC ys) (hk 0 (Sd11_10_oriC ys)) Sd11_10_symsG_ok (capply_runD (csel (ckeys Sd11_10_xsG Sd11_10_goalM ys) Sd11_10_netG) ys h)
def Sd11_10_Z (s : Nat) := bar dom_d11_10 Sd11_10_goalM Sd11_10_pairsG Sd11_10_r1sG Sd11_10_r2sG Sd11_10_mpG Sd11_10_SD Sd11_10_SS Sd11_10_NN Sd11_10_htAt Sd11_10_idxH Sd11_10_ori 0 Sd11_10_pool6G Sd11_10_cutHitH s
theorem Sd11_10_z0 : ∀ i, 0 ≤ i → i < 0 → Sd11_10_Z 0 i = true := by omega
theorem Sd11_10_z1 : ∀ i, 0 ≤ i → i < 0 → Sd11_10_Z 1 i = true := by omega
theorem Sd11_10_z2 : ∀ i, 0 ≤ i → i < 0 → Sd11_10_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_10_z3 : ∀ i, 0 ≤ i → i < 1 → Sd11_10_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd11_10_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_10_z4 : ∀ i, 0 ≤ i → i < 4 → Sd11_10_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd11_10_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_10_z5 : ∀ i, 0 ≤ i → i < 3 → Sd11_10_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd11_10_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_10_z6 : ∀ i, 0 ≤ i → i < 1 → Sd11_10_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd11_10_Z 6) 1 0 = true)
theorem Sd11_10_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd11_10_NN s, Sd11_10_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd11_10_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd11_10_z6 i (Nat.zero_le i) hi
def Sd11_10_RootG (s : Nat) : Bool :=
  scr dom_d11_10 Sd11_10_goalM s Sd11_10_pool6G Sd11_10_xsM || Sd11_10_cutHit s (Sd11_10_ori Sd11_10_xsM) || found Sd11_10_SS Sd11_10_NN Sd11_10_idx s (Sd11_10_ori Sd11_10_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd11_10_rootChecked : span Sd11_10_RootG 4 3 = true := by decide +kernel
theorem Sd11_10_proper_failG : ∀ zs ∈ Sd11_10_xsM.sublists, zs ≠ Sd11_10_xsM → unorientedCov Sd11_10_pairsG zs = false := by decide +kernel
theorem Sd11_10_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d11_10 Sd11_10_goalM s Sd11_10_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd11_10_rootChecked s hmin (by omega)
  unfold Sd11_10_RootG at hr
  rw [scr_no Sd11_10_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd11_10_cutHit_sound hcut (Sd11_10_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd11_10_SD_eq (by decide +kernel) Sd11_10_ori_ok Sd11_10_cutHitH_sound Sd11_10_checked s hs _ hf.1 (Run.perm hf.2 (Sd11_10_ori_ok h))
theorem Sd11_10_noCircuit : Lower dom_d11_10 roots_d11_10 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd11_10_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd11_10_proper_failG Sd11_10_noRunFull
theorem low_d11_10 : Lower dom_d11_10 roots_d11_10 goalT 7 := Sd11_10_noCircuit

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 4899991162510656512), 22, 30)] (by decide +kernel) (by decide +kernel) low_d11_10

def dom_d9_8 : Nat := (6124988953138320640 * 18446744073709551616 + 6124988953138320640)
set_option maxRecDepth 100000 in
def roots_d9_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_8 : Lower dom_d9_8 roots_d9_8 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 4899991162510656512), 44, 46)] (by decide +kernel) (by decide +kernel) low_d11_10

def dom_d23_16 : Nat := (72339069031481344 * 18446744073709551616 + 72339069031481344)
set_option maxRecDepth 100000 in
def roots_d23_16 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd23_16_pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (48, 56), (48, 112), (80, 88), (80, 112)]
set_option maxRecDepth 100000 in
def Sd23_16_r1sG : List Nat := [24, 24, 48, 48, 80, 80]
set_option maxRecDepth 100000 in
def Sd23_16_r2sG : List Nat := [56, 88, 56, 112, 88, 112]
def Sd23_16_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd23_16_pool6G : List Nat := []
def Sd23_16_xsM : List Nat := roots_d23_16.map (· &&& dom_d23_16)
def Sd23_16_goalM : Nat := goalT &&& dom_d23_16
def Sd23_16_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd23_16_dictT : Nat → List Nat
  | 0 => [(72057594054705152 * 18446744073709551616 + 72057594054705152), (72339069014638592 * 18446744073709551616 + 72339069014638592), (72339069031481344 * 18446744073709551616 + 0)]
  | _ => []
def Sd23_16_wireAt (i : Nat) : Nat := (Sd23_16_dictT (i / 64)).getD (i % 64) 0
def Sd23_16_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_16_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd23_16_stT : Nat → Nat → List (List Nat)
  | 2 => Sd23_16_stT_L2
  | 3 => Sd23_16_stT_L3
  | _ => fun _ => []
def Sd23_16_SS (s j : Nat) : List Nat := ((Sd23_16_stT s (j / 64)).getD (j % 64) []).map Sd23_16_wireAt
def Sd23_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd23_16_SS s j).map (fun w => (w, projBit Sd23_16_r1sG w, projBit Sd23_16_r2sG w))
theorem Sd23_16_SD_eq (s j : Nat) :
    Sd23_16_SD s j = (Sd23_16_SS s j).map (fun w => (w, projBit Sd23_16_r1sG w, projBit Sd23_16_r2sG w)) := rfl
def Sd23_16_htAt (s i : Nat) : Nat := hk 0 (Sd23_16_SS s i)
def Sd23_16_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd23_16_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd23_16_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd23_16_btT : Nat → Nat → List Nat
  | 2 => Sd23_16_btT_L2
  | 3 => Sd23_16_btT_L3
  | _ => fun _ => []
def Sd23_16_btAt (s b : Nat) : Nat := (Sd23_16_btT s (b / 64)).getD (b % 64) 0
def Sd23_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd23_16_htAt s) (Sd23_16_NN s) h1 4 (Sd23_16_btAt s (h1 % Sd23_16_BM s))
def Sd23_16_idx (s : Nat) (zs : List Nat) : Nat := Sd23_16_idxH s (hk 0 zs)
def Sd23_16_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd23_16_CM : Nat → Nat
  | _ => 1
def Sd23_16_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_16_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd23_16_cbAt (s b : Nat) : Nat := (Sd23_16_cbT s (b / 64)).getD (b % 64) 0
def Sd23_16_cpAt (s i : Nat) : Nat := (Sd23_16_cpT s (i / 64)).getD (i % 64) 0
def Sd23_16_cvAt (k : Nat) : Nat :=
  let e := (Sd23_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd23_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd23_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd23_16_cpAt s) (fun k => Sd23_16_checkCutByIdx s ws (Sd23_16_cvAt k)) (h1 / Sd23_16_CM s) 12
    (Sd23_16_cbAt s (h1 % Sd23_16_CM s)) (Sd23_16_cbAt s (h1 % Sd23_16_CM s + 1))
def Sd23_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd23_16_cutHitH s (hk 0 ws) ws
theorem Sd23_16_cutHitH_sound {u ys} (h : Sd23_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d23_16 Sd23_16_goalM u ys := by
  unfold Sd23_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd23_16_checkCutByIdx u ys (Sd23_16_cvAt k) = true := hk1
  unfold Sd23_16_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd23_16_cutHit_sound {u ys} (h : Sd23_16_cutHit u ys = true) : ¬ RunD dom_d23_16 Sd23_16_goalM u ys := Sd23_16_cutHitH_sound h
def Sd23_16_symsG : List (List (Nat × Nat)) := []
theorem Sd23_16_symsG_ok : Sd23_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d23_16 == dom_d23_16) && (applyMoves ms Sd23_16_goalM == Sd23_16_goalM)) = true := by decide +kernel
def Sd23_16_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24), (1, 2, 18446744069414584320, 32), (0, 1, (4278255360 * 18446744073709551616 + 4278255360), 24)]
set_option maxRecDepth 100000 in
def Sd23_16_xsG : List Nat := [(72057594054705152 * 18446744073709551616 + 72057594054705152), (72339069014638592 * 18446744073709551616 + 72339069014638592), (72339069031481344 * 18446744073709551616 + 0)]
def Sd23_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd23_16_symsG cz (hk 0 cz)
def Sd23_16_oriC (zs : List Nat) : List Nat := capply dom_d23_16 Sd23_16_goalM (csel (ckeys Sd23_16_xsG Sd23_16_goalM zs) Sd23_16_netG) zs
def Sd23_16_ori (zs : List Nat) : List Nat := Sd23_16_oriP (Sd23_16_oriC zs)
theorem Sd23_16_ori_ok {u ys} (h : RunD dom_d23_16 Sd23_16_goalM u ys) : RunD dom_d23_16 Sd23_16_goalM u (Sd23_16_ori ys) :=
  pickMin_runD 0 (Sd23_16_oriC ys) (capply_runD (csel (ckeys Sd23_16_xsG Sd23_16_goalM ys) Sd23_16_netG) ys h) Sd23_16_symsG (Sd23_16_oriC ys) (hk 0 (Sd23_16_oriC ys)) Sd23_16_symsG_ok (capply_runD (csel (ckeys Sd23_16_xsG Sd23_16_goalM ys) Sd23_16_netG) ys h)
def Sd23_16_Z (s : Nat) := bar dom_d23_16 Sd23_16_goalM Sd23_16_pairsG Sd23_16_r1sG Sd23_16_r2sG Sd23_16_mpG Sd23_16_SD Sd23_16_SS Sd23_16_NN Sd23_16_htAt Sd23_16_idxH Sd23_16_ori 0 Sd23_16_pool6G Sd23_16_cutHitH s
theorem Sd23_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd23_16_Z 0 i = true := by omega
theorem Sd23_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd23_16_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_16_z2 : ∀ i, 0 ≤ i → i < 1 → Sd23_16_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd23_16_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd23_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd23_16_Z 3) 1 0 = true)
theorem Sd23_16_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd23_16_NN s, Sd23_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd23_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd23_16_z3 i (Nat.zero_le i) hi
def Sd23_16_RootG (s : Nat) : Bool :=
  scr dom_d23_16 Sd23_16_goalM s Sd23_16_pool6G Sd23_16_xsM || Sd23_16_cutHit s (Sd23_16_ori Sd23_16_xsM) || found Sd23_16_SS Sd23_16_NN Sd23_16_idx s (Sd23_16_ori Sd23_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd23_16_rootChecked : span Sd23_16_RootG 2 2 = true := by decide +kernel
theorem Sd23_16_proper_failG : ∀ zs ∈ Sd23_16_xsM.sublists, zs ≠ Sd23_16_xsM → unorientedCov Sd23_16_pairsG zs = false := by decide +kernel
theorem Sd23_16_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d23_16 Sd23_16_goalM s Sd23_16_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd23_16_rootChecked s hmin (by omega)
  unfold Sd23_16_RootG at hr
  rw [scr_no Sd23_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd23_16_cutHit_sound hcut (Sd23_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd23_16_SD_eq (by decide +kernel) Sd23_16_ori_ok Sd23_16_cutHitH_sound Sd23_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd23_16_ori_ok h))
theorem Sd23_16_noCircuit : Lower dom_d23_16 roots_d23_16 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd23_16_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd23_16_proper_failG Sd23_16_noRunFull
theorem low_d23_16 : Lower dom_d23_16 roots_d23_16 goalT 4 := Sd23_16_noCircuit

def dom_d19_16 : Nat := (1229764173535182848 * 18446744073709551616 + 1229764173535182848)
set_option maxRecDepth 100000 in
def roots_d19_16 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_16 : Lower dom_d19_16 roots_d19_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157425104503701504 * 18446744073709551616 + 1157425104503701504), 24, 28)] (by decide +kernel) (by decide +kernel) low_d23_16

def dom_d23_18 : Nat := (289356276125925376 * 18446744073709551616 + 289356276125925376)
set_option maxRecDepth 100000 in
def roots_d23_18 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_18 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d23_18 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d23_18 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d23_18 : Lower dom_d23_18 roots_d23_18 goalT 4 :=
  lower_iso isoMv_d23_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_18

def dom_d19_18 : Nat := (4919056694140731392 * 18446744073709551616 + 4919056694140731392)
set_option maxRecDepth 100000 in
def roots_d19_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_18 : Lower dom_d19_18 roots_d19_18 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629700418014806016 * 18446744073709551616 + 4629700418014806016), 26, 30)] (by decide +kernel) (by decide +kernel) low_d23_18

def dom_d51_18 : Nat := (1145307136 * 18446744073709551616 + 1145307136)
set_option maxRecDepth 100000 in
def roots_d51_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_18 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d51_18 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d51_18 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d51_18 : Lower dom_d51_18 roots_d51_18 goalT 4 :=
  lower_iso isoMv_d51_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_18

def dom_d49_16 : Nat := (1431633920 * 18446744073709551616 + 1431633920)
set_option maxRecDepth 100000 in
def roots_d49_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_16 : Lower dom_d49_16 roots_d49_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1145307136 * 18446744073709551616 + 1145307136), 84, 86)] (by decide +kernel) (by decide +kernel) low_d51_18

def dom_d17_16 : Nat := (6148820867675914240 * 18446744073709551616 + 6148820867675914240)
set_option maxRecDepth 100000 in
def roots_d17_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_16_pairsG : List (Nat × Nat) := [(20, 28), (22, 30), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
set_option maxRecDepth 100000 in
def Sd17_16_r1sG : List Nat := [20, 22, 22, 24, 24, 24, 26, 26, 26, 48, 48, 50, 50, 52, 52, 54, 54, 80, 80, 82, 82, 82, 84, 84, 84]
set_option maxRecDepth 100000 in
def Sd17_16_r2sG : List Nat := [28, 30, 86, 28, 56, 88, 30, 58, 90, 56, 112, 58, 114, 60, 116, 62, 118, 88, 112, 86, 90, 114, 86, 92, 116]
def Sd17_16_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd17_16_pool6G : List Nat := []
def Sd17_16_xsM : List Nat := roots_d17_16.map (· &&& dom_d17_16)
def Sd17_16_goalM : Nat := goalT &&& dom_d17_16
def Sd17_16_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd17_16_dictT : Nat → List Nat
  | 0 => [(4919056694140731392 * 18446744073709551616 + 4919056694140731392), (5787125522518507520 * 18446744073709551616 + 5787125522518507520), (6148820867670343680 * 18446744073709551616 + 6148820866244280320), (6148820867675914240 * 18446744073709551616 + 6124895494649937920), (6124895494649937920 * 18446744073709551616 + 6124895494649937920), (6148820867675914240 * 18446744073709551616 + 0), (6147413492792033280 * 18446744073709551616 + 5787125522518507520), (6148820866244280320 * 18446744073709551616 + 6148820866244280320), (6124895494649937920 * 18446744073709551616 + 0), 6148820867675914240, (23925373025976320 * 18446744073709551616 + 23925373025976320)]
  | _ => []
def Sd17_16_wireAt (i : Nat) : Nat := (Sd17_16_dictT (i / 64)).getD (i % 64) 0
def Sd17_16_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd17_16_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 2, 5], [0, 4, 6, 7, 5], [0, 1, 8, 7, 3]]
  | _ => []
def Sd17_16_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 4, 7, 5], [9, 0, 1, 4, 7], [0, 1, 8, 4, 7, 5], [10, 0, 1, 7, 5], [0, 1, 4, 7, 5, 3], [10, 0, 1, 4, 7, 5]]
  | _ => []
def Sd17_16_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 7, 5]]
  | _ => []
def Sd17_16_stT : Nat → Nat → List (List Nat)
  | 3 => Sd17_16_stT_L3
  | 4 => Sd17_16_stT_L4
  | 5 => Sd17_16_stT_L5
  | 6 => Sd17_16_stT_L6
  | _ => fun _ => []
def Sd17_16_SS (s j : Nat) : List Nat := ((Sd17_16_stT s (j / 64)).getD (j % 64) []).map Sd17_16_wireAt
def Sd17_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_16_SS s j).map (fun w => (w, projBit Sd17_16_r1sG w, projBit Sd17_16_r2sG w))
theorem Sd17_16_SD_eq (s j : Nat) :
    Sd17_16_SD s j = (Sd17_16_SS s j).map (fun w => (w, projBit Sd17_16_r1sG w, projBit Sd17_16_r2sG w)) := rfl
def Sd17_16_htAt (s i : Nat) : Nat := hk 0 (Sd17_16_SS s i)
def Sd17_16_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd17_16_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_16_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2]
  | _ => []
def Sd17_16_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 3, 3, 4, 4, 4, 6]
  | _ => []
def Sd17_16_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_16_btT : Nat → Nat → List Nat
  | 3 => Sd17_16_btT_L3
  | 4 => Sd17_16_btT_L4
  | 5 => Sd17_16_btT_L5
  | 6 => Sd17_16_btT_L6
  | _ => fun _ => []
def Sd17_16_btAt (s b : Nat) : Nat := (Sd17_16_btT s (b / 64)).getD (b % 64) 0
def Sd17_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_16_htAt s) (Sd17_16_NN s) h1 4 (Sd17_16_btAt s (h1 % Sd17_16_BM s))
def Sd17_16_idx (s : Nat) (zs : List Nat) : Nat := Sd17_16_idxH s (hk 0 zs)
def Sd17_16_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (3, 0), (2, 0)]
  | _ => []
def Sd17_16_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd17_16_cpT_L4 : Nat → List Nat
  | 0 => [4463274426368, 19473086676993, 73773416448, 41084523118594, 52906785701889, 49950011949059, 69251819175936]
  | _ => []
def Sd17_16_cpT_L5 : Nat → List Nat
  | 0 => [357543051264, 8583850622976, 3421092642819, 8876170346498, 9352532656128, 13036257542144, 28969598977, 6653943939075, 9844144668675, 15223489953794, 2124971573250, 5014227189763, 11681176879104, 16894912757760, 17469664657410, 4913205084160, 17312954777600, 763168817155, 10379464278019, 16565412364288, 4690924601346, 9758197809154, 15284542439426, 12876678627329, 15736980439040, 6936699863040, 8620478562307, 13511329185795, 6297521750016, 1384050196480]
  | _ => []
def Sd17_16_cpT : Nat → Nat → List Nat
  | 4 => Sd17_16_cpT_L4
  | 5 => Sd17_16_cpT_L5
  | _ => fun _ => []
def Sd17_16_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 5, 7, 7]
  | _ => []
def Sd17_16_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 6, 6, 10, 10, 15, 17, 17, 20, 23, 24, 25, 27, 28, 29, 30]
  | _ => []
def Sd17_16_cbT : Nat → Nat → List Nat
  | 4 => Sd17_16_cbT_L4
  | 5 => Sd17_16_cbT_L5
  | _ => fun _ => []
def Sd17_16_cbAt (s b : Nat) : Nat := (Sd17_16_cbT s (b / 64)).getD (b % 64) 0
def Sd17_16_cpAt (s i : Nat) : Nat := (Sd17_16_cpT s (i / 64)).getD (i % 64) 0
def Sd17_16_cvAt (k : Nat) : Nat :=
  let e := (Sd17_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_16 roots_d19_16 5 s ws hint
  | 1 => checkCutEntry dom_d19_18 roots_d19_18 5 s ws hint
  | 2 => checkCutEntry dom_d23_16 roots_d23_16 4 s ws hint
  | 3 => checkCutEntry dom_d49_16 roots_d49_16 5 s ws hint
  | _ => false
def Sd17_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd17_16_cpAt s) (fun k => Sd17_16_checkCutByIdx s ws (Sd17_16_cvAt k)) (h1 / Sd17_16_CM s) 12
    (Sd17_16_cbAt s (h1 % Sd17_16_CM s)) (Sd17_16_cbAt s (h1 % Sd17_16_CM s + 1))
def Sd17_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd17_16_cutHitH s (hk 0 ws) ws
theorem Sd17_16_cutHitH_sound {u ys} (h : Sd17_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d17_16 Sd17_16_goalM u ys := by
  unfold Sd17_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd17_16_checkCutByIdx u ys (Sd17_16_cvAt k) = true := hk1
  unfold Sd17_16_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_16 _ hc
  · contradiction
theorem Sd17_16_cutHit_sound {u ys} (h : Sd17_16_cutHit u ys = true) : ¬ RunD dom_d17_16 Sd17_16_goalM u ys := Sd17_16_cutHitH_sound h
def Sd17_16_symsG : List (List (Nat × Nat)) := []
theorem Sd17_16_symsG_ok : Sd17_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_16 == dom_d17_16) && (applyMoves ms Sd17_16_goalM == Sd17_16_goalM)) = true := by decide +kernel
def Sd17_16_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd17_16_xsG : List Nat := []
def Sd17_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_16_symsG cz (hk 0 cz)
def Sd17_16_oriC (zs : List Nat) : List Nat := capply dom_d17_16 Sd17_16_goalM (csel (ckeys Sd17_16_xsG Sd17_16_goalM zs) Sd17_16_netG) zs
def Sd17_16_ori (zs : List Nat) : List Nat := Sd17_16_oriP (Sd17_16_oriC zs)
theorem Sd17_16_ori_ok {u ys} (h : RunD dom_d17_16 Sd17_16_goalM u ys) : RunD dom_d17_16 Sd17_16_goalM u (Sd17_16_ori ys) :=
  pickMin_runD 0 (Sd17_16_oriC ys) (capply_runD (csel (ckeys Sd17_16_xsG Sd17_16_goalM ys) Sd17_16_netG) ys h) Sd17_16_symsG (Sd17_16_oriC ys) (hk 0 (Sd17_16_oriC ys)) Sd17_16_symsG_ok (capply_runD (csel (ckeys Sd17_16_xsG Sd17_16_goalM ys) Sd17_16_netG) ys h)
def Sd17_16_Z (s : Nat) := bar dom_d17_16 Sd17_16_goalM Sd17_16_pairsG Sd17_16_r1sG Sd17_16_r2sG Sd17_16_mpG Sd17_16_SD Sd17_16_SS Sd17_16_NN Sd17_16_htAt Sd17_16_idxH Sd17_16_ori 0 Sd17_16_pool6G Sd17_16_cutHitH s
theorem Sd17_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_16_Z 0 i = true := by omega
theorem Sd17_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_16_Z 1 i = true := by omega
theorem Sd17_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd17_16_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_16_z3 : ∀ i, 0 ≤ i → i < 1 → Sd17_16_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd17_16_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_16_z4 : ∀ i, 0 ≤ i → i < 3 → Sd17_16_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd17_16_Z 4) 3 0 = true)
theorem Sd17_16_z5_0 : span (Sd17_16_Z 5) 4 0 = true := by decide +kernel
theorem Sd17_16_z5_1 : span (Sd17_16_Z 5) 2 4 = true := by decide +kernel
theorem Sd17_16_z5 : ∀ i, 0 ≤ i → i < 6 → Sd17_16_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd17_16_z5_0 i (by omega) (by omega) else span_ok Sd17_16_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_16_z6 : ∀ i, 0 ≤ i → i < 1 → Sd17_16_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd17_16_Z 6) 1 0 = true)
theorem Sd17_16_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd17_16_NN s, Sd17_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_16_z6 i (Nat.zero_le i) hi
def Sd17_16_RootG (s : Nat) : Bool :=
  scr dom_d17_16 Sd17_16_goalM s Sd17_16_pool6G Sd17_16_xsM || Sd17_16_cutHit s (Sd17_16_ori Sd17_16_xsM) || found Sd17_16_SS Sd17_16_NN Sd17_16_idx s (Sd17_16_ori Sd17_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_16_rootChecked : span Sd17_16_RootG 3 4 = true := by decide +kernel
theorem Sd17_16_proper_failG : ∀ zs ∈ Sd17_16_xsM.sublists, zs ≠ Sd17_16_xsM → unorientedCov Sd17_16_pairsG zs = false := by decide +kernel
theorem Sd17_16_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d17_16 Sd17_16_goalM s Sd17_16_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_16_rootChecked s hmin (by omega)
  unfold Sd17_16_RootG at hr
  rw [scr_no Sd17_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_16_cutHit_sound hcut (Sd17_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_16_SD_eq (by decide +kernel) Sd17_16_ori_ok Sd17_16_cutHitH_sound Sd17_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_16_ori_ok h))
theorem Sd17_16_noCircuit : Lower dom_d17_16 roots_d17_16 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd17_16_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd17_16_proper_failG Sd17_16_noRunFull
theorem low_d17_16 : Lower dom_d17_16 roots_d17_16 goalT 7 := Sd17_16_noCircuit

def dom_d15_8 : Nat := (72058693566333184 * 18446744073709551616 + 72058693566333184)
set_option maxRecDepth 100000 in
def roots_d15_8 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_8 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d15_8 : Lower dom_d23_16 roots_d23_16 (applyMoves isoMv_d15_8 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d23_16
theorem low_d15_8 : Lower dom_d15_8 roots_d15_8 goalT 4 :=
  lower_iso isoMv_d15_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_8

def dom_d7_0 : Nat := (72340172838076673 * 18446744073709551616 + 72340172838076673)
set_option maxRecDepth 100000 in
def roots_d7_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_0 : Lower dom_d7_0 roots_d7_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((72058693566333184 * 18446744073709551616 + 72058693566333184), 48, 56)] (by decide +kernel) (by decide +kernel) low_d15_8

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1157442765409226768 * 18446744073709551616 + 1157442765409226768), 24, 28)] (by decide +kernel) (by decide +kernel) low_d7_0

def dom_d29_12 : Nat := (87960930242560 * 18446744073709551616 + 87960930242560)
set_option maxRecDepth 100000 in
def roots_d29_12 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d29_12 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d29_12 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d29_12 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d29_12 : Lower dom_d29_12 roots_d29_12 goalT 4 :=
  lower_iso isoMv_d29_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d29_12

def dom_d13_12 : Nat := (5764695485306654720 * 18446744073709551616 + 5764695485306654720)
set_option maxRecDepth 100000 in
def roots_d13_12 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_12 : Lower dom_d13_12 roots_d13_12 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5764607524376412160 * 18446744073709551616 + 5764607524376412160), 12, 28)] (by decide +kernel) (by decide +kernel) low_d29_12

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5764695485306654720 * 18446744073709551616 + 5764695485306654720), 20, 28)] (by decide +kernel) (by decide +kernel) low_d13_12

def dom_d21_4 : Nat := (88304527626320 * 18446744073709551616 + 88304527626320)
set_option maxRecDepth 100000 in
def roots_d21_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_4 : Lower dom_d21_4 roots_d21_4 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((87960930242560 * 18446744073709551616 + 87960930242560), 38, 46)] (by decide +kernel) (by decide +kernel) low_d29_12

def dom_d67_2 : Nat := 4919131752989213764
set_option maxRecDepth 100000 in
def roots_d67_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_2 : Lower dom_d67_2 roots_d67_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4899991162510656512, 22, 30)] (by decide +kernel) (by decide +kernel) low_d75_10

def dom_d65_0 : Nat := 6148914691236517205
set_option maxRecDepth 100000 in
def roots_d65_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_0 : Lower dom_d65_0 roots_d65_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4919131752989213764, 44, 46)] (by decide +kernel) (by decide +kernel) low_d67_2

def dom_d35_2 : Nat := (1145324612 * 18446744073709551616 + 1145324612)
set_option maxRecDepth 100000 in
def roots_d35_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_2 : Lower dom_d35_2 roots_d35_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1140868096 * 18446744073709551616 + 1140868096), 22, 30)] (by decide +kernel) (by decide +kernel) low_d43_10

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(6, 70), (12, 28), (14, 30), (14, 46), (14, 78), (20, 28), (22, 30), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 96), (34, 98), (36, 100), (38, 46), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [6, 12, 14, 14, 14, 20, 22, 22, 24, 24, 24, 26, 26, 26, 32, 34, 36, 38, 38, 40, 40, 42, 42, 42, 44, 44, 44, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 66, 68, 68, 72, 72, 74, 74, 74, 76, 76, 76, 80, 80, 82, 82, 82, 84, 84, 84]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [70, 28, 30, 46, 78, 28, 30, 86, 28, 56, 88, 30, 58, 90, 96, 98, 100, 46, 102, 56, 104, 46, 58, 106, 46, 60, 108, 56, 112, 58, 114, 60, 116, 62, 118, 96, 70, 98, 70, 100, 88, 104, 78, 90, 106, 78, 92, 108, 88, 112, 86, 90, 114, 86, 92, 116]
def Sd1_0_mpG : Nat := 2 ^ 56 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 3 => 2
  | 4 => 10
  | 5 => 21
  | 6 => 82
  | 7 => 81
  | 8 => 17
  | 9 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(4629771061636907072 * 18446744073709551616 + 4629771060558954496), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148820867675914240 * 18446744073709551616 + 6148820867591700480), (6148914689804861440 * 18446744073709551616 + 0), (6124988953138320640 * 18446744073709551616 + 6124988953054433280), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (4919131752989213764 * 18446744073709551616 + 4919131751843889152), (5787213827046133840 * 18446744073709551616 + 5787213827046133840), (4629771061636907072 * 18446744073709551616 + 4629771061636907072), (6124988953138320640 * 18446744073709551616 + 6124988953054412800), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (6148914691236517205 * 18446744073709551616 + 0), (6148914691236517205 * 18446744073709551616 + 6148914689804861440), (4919131752989213764 * 18446744073709551616 + 4919131752989213764), (5787213827046133840 * 18446744073709551616 + 5787213825698693120), (6148914691236517205 * 18446744073709551616 + 6148914691152302160), 6148914691152302160, (4919131752989213764 * 18446744073709551616 + 4919131752921841728), (1431655765 * 18446744073709551616 + 1347440720), (6148914691236517205 * 18446744073709551616 + 6148914691152281600), (6148914689804861440 * 18446744073709551616 + 1431655765), (4629771061636907072 * 18446744073709551616 + 4629771061990610261), (6148914691236517205 * 18446744073709551616 + 5787125522518507520), 6148914691236517205, (4919131752989213764 * 18446744073709551616 + 4629771061636907072), (93823560602965 * 18446744073709551616 + 93823560602965), (361700864190383365 * 18446744073709551616 + 361700864190383365), (1431655765 * 18446744073709551616 + 1431655765), 5787213827046133840, (4919131752921841728 * 18446744073709551616 + 4919131752921841728), (6148914690882814016 * 18446744073709551616 + 6148914690882814016), (6148914691236517205 * 18446744073709551616 + 4629771061636907072), (5787125522518507520 * 18446744073709551616 + 5787125522518507520), (1347440720 * 18446744073709551616 + 1347440720), (6148914691152302160 * 18446744073709551616 + 6148914691152302160), (6148914691236517205 * 18446744073709551616 + 5787213827046133840), (6148820867675914240 * 18446744073709551616 + 6148820866244280320), (6148914691152281600 * 18446744073709551616 + 6148914691152281600), 361789168718009685, (353703189 * 18446744073709551616 + 353703189), (84215045 * 18446744073709551616 + 1431655765), (1519143629599610133 * 18446744073709551616 + 1519143629599610133), 1431655765, (6148914690882814016 * 18446744073709551616 + 4629771061636907072), (6148914691236517205 * 18446744073709551616 + 6148914690882814016), 93824992236885, (6148909172119326800 * 18446744073709551616 + 6148909172119326800), (5787213827046133840 * 18446744073709551616 + 0), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (84235605 * 18446744073709551616 + 84235605), 361700865537824085, (21845 * 18446744073709551616 + 1431655765), 1519143629599610133, (6148914691236517205 * 18446744073709551616 + 6148820866244280320), (6148914691152302160 * 18446744073709551616 + 5787213827046133840), (6148914691236495360 * 18446744073709551616 + 6148914689804861440), (1431655765 * 18446744073709551616 + 0), 6148914689804861440, (6148914691152302160 * 18446744073709551616 + 6148914689804861440), (6148820866244280320 * 18446744073709551616 + 6148820866244280320), (6148914691236517205 * 18446744073709551616 + 5787213825698693120), (6148820867675914240 * 18446744073709551616 + 0), 6148820867675914240]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 4, 5, 3]]
  | _ => []
def Sd1_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[6, 7, 1, 2, 3], [8, 9, 5, 10, 11], [8, 1, 2, 3, 12], [13, 14, 4, 5, 3], [0, 1, 5, 3, 15], [0, 1, 2, 10, 11], [6, 7, 4, 5, 3], [8, 4, 5, 3, 12], [13, 14, 1, 2, 3], [0, 4, 5, 10, 11]]
  | _ => []
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[16, 8, 1, 5, 10, 11], [0, 7, 1, 5, 3, 12], [13, 7, 9, 5, 10, 11], [13, 7, 1, 2, 3, 12], [6, 7, 1, 5, 3, 15], [6, 7, 1, 2, 10, 11], [8, 1, 2, 10, 11, 12], [8, 1, 5, 3, 12, 15], [17, 7, 1, 5, 3, 12], [18, 8, 1, 5, 10, 11], [0, 1, 5, 10, 11, 15], [6, 7, 4, 5, 10, 11], [13, 7, 4, 5, 3, 12], [8, 4, 5, 10, 11, 12], [8, 1, 5, 10, 11, 19], [13, 7, 1, 5, 20, 12], [13, 14, 1, 5, 3, 15], [13, 14, 1, 2, 10, 11], [13, 7, 1, 5, 20], [21, 7, 1, 5, 10, 11], [13, 14, 4, 5, 10, 11]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[8, 1, 5, 10, 11, 22], [23, 24, 7, 1, 5, 10], [23, 25, 26, 13, 1, 10], [13, 7, 4, 5, 10, 11, 12], [23, 25, 8, 7, 1, 10], [27, 26, 8, 1, 5, 11], [23, 27, 26, 13, 1, 5], [28, 23, 8, 1, 5, 10], [23, 27, 8, 7, 1, 5], [16, 13, 7, 1, 5, 10, 11], [27, 29, 7, 1, 5, 11], [13, 7, 1, 2, 10, 11, 12], [7, 1, 5, 10, 30, 11, 31], [23, 8, 32, 1, 5, 10, 11], [33, 27, 8, 1, 5, 11], [13, 14, 7, 1, 5, 3, 12], [23, 8, 1, 5, 10, 34, 11], [27, 8, 1, 5, 11, 35], [8, 1, 5, 10, 34, 11, 12], [8, 32, 1, 5, 10, 11, 12], [6, 7, 1, 36, 5, 10, 11], [8, 1, 5, 10, 37, 11], [13, 14, 1, 5, 10, 11, 15], [38, 13, 7, 1, 5, 10, 11], [39, 8, 7, 1, 5, 10, 11], [40, 13, 7, 1, 5, 10, 11], [41, 1, 5, 10, 34, 11], [8, 1, 5, 10, 11, 12, 15], [6, 7, 1, 5, 3, 12], [8, 1, 5, 10, 30, 11, 35], [23, 8, 1, 5, 10, 34], [42, 13, 7, 1, 5, 3, 12], [8, 7, 1, 5, 10, 43, 11], [23, 8, 32, 1, 5, 10], [0, 7, 1, 5, 10, 11, 12], [26, 13, 1, 5, 3, 12], [8, 7, 1, 5, 3, 12], [42, 13, 7, 1, 5, 3], [8, 7, 1, 5, 10, 11, 44], [45, 13, 7, 1, 5, 10, 11], [23, 13, 1, 5, 46, 10, 11], [27, 25, 26, 13, 1, 11], [27, 25, 8, 7, 1, 11], [27, 24, 7, 1, 5, 11], [23, 27, 25, 13, 7, 1], [42, 6, 7, 1, 5, 10, 11], [13, 7, 1, 5, 3, 12, 15], [23, 29, 7, 1, 5, 10, 11], [23, 13, 1, 5, 46, 10], [29, 7, 1, 5, 10, 11, 12], [42, 13, 7, 1, 5, 10, 11], [42, 8, 7, 1, 5, 10, 11], [27, 8, 1, 5, 10, 11, 35], [23, 6, 7, 1, 5, 10], [27, 13, 47, 1, 5, 35], [23, 41, 7, 1, 5, 10], [23, 26, 8, 1, 5, 10], [8, 7, 1, 5, 30, 11, 12], [8, 1, 5, 10, 11, 35, 12], [23, 29, 7, 1, 5, 10], [7, 1, 5, 10, 43, 11], [13, 7, 1, 5, 10, 11, 19], [23, 13, 48, 1, 5, 34, 11], [49, 13, 7, 1, 5, 10, 11]]
  | 1 => [[50, 13, 7, 1, 5, 10, 11], [41, 1, 5, 10, 11, 35], [27, 8, 1, 5, 34, 11], [27, 8, 32, 1, 5, 11], [17, 7, 1, 5, 10, 11, 12], [6, 7, 1, 5, 10, 11, 15], [26, 13, 7, 1, 5, 3, 12], [23, 8, 1, 5, 10, 35], [18, 13, 7, 1, 5, 10, 11], [27, 24, 7, 1, 5, 10, 11], [23, 13, 48, 1, 5, 34], [8, 1, 5, 10, 34, 11, 31], [24, 7, 1, 5, 10, 11, 12], [51, 13, 7, 1, 5, 10, 11], [52, 8, 7, 1, 5, 10, 11], [27, 13, 47, 1, 5, 10, 35], [27, 6, 7, 1, 5, 11], [27, 41, 7, 1, 5, 11]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[42, 13, 7, 1, 5, 10, 11, 12], [27, 8, 7, 1, 5, 11], [23, 27, 13, 7, 1, 5, 10], [13, 7, 1, 5, 10, 11, 53], [13, 7, 1, 5, 10, 37, 11], [23, 13, 7, 1, 5, 10, 34, 11], [23, 26, 13, 1, 5, 10, 11], [23, 27, 13, 7, 1, 5], [13, 32, 7, 1, 5, 10, 11, 12], [6, 7, 1, 5, 10, 11, 12], [13, 7, 1, 5, 3, 12], [13, 1, 5, 46, 10, 11], [23, 13, 7, 1, 5, 10, 35], [13, 1, 5, 10, 54, 11], [13, 7, 1, 5, 10, 55, 11], [26, 13, 1, 5, 3, 10, 11], [27, 13, 32, 7, 1, 5, 11], [26, 8, 1, 5, 10, 11], [56, 27, 13, 7, 1, 5, 11], [23, 13, 7, 1, 5, 10, 34], [23, 26, 13, 1, 5, 10], [23, 25, 13, 7, 1, 10, 11], [57, 23, 13, 7, 1, 5, 10], [13, 7, 1, 5, 10, 11, 12, 15], [24, 7, 1, 5, 10, 11], [27, 13, 7, 1, 5, 11, 12], [28, 23, 13, 7, 1, 5, 10], [29, 7, 1, 5, 10, 11], [13, 7, 1, 5, 10, 11, 35, 12], [25, 8, 7, 1, 10, 11], [8, 32, 1, 5, 10, 11], [13, 7, 1, 5, 10, 11, 22], [27, 13, 7, 1, 5, 10, 11, 35], [23, 26, 13, 7, 1, 5, 10, 11], [8, 7, 1, 5, 10, 30, 11], [27, 13, 7, 1, 5, 11, 35], [23, 8, 7, 1, 5, 10, 11], [23, 25, 13, 7, 1, 10], [13, 7, 1, 5, 10, 34, 11, 12], [26, 13, 1, 5, 10, 11, 12], [13, 7, 1, 5, 10, 58, 11], [26, 13, 7, 1, 5, 3, 10, 11], [23, 13, 48, 7, 1, 5, 10, 11], [41, 7, 1, 5, 10, 11], [27, 26, 13, 1, 5, 10, 11], [27, 13, 7, 1, 5, 34, 11], [8, 7, 1, 5, 3, 10, 11], [23, 13, 7, 1, 59, 5, 10, 11], [27, 26, 13, 1, 5, 11], [13, 7, 1, 36, 5, 10, 11, 12], [23, 13, 32, 7, 1, 5, 10, 11], [13, 7, 1, 5, 10, 11, 60], [23, 26, 13, 7, 1, 5, 10], [27, 13, 7, 1, 61, 5, 11], [13, 47, 1, 5, 10, 35], [8, 1, 5, 10, 11, 35], [23, 8, 7, 1, 5, 10], [25, 13, 7, 1, 10, 11, 12], [23, 13, 48, 7, 1, 5, 10], [42, 13, 7, 1, 5, 10, 11], [8, 7, 1, 5, 10, 11, 31], [27, 13, 47, 7, 1, 5, 10, 11], [23, 13, 7, 1, 59, 5, 10], [27, 13, 47, 7, 1, 5, 11]]
  | 1 => [[13, 14, 7, 1, 5, 10, 11, 12], [27, 25, 13, 7, 1, 11], [8, 1, 5, 10, 34, 11], [33, 27, 13, 7, 1, 5, 11], [23, 27, 13, 7, 1, 5, 10, 11], [62, 23, 13, 7, 1, 5, 10], [6, 7, 1, 5, 10, 11], [23, 13, 32, 7, 1, 5, 10], [23, 27, 13, 7, 1, 5, 11], [13, 48, 1, 5, 34, 11], [26, 13, 7, 1, 5, 10, 11, 12], [8, 7, 1, 5, 10, 11, 12], [27, 26, 13, 7, 1, 5, 10, 11], [27, 26, 13, 7, 1, 5, 11], [23, 13, 7, 1, 5, 10, 12], [27, 8, 7, 1, 5, 10, 11], [25, 26, 13, 1, 10, 11]]
  | _ => []
def Sd1_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[25, 13, 7, 1, 10, 11], [13, 47, 7, 1, 5, 10, 11], [13, 7, 1, 5, 10, 11, 12], [26, 13, 1, 5, 10, 11], [13, 7, 1, 61, 5, 10, 11], [8, 7, 1, 5, 10, 11], [23, 13, 7, 1, 5, 10], [13, 48, 7, 1, 5, 10, 11], [13, 7, 1, 59, 5, 10, 11], [13, 7, 1, 5, 10, 11, 35], [13, 7, 1, 5, 10, 34, 11], [13, 32, 7, 1, 5, 10, 11], [13, 7, 1, 5, 3, 10, 11], [23, 13, 7, 1, 5, 10, 11], [27, 13, 7, 1, 5, 11], [27, 13, 7, 1, 5, 10, 11], [26, 13, 7, 1, 5, 10, 11]]
  | _ => []
def Sd1_0_stT_L9 : Nat → List (List Nat)
  | 0 => [[13, 7, 1, 5, 10, 11]]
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
  | 4 => 16
  | 5 => 32
  | 6 => 124
  | 7 => 122
  | 8 => 26
  | 9 => 2
  | _ => 1
def Sd1_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 2, 2]
  | _ => []
def Sd1_0_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 3, 4, 6, 6, 6, 7, 7, 8, 8, 9, 10, 10]
  | _ => []
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 3, 6, 6, 8, 9, 10, 11, 11, 11, 13, 13, 15, 15, 18, 19, 19, 19, 19, 19, 19, 20, 21, 21, 21, 21, 21, 21, 21]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 4, 5, 6, 8, 9, 9, 11, 11, 12, 12, 12, 13, 13, 15, 16, 16, 17, 19, 21, 22, 23, 24, 24, 24, 24, 25, 26, 26, 27, 27, 29, 30, 30, 32, 34, 35, 36, 37, 37, 37, 37, 37, 38, 40, 40, 41, 41, 41, 42, 43, 43, 43, 44, 44, 45, 45, 45, 46, 46]
  | 1 => [46, 47, 48, 51, 51, 52, 52, 54, 54, 55, 55, 55, 56, 56, 56, 57, 57, 57, 59, 60, 61, 62, 63, 65, 65, 66, 67, 68, 69, 71, 71, 71, 71, 71, 72, 73, 73, 73, 74, 74, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77, 77, 79, 79, 79, 79, 79, 80, 81]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 3, 4, 5, 6, 7, 8, 8, 9, 9, 9, 9, 10, 11, 11, 15, 15, 16, 16, 16, 16, 16, 17, 18, 18, 18, 18, 20, 21, 21, 22, 22, 22, 22, 24, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 29, 29, 29, 30, 31, 33, 35, 35, 35, 35, 36, 37, 39, 40, 41, 41]
  | 1 => [41, 41, 42, 44, 44, 44, 46, 47, 47, 48, 48, 49, 49, 49, 49, 50, 51, 53, 55, 55, 55, 56, 57, 57, 57, 57, 59, 60, 61, 61, 61, 62, 64, 64, 64, 65, 66, 67, 68, 69, 71, 71, 71, 72, 73, 73, 74, 75, 76, 76, 76, 76, 77, 77, 77, 77, 77, 80]
  | _ => []
def Sd1_0_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 4, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 11, 12, 14, 15, 16, 16, 16]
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
  | 0 => [(4, 0), (0, 0), (1129366016, 0), (5, 0), (1052931, 0), (262407, 0), (932561814273, 0), (790787, 0), (1347191296, 0), (826540546, 0), (262408, 0), (790784, 0), (10, 0), (1094976002, 0), (1207439721217, 0), (1152394515201, 0), (6, 0), (1347469824, 0), (524544, 0), (1740586091265, 0), (3, 0), (1102080, 0), (810287616, 0), (2, 0), (786695, 0), (1156470539009, 0), (1052928, 0), (83943936, 0), (83960320, 0), (524547, 0), (1078985216, 0), (1162347008, 0), (889266688, 0), (1162609152, 0), (1343279617, 0), (1048840, 0), (93377024, 0), (826540545, 0), (8, 0), (7, 0), (1342984705, 0), (262401, 0), (1343246849, 0), (1129366017, 0), (42017281, 0), (262402, 0), (827081217, 0), (893649409, 0), (1157685760, 0), (1095778817, 0), (42000896, 0), (268493313, 0), (1343279618, 0), (1095778818, 0), (856322, 0), (25223681, 0), (1069314, 0), (894452225, 0), (268509697, 0), (1364247041, 0), (73986, 0), (1363968513, 0), (553910785, 0), (894468609, 0)]
  | 1 => [(8430080, 0), (1343246850, 0), (1128530433, 0), (806097408, 0), (1094976001, 0), (1097984, 0), (1129366018, 0), (620831232, 0), (1162084865, 0), (894435840, 0), (42000897, 0), (8448, 0), (1102082, 0), (1162641921, 0), (25240065, 0), (807170, 0), (73984, 0), (893649410, 0), (1124336129, 0), (1162625537, 0), (57600, 0), (268460545, 0), (25207297, 0), (827081218, 0), (24834, 0), (893911552, 0), (268476929, 0), (1125175809, 0), (9, 0), (1, 0), (1342984706, 0), (1364247042, 0), (93377025, 0), (58794496, 0), (8462848, 0), (1048832, 0), (57602, 0), (92537345, 0), (893927937, 0), (786688, 0), (819456, 0), (58794497, 0), (1081600, 0), (1162363393, 0), (24833, 0), (8446464, 0), (1162641920, 0), (1074795008, 0), (42017280, 0), (41216, 0), (1125175808, 0), (894468608, 0), (57601, 0), (41217, 0), (73985, 0), (1097985, 0), (1065217, 0), (803073, 0), (540929, 0), (1102081, 0), (819457, 0), (807169, 0), (1081601, 0), (1069313, 0)]
  | 2 => [(1065218, 0), (803074, 0), (1097986, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 4 => 2
  | 5 => 45
  | 6 => 390
  | 7 => 405
  | 8 => 15
  | _ => 1
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [14316289064960, 68900265787393]
  | _ => []
def Sd1_0_cpT_L5 : Nat → List Nat
  | 0 => [4453379276809, 115970605059, 937673424909, 3583521259520, 4228111269916, 5687233478656, 305789140998, 3596883787796, 4042894802959, 536081399813, 2840922095636, 3753046245403, 2595197353989, 3631854387225, 1352608579593, 1420017598469, 6147059548179, 5491200163864, 625892196362, 2317537509379, 3212713328650, 4014127054849, 4487637368852, 3615256215567, 3968938344453, 266631512069, 721788403723, 5294636269573, 1033854320644, 3406588674058, 5030495780877, 1548373262349, 4120289935363, 1045705523209, 2095529394194, 419384000519, 1594247413766, 2328787746835, 5677384925185, 2596104241153, 26425294850, 1448037449743, 4163056107540, 1507147317253, 1772847300613, 3777093107729, 2352462626835, 3246343716887, 196842160132, 473546620936, 615252688905, 1019747958795, 3449385779224, 3114179887118, 5127873167361, 5699968172045, 1903684157457, 5058660073502, 5763664183306, 1490376327173, 3696379887642, 2171363917838, 3283374768135, 5561558892568]
  | 1 => [5761966538762, 6226711674905, 238121779205, 281750929409, 750298071052, 5573398691850, 2906017169410, 2958262927363, 3789983973401, 1874361384976, 5571701047306, 945640505358, 3890255233050, 4657115758621, 3050723672066, 1611862769669, 3204782948374, 4969811410945, 1356441255942, 2112437616642, 2948071686165, 3849258401795, 5543007682580, 510091853825]
  | _ => []
def Sd1_0_cpT_L6_g0 : Nat → List Nat
  | 0 => [486244679755, 416456835072, 443047739453, 587371184136, 577149337604, 150940811301, 400287399975, 406104506461, 704654999555, 38126354479, 647784366122, 714343251970, 13759021076, 588363661358, 103245873163, 439937466371, 7936213026, 713606758422, 114190057507, 152391974915, 377843351594, 117910339635, 261517606957, 498354552871, 636646981744, 710440321096, 101683036199, 280297013251, 595828277253, 674871771137, 233703473244, 83239829553, 298133880893, 526050525223, 608638795818, 251569373279, 670362697824, 162482552840, 170255646760, 335890022439, 686215200791, 340000112670, 71075823674, 460034867239, 640071172154, 697724567553, 284556984320, 10354294821, 44645875732, 269870497864, 333691879453, 428589121536, 88706580543, 417547550737, 644968087598, 38925238288, 631113318495, 692369489988, 44094259249, 558952480812, 155080851499, 299579736085, 624054501399, 176462823502]
  | 1 => [211840925701, 352762265600, 434859868186, 656110452741, 688432742400, 48316088325, 199501348922, 322206302288, 90380566550, 513151074351, 542155997185, 656219242496, 33453899780, 79128363008, 87639261233, 335456370783, 379227865110, 414605705259, 695270047786, 156795994185, 541012852775, 592793632855, 286422859844, 691534102558, 103009026057, 216401641472, 226091794523, 415396069470, 518917849149, 612547756066, 694198140966, 163599482890, 487578206208, 635332591619, 51379437595, 112295280689, 411410366568, 466196627517, 611303489604, 168269840414, 205784940574, 367541944359, 7997161475, 234557997149, 600495489050, 221059547136, 544625655847, 158300635210, 94550818819, 269972406337, 337688264788, 419132866639, 407819649058, 163277766731, 175183298567, 618346709051, 686645772372, 36279025664, 562789417045, 429024411724, 627908935680, 57328271376, 649516351553, 220870148135]
  | 2 => [356355539032, 594345459757, 116649689156, 472283873300, 697747570714, 62480842755, 378353156112, 612181409902, 142842003476, 222903533578, 277278818307, 399252062238, 505751666698, 56010276884, 73639067668, 104423424016, 375285940325, 531620626530, 695989895283, 225438531584, 555059970086, 267233132578, 128677117955, 163403595786, 342416949264, 375349706854, 300854149199, 18635751464, 473218613309, 549940690987, 648481013769, 45245071380, 673555546205, 475160772717, 477232889872, 506070958120, 512178782219, 72340471809, 413057482773, 479097782314, 521590800387, 274554880000, 476142501906, 435836878864, 70706593835, 207837397074, 307337822285, 550720110633, 657688625168, 643832152090, 6839140386, 26362380331, 122297516093, 361157099560, 253305290814, 518067912728, 641278672937, 415736528917, 74957127696, 598570106896, 161867431937, 387182559281, 662149398531, 666779320425]
  | 3 => [448875593754, 640664666112, 365875494974, 590608334955, 53274279991, 641921974274, 3433168928, 8503623683, 76312805427, 79711371324, 36637442064, 164988911692, 516533125188, 567184982055, 14240514087, 243190595629, 91278999617, 419308437507, 198628540500, 447442255978, 364756402221, 466582634527, 498056364054, 327798685716, 337649205271, 651349065777, 86108405760, 164410884113, 376941838336, 485729828924, 141432848387, 390623133799, 478119198772, 448259424312, 204735643736, 227774169133, 267141447738, 715706531877, 529219846184, 25587679255, 209311367185, 94796709925, 569116721215, 126091198486, 389802688533, 508169486339, 257144258560, 386654863450, 229609439232, 32606126085, 482156085259, 536081793040, 629559721991, 172586369027, 212999012355, 375946608708, 93360160784, 170991681558, 127535349768, 639478857731, 651596202043, 298981392384, 630377349165, 206011760681]
  | 4 => [367854747740, 515944874001, 36541038592, 41721856003, 364586336256, 692715716632, 29988028450, 154327580675, 220870803473, 311988977664, 510762549297, 633155420195, 30195712017, 68688412729, 57798098944, 206247821321, 613276516398, 643131113550, 11204558864, 666169638970, 122826194961, 357884231690, 468601339917, 130214395912, 276024262712, 223858065413, 303623831597, 463070822462, 200340013141, 85331738624, 684474105856, 4474601475, 44203442184, 656586899486, 212857978919, 216783650818, 115552616516, 465921966081, 67211231288, 261886902282, 496136552527, 540775612420, 123726659604, 141006143558, 495311323205, 536241831976, 268374573064, 423925252158, 471868768272, 496578789478, 250368557105, 357310332929, 192597065807, 223662833681, 371135938598, 629844738051, 669999235114, 1079443456, 520962310147, 79860465725, 149108949013, 412833677312, 522971840569, 75876401211]
  | 5 => [466550915148, 498066456597, 573254991902, 595129270288, 182130245670, 619837718607, 37010014242, 52124909569, 185343148054, 304562241573, 548100833309, 141229228042, 262760562764, 455807795230, 185320734760, 278204317760, 348237201408, 37556715566, 165908185165, 216013602905, 301643661328, 371275726848, 678246416389, 708897800192, 301634551811, 477095198720, 690774933520, 144311451653, 407193583624, 506502774823, 565548810285, 605962043393, 281867714583, 554615373904, 263323975696, 265416671269, 565088682035, 711272693783, 671774605328, 449178697835, 463126659124, 630208200709, 333471481895, 524819628035, 720722329675, 215899308032, 401384407141, 487858962435, 674128789617, 85258862637, 262828392523, 337223745574, 200509816918, 138701504580, 223548342362, 480352600084, 544451592212, 39312883735, 180624031745, 301864255525, 657109811203, 44734218280, 153438060547, 350715248640]
  | 6 => [389592252423, 94279434282, 233260253200, 273517445169, 520563064832, 130976383000, 200533278730, 464802807853, 631296622654, 519737835525, 658488623120, 74314088464, 538334724183, 52852424758, 276939079683, 366640234496, 586575249411, 320046694416, 398467923971, 557248151572, 318056300549, 523027415045, 671928483843, 190558568459, 429815300118, 475759837243, 366168899664, 112800104508, 227374465027, 445480435732, 426347331604, 356978655277, 189591650386, 358468681765, 532275855435, 437440151598, 561441079330, 67808788532, 112602316800, 406458138662, 165977915412, 460978913356, 603449131116, 26426736684, 369802608678, 116145717311, 212776648706, 360412938279, 205814366288, 168654864461, 438891315203, 3974955011, 126013603910, 306294226953, 460389023812, 472788041765, 554771873872, 145723490372, 606908121150, 190130552915, 522295509026, 177604526159, 335173320763, 721675812864]
  | 7 => [219655831552, 705065385987, 280539430961, 322233040899, 459118608387, 698555301904, 627783499887, 664573706240, 572162899978, 601860276224, 523533418516, 294777323588, 68865884171, 197573017638, 296853635118, 605497655316, 670361387024, 66337570834, 106194599964, 156070182928, 255620284510, 494162870314, 571840135181, 82580996096, 389714804822, 412753330266, 480997670929, 274197315600, 348516581379, 406834249748, 429593264177, 569102434379, 12936806400, 32094355501, 441700450327, 592140959745, 436262600774, 682860937310, 393599975427, 608926760994, 443225473103, 706656075829, 491729977426, 496269721620, 639378325504, 372725055488, 74779328571, 343286874210, 366124335150, 141738573863, 224328024107, 319067586563, 430414299157, 476138700845, 483676717073, 550155517975, 615454277673, 470216802320, 10650910754, 631760027653, 690826313802, 481088307202, 183629119540, 308336656439]
  | _ => []
def Sd1_0_cpT_L6_g1 : Nat → List Nat
  | 0 => [353576353834, 215020339200, 244792164355, 275918946365, 331375181875, 397665763345, 543579504678, 445357031446, 587668717648, 532679229448, 359553826818, 523290214403, 185182453803, 547833643008, 621836894225, 359346077718, 396274040925, 105032450115, 162777006083, 563173064756, 577579712520, 215383212066, 161597161492, 670154555460, 143942483971, 236773376061, 300206391393, 370065539101, 451829235820, 503914496039, 474867761193, 583517208598, 34106507267, 539936751636, 346873135106, 11403526182, 93182361642, 682528473202, 16464412675, 18993119234, 95650709543, 630199550014, 631008985156, 271813705771, 502079750170, 543064719360, 40858026031, 398464057352, 457197355053, 581858164754, 696128503808, 530423873583, 123964227587, 491919769679, 544427409408, 241810931769, 491094540327, 666043088896, 674553987140, 83906658366, 97928216635, 138490347591, 189197058048, 328221720655]
  | 1 => [338844778542, 122538098757, 392754495522, 257199570944, 663494459501, 684040978507, 660429013052, 686933803047, 50864455680, 307726975061, 59608530990, 144892166183, 211556958215, 368716808285, 485285691454, 318923014147, 184318427156, 206952857639, 547611148288, 283453292640, 227776069632, 327390789643, 371060506724, 540340256770, 564462420033, 218879885312, 240627744862, 283927773235, 12494241794, 56260034598, 450695069735, 68459560973, 471690969125, 591931179016, 629684699136, 75695390750, 423349583951, 299550441473, 404219691070, 64085164040, 277650931791, 444144746557, 136753381415, 146820104228, 203275501621, 292342595597, 618321084455, 166169280512, 673943715878, 444899917827, 664228724741, 666914914393, 181842149456, 116331249706, 389855445037, 427158536245, 669912006735, 105776807953, 653348438078, 675776495619, 326777110565, 506248691728, 79698460688, 104950202427]
  | 2 => [671886540813, 262556221460, 467296518160, 550736822310, 557447118886, 22442016809, 355412279379, 69267488768, 449429569536, 7192248356, 200905326679, 105420095508, 352294600743, 460724633679, 584663629827, 593136713758, 214514401296, 55641440299, 541281353731, 127130664961, 657772904451, 93452959810, 556338774032, 591409971203, 245711110181, 338942165032, 7016874019, 222997577729, 234903109643, 712967061507, 137591586818, 531066847327, 617603661924, 676097294339, 38878642224, 411716878441, 500416512093, 585480732672, 637864509515, 51644923956, 135333150765, 656446783589, 699394752619, 25664290858, 220028403715, 256453443587, 318365302786, 354027176035, 524017926246, 547184377915, 492747161687, 494839857189, 225401962499, 299796594728, 681404334083, 58856701953, 335222407188, 348740321319, 171507720, 354844344323, 375705501716, 413420093450, 89870565440, 654111211520]
  | 3 => [40603549699, 198916571175, 649330753590, 123353235498, 4242014241, 534309109798, 52685045813, 258425421854, 399992225881, 660370423870, 666202341402, 95392628757, 195787620392, 190595792896, 583365689410, 403782697000, 485636177961, 690467831808, 126017667072, 273421303812, 488998240338, 239743926275, 450926215188, 554117758981, 386427846696, 504533549095, 571401699412, 636232925210, 295415775271, 583655948322, 549469880385, 651850743851, 629381267515, 417301856338, 519525498919, 142795866178, 46790082610, 77658914816, 187477131345, 309449326654, 607506530347, 703441666109, 340838383619, 591061581870, 636136652809, 54885941272, 196329209931, 715105501297, 501861842981, 50214273075, 590235697211, 387721723985, 207544778752, 589836124230, 214967451721, 3304652831, 140042895432, 433043734531, 492193841186, 478696112175, 340674150494, 507167965224, 548302291002, 671007244368]
  | 4 => [551916011566, 287499288636, 342360719360, 536717361157, 115730350096, 592151183453, 83283214347, 382955225172, 168862810174, 563204784162, 673182318612]
  | _ => []
def Sd1_0_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L6_g0 (c % 8)
  | 1 => Sd1_0_cpT_L6_g1 (c % 8)
  | _ => []
def Sd1_0_cpT_L7_g0 : Nat → List Nat
  | 0 => [271458762875, 317188407376, 337442111613, 356465705040, 453217288316, 306144215120, 582720880658, 312310235261, 647158038549, 228103356524, 170164027472, 225420181633, 250288603177, 470474621027, 556429738023, 583313260663, 597646049303, 235387945078, 385350303767, 477796696172, 482622963713, 499981942825, 571560689788, 609814052994, 261996740684, 338215239683, 691717800066, 3306029095, 5260050548, 24511447063, 141489799271, 57198706772, 126094737447, 652484411452, 75366465559, 177073946647, 254953390196, 349404921877, 480004014183, 480623984728, 93572169844, 474850066473, 446817501308, 537229525003, 16442130551, 273996841053, 299358093381, 373579382902, 15939141740, 120677531674, 174717534247, 330865115235, 393395372088, 664924061809, 285597564967, 677584109643, 248836194422, 687850913868, 113056415813, 178280333431, 66108129388, 111835086956, 88293376041, 134020333609]
  | 1 => [454740803668, 603920531477, 352876822528, 511008047104, 691908247552, 385251016807, 397620019211, 595376799874, 647614234647, 282041909375, 579658711078, 682784981061, 73358508155, 204744622184, 214152839286, 4805689461, 463846178934, 267162288221, 537974603851, 53154087005, 418623782912, 637148266535, 240109682815, 391351959570, 315131297876, 630648537212, 6763315280, 543841255424, 81136975873, 524575506560, 543433424934, 657206149136, 606258069630, 115366494335, 184023842855, 229261049972, 472229412887, 531000590375, 273145921557, 203077845085, 486887325717, 589205012525, 481514881150, 663633592400, 54984573003, 157045227639, 331372298279, 432667230326, 589239091321, 634966048889, 245437497367, 676305895504, 32148815872, 347020787842, 406738567287, 665261703248, 52157612150, 97884569718, 400805068823, 161507115112, 633083265042, 403778502659, 500021330024, 85604433989]
  | 2 => [529281515600, 594505433206, 630503440402, 172503400451, 456612708355, 522341253123, 534791127041, 47456190524, 188636725365, 194688647171, 427824644134, 523746934864, 133536415765, 471552688241, 40695693434, 84231389305, 88813142039, 213033091111, 264386183168, 524024086608, 194734850087, 302040023120, 457792159767, 115001917478, 606525980741, 19937427576, 239442002026, 174416724076, 625459593338, 367647916035, 40776958071, 295228932096, 694028927051, 299197530239, 582113493018, 591513190416, 261465178205, 405268332648, 49673535596, 176164831325, 578115534951, 562445942904, 581977899128, 58009518193, 86692331645, 272431251456, 665345917054, 41034055760, 461251346448, 568352964608, 395811815450, 461035733119, 546662121595, 217767805027, 447453855760, 466916474949, 496732209163, 133361106960, 207287025744, 227046916204, 573270327414, 249232162857, 418753937408, 594398347390]
  | 3 => [23489085515, 280134877207, 693155463191, 168570322970, 201977298947, 564934738028, 4203610228, 408270340218, 196204494954, 637769809923, 635658633342, 170174119956, 534718709866, 329239822453, 621731119127, 20380057623, 99783540858, 121755271184, 538116685840, 609256407164, 654983364732, 265243787267, 382699503634, 578933162101, 52166131728, 360314765313, 229432229927, 233504571500, 30897602561, 196397826066, 516420534347, 600883265652, 261621743738, 262356271104, 620983615526, 622453456899, 73817325594, 101445271591, 192520716304, 309739192343, 411275100278, 457002057846, 498057609300, 508254027880, 542358568976, 214705963024, 439800627327, 487743422503, 69990088804, 79126724701, 502660005888, 678718210071, 689493966975, 104248705148, 15990456341, 330118856779, 439965712490, 395342774380, 463625584651, 213096398966, 198620610560, 310000025600, 118277079079, 32307609718]
  | 4 => [212971552885, 491153784848, 102877364299, 581144412199, 598132850792, 516302831736, 358810386516, 563876003879, 168757952513, 202862493699, 20108607504, 216901419130, 639111069809, 277805400191, 323532357759, 391559643256, 240705470539, 133754322944, 61057269844, 155988787319, 240386637946, 400151543888, 583057735805, 490079977594, 643953787006, 689680744574, 86863511568, 151657709584, 360167964673, 8124366923, 458314547325, 358368280699, 374107668588, 552184840193, 623801008236, 448930971751, 156121038961, 189057794123, 295010238580, 618155409533, 227218096144, 323786113124, 399503261796, 249403342864, 446351147111, 500569014388, 598669131884, 620854378537, 138946084990, 315572879444, 654984740983, 149486764131, 169109356544, 8057454637, 67775955032, 654087094356, 689867390994, 89961201709, 375825825908, 437190983784, 480703217702, 273639866407, 78391410810, 121462587431]
  | 5 => [124118368378, 268190154755, 266681843738, 525851164688, 441307299961, 72030421061, 216241668107, 572484681803, 575390679160, 632830230634, 212112441452, 257839399020, 168703623292, 11493572611, 327179698179, 384200671232, 550257885202, 3398172732, 356596252747, 672004964451, 318974132347, 642145583229, 659123208231, 310649749520, 559334096980, 572213887094, 97713389692, 190179639424, 133752946772, 338818564134, 391425097846, 581296848937, 615379304448, 683978915915, 106249257059, 194230943867, 213267578918, 58843136075, 340872855555, 444763471971, 509003169921, 584718614646, 590906916993, 13077708800, 385461911591, 464298442752, 256934543439, 53825437756, 328183382133, 67267854354, 559656861812, 249910329462, 667168276480, 28257288195, 173004161035, 316739092588, 511518375947, 198547210343, 351641075811, 397289128024, 200988885067, 363705925745, 419474374701, 652354191479]
  | 6 => [656271147092, 184786681859, 313358745675, 468948287592, 499678445671, 98728673380, 174445822052, 245047427151, 289987362939, 438744187007, 628529496065, 12245532775, 156159967271, 651872960587, 77469450361, 103994622045, 206231896103, 350010474595, 433964843111, 466368462952, 202955816998, 527611002999, 90515439700, 342645735504, 396735742069, 473845465111, 318507712512, 429029654612, 494565916801, 49476468739, 270966980688, 581974098023, 293657182231, 378061979771, 416765378571, 44892618832, 268387156048, 269710721024, 660977942549, 461324615804, 258314469492, 167768817687, 606363058214, 474676264981, 557119963211, 26936475761, 539900182651, 394513219663, 404217987088, 24356651121, 263343308918, 285538123845, 334276657236, 383338610748, 172718948436, 239330197626, 553998549112, 599725506680, 603285880959, 56676843521, 424695562263, 247434772501, 299408228432, 56234344569]
  | 7 => [637922443344, 305927684217, 450884337702, 137497280538, 373051228268, 444357673035, 529020485655, 658706137108, 610924232727, 19312803957, 620753453181, 662671196199, 666480410749, 134917455898, 137262858243, 159448104963, 503645667434, 527329263616, 572385067046, 48990847096, 610758295590, 611330949247, 501065842794, 477761110032, 218564526184, 331039178812, 326230999170, 412942925884, 204017762304, 226203009024, 392709996545, 129873608831, 152681775125, 575120146455, 204803997719, 242300616773, 505715097703, 518665076859, 538264731764, 583991689332, 115745751165, 328354562071, 543169445968, 32262848616, 580814831685, 97486766204, 496021995646, 515146055797, 535374331904, 542874992739, 20583219280, 338525028368, 514583232535, 134138757123, 97817264144, 256100335724, 31621906473, 278285582377, 601991413864, 275528351783, 438915366928, 609629896715, 33257029748, 397177454661]
  | _ => []
def Sd1_0_cpT_L7_g1 : Nat → List Nat
  | 0 => [616263450642, 660393820163, 28115075156, 366105591911, 71804321867, 123312341030, 264281391143, 316601925692, 102899974165, 197569478712, 473483444224, 612452990979, 180199686247, 279473225784, 69224497227, 404010106960, 486061834309, 114486083585, 356669849723, 402396807291, 460063244304, 457732718705, 563717865495, 645621612567, 494453915671, 175087157361, 527141175380, 678951845891, 563514638452, 544525058051, 76251660412, 64180650092, 159979602033, 386709782603, 438457597953, 597556461684, 325945000060, 135806189584, 253261906026, 437613756455, 334619607128, 568293523482, 66204729382, 499416301687, 644660002855, 658525716560, 543038308391, 239501377559, 242149818486, 520391295084, 7074021376, 66960228458, 183132225592, 610952413306, 132184146046, 321670217853, 525224181783, 99135782938, 127963693174, 270540406810, 690049908855, 80059236375, 335062106187, 132959633447]
  | 1 => [373222408208, 446502666266, 549280612375, 623014051924, 102261456899, 345546293269, 525732413544, 635879293027, 636688793706, 668487057446, 131876520024, 620434227284, 207550939174, 213780267096, 30626480244, 589054214167, 666280788052, 603920793623, 608986398776, 107180851226, 126647336976, 550238683220, 185042206839, 50470912039, 327751106640, 447722946599, 463065120807, 525056016410, 671887785985, 66036170752, 273591828606, 368879534098, 137853206531, 615390380148, 538991722496, 653966311463, 680411136016, 386122907752, 571947286567, 27144290410, 55177904249, 397836877824, 502600564811, 658256429169, 71126417426, 110949040254, 138616111115, 399977742337, 538465009793, 83720601713, 678926352453, 360642379902, 502091284480, 326225035287, 117439266904, 413690429539, 482429829158, 188141600848, 401253859348, 204847448139, 411110604899, 486877167616, 196680941672, 372499021940]
  | 2 => [409572409367, 683086250084, 160014860288, 194281406490, 480445333515, 259363700774, 238399324252, 325642027026, 339280592956, 346363592825, 401337745514, 462743404652, 477865508875, 517608636539, 664677318695, 406066757752, 492319998021, 560429793386, 664156241938, 679795818618, 543293440088, 20651704336, 253028663312, 81687085160, 89714327668, 620799918155, 372630290516, 459363057739, 62867832848, 162245902454, 305154228240, 618220093515, 601267306614, 397956612180, 348960129024, 358869762087, 472821661821, 28412346476, 54671900698, 50597593129, 88777949301, 186328612948, 395376787540, 149224554496, 251552530548, 420820287594, 441223348308, 364036685943, 668648996964, 560754982988, 613176246380, 357236801653, 415715033088, 569403244562, 635361493033, 657693933571, 473762627712, 240337223703, 483082436647, 555666374784, 390332940404, 677135646720, 39361445994, 428422135811]
  | 3 => [556069617664, 128588447819, 578254864384, 75195220092, 540517531727, 45850951683, 163306668131, 547151085591, 622421278799, 216361730069, 467797606527, 534528589842, 606849400912, 213781905429, 149546139651, 265801105424, 604269576272, 551543308409, 680872116312, 42228908152, 308602863735, 230061572107, 392112308240, 14461829238, 230317424756, 55349084176, 63504842791, 283267170304, 458028810340, 459325374592, 480010764404, 534074032208, 426800119929, 538271809559, 539932557412, 216301043712, 208738058363, 546733555811, 43759894539, 87500193900, 108983812221, 109685440553, 151684186232, 370416156747, 599225729142, 273846173696, 372632780921, 37438685222, 218986250263, 227993518119, 350022074368, 526080278607, 73586966621, 147572850772, 356655628291, 549741789253, 618481188902, 378840875011, 693732638740, 184114479179, 613488459787, 249338396780, 547161964613, 268383617146]
  | 4 => [271523643433, 297739616349, 542119100454, 163995648003, 679798177876, 517779816486, 666434863192, 26495090804, 512561905664, 688620109869, 68322197620, 114049155188, 521363390582, 638747017309, 152725356555, 184727240807, 374450683943, 402104647788, 556883312663, 276433928268, 443591557220, 20993802360, 229553143809, 358337675340, 26884833401, 542118117495, 666921599036, 672663339133, 109892599934, 270687142008, 530999738452, 524207456349, 379848622173, 245555265656, 610631155833, 619487756288, 540188672084, 87748706429, 73549676662, 485011488806, 601489080320]
  | _ => []
def Sd1_0_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_0_cpT_L7_g0 (c % 8)
  | 1 => Sd1_0_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_0_cpT_L8 : Nat → List Nat
  | 0 => [4727354425367, 16225417166871, 7283529482333, 8518157336669, 12413320036445, 7087375319041, 7861116731485, 11628876988509, 2897678631005, 3289371574365, 13959296843777, 15499847729153, 3495210647553, 4334182203393, 1775851339777, 3425555382273, 5117160128535, 7328561299479, 11657400483933, 15126709403649, 1258925850625, 5028382441473, 10469702434817, 18399120654429, 6983193526273, 12230748209245, 6265744654429, 1530275692545]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 4 => Sd1_0_cpT_L4
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | 7 => Sd1_0_cpT_L7
  | 8 => Sd1_0_cpT_L8
  | _ => fun _ => []
def Sd1_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 2]
  | _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 5, 6, 9, 12, 14, 17, 18, 21, 23, 25, 26, 28, 29, 31, 33, 33, 35, 39, 40, 43, 44, 46, 48, 48, 48, 51, 53, 56, 58, 59, 61, 65, 66, 70, 73, 75, 78, 79, 82, 83, 84, 87, 88]
  | _ => []
def Sd1_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 4, 5, 9, 12, 14, 16, 18, 18, 20, 20, 21, 26, 26, 30, 31, 35, 37, 41, 42, 46, 46, 46, 47, 52, 52, 55, 58, 60, 62, 63, 69, 72, 76, 83, 86, 88, 95, 97, 98, 103, 106, 109, 110, 111, 112, 113, 116, 117, 120, 121, 121, 122, 122, 123, 124, 125, 127, 129, 130, 130, 130, 133]
  | 1 => [136, 140, 141, 141, 147, 149, 150, 154, 154, 155, 155, 159, 159, 161, 164, 164, 165, 166, 166, 169, 171, 172, 172, 173, 173, 173, 177, 178, 180, 182, 185, 186, 188, 191, 192, 194, 196, 198, 201, 202, 206, 208, 209, 210, 211, 212, 215, 218, 222, 225, 226, 227, 230, 231, 233, 235, 236, 238, 240, 241, 245, 248, 250, 253]
  | 2 => [255, 258, 262, 266, 268, 268, 270, 274, 276, 276, 279, 280, 281, 284, 285, 285, 287, 290, 292, 294, 294, 297, 298, 302, 303, 306, 307, 307, 308, 313, 315, 315, 318, 319, 321, 324, 326, 329, 331, 331, 334, 337, 344, 344, 347, 348, 352, 353, 353, 354, 358, 359, 362, 364, 365, 369, 372, 373, 375, 377, 379, 381, 384, 385]
  | 3 => [386, 389, 393, 395, 397, 397, 397, 401, 404, 404, 407, 410, 410, 411, 411, 414, 415, 416, 419, 421, 424, 427, 429, 432, 433, 435, 437, 441, 443, 443, 444, 445, 448, 448, 450, 454, 456, 458, 459, 460, 465, 470, 470, 471, 473, 475, 480, 484, 486, 488, 490, 492, 493, 494, 496, 497, 498, 505, 506, 509, 510, 510, 513, 519]
  | 4 => [519, 521, 522, 522, 524, 526, 527, 529, 533, 534, 536, 538, 540, 542, 544, 546, 546, 546, 547, 547, 550, 552, 555, 558, 563, 564, 567, 568, 571, 574, 574, 577, 578, 579, 582, 584, 586, 591, 592, 595, 596, 601, 602, 602, 604, 607, 608, 611, 612, 613, 615, 616, 618, 622, 623, 625, 627, 628, 629, 630, 633, 636, 638, 641]
  | 5 => [645, 647, 649, 649, 651, 656, 657, 659, 661, 663, 664, 666, 667, 670, 674, 679, 683, 683, 683, 685, 687, 690, 692, 695, 695, 698, 702, 704, 707, 708, 710, 714, 715, 717, 717, 719, 722, 722, 725, 725, 728, 732, 732, 734, 736, 737, 739, 740, 740, 745, 746, 746, 747, 749, 750, 752, 753, 755, 756, 758, 759, 762, 763, 764]
  | 6 => [768, 769, 772, 774, 774, 776, 779]
  | _ => []
def Sd1_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 5, 6, 6, 6, 7, 9, 10, 17, 21, 24, 27, 31, 34, 40, 42, 43, 44, 44, 45, 48, 48, 48, 54, 54, 56, 58, 59, 60, 62, 66, 69, 73, 73, 74, 76, 79, 80, 81, 81, 83, 86, 86, 87, 88, 90, 92, 96, 97, 100, 101, 102, 103, 106, 108, 114, 116, 120, 123, 123, 124, 125, 127, 129]
  | 1 => [131, 135, 140, 142, 143, 148, 148, 149, 151, 153, 155, 157, 158, 161, 162, 164, 166, 169, 171, 175, 178, 178, 179, 181, 184, 185, 187, 189, 192, 193, 195, 198, 200, 200, 202, 203, 205, 205, 207, 213, 216, 217, 217, 217, 218, 219, 220, 224, 228, 237, 240, 242, 245, 246, 249, 251, 252, 252, 254, 255, 258, 258, 258, 259]
  | 2 => [259, 261, 262, 264, 266, 266, 267, 269, 272, 273, 274, 279, 279, 282, 282, 284, 285, 287, 289, 290, 291, 292, 296, 299, 302, 303, 304, 307, 309, 313, 315, 317, 318, 322, 324, 325, 325, 329, 329, 330, 332, 332, 333, 335, 337, 340, 343, 346, 348, 348, 350, 354, 357, 359, 362, 363, 366, 367, 369, 371, 373, 375, 376, 377]
  | 3 => [379, 380, 383, 385, 385, 389, 395, 398, 404, 406, 408, 410, 413, 413, 414, 416, 417, 419, 423, 424, 425, 427, 427, 427, 427, 429, 431, 431, 433, 436, 438, 443, 443, 445, 447, 448, 449, 451, 456, 457, 461, 463, 464, 467, 467, 470, 471, 472, 474, 476, 477, 479, 482, 488, 491, 493, 494, 498, 499, 499, 501, 502, 504, 507]
  | 4 => [508, 508, 510, 514, 516, 516, 520, 524, 526, 529, 529, 533, 535, 536, 537, 540, 540, 541, 542, 543, 548, 549, 551, 552, 554, 558, 559, 562, 562, 566, 569, 571, 573, 575, 579, 579, 580, 586, 586, 588, 590, 590, 590, 593, 595, 598, 599, 603, 605, 608, 610, 613, 614, 615, 616, 617, 620, 625, 627, 629, 630, 633, 635, 635]
  | 5 => [638, 638, 639, 640, 640, 642, 645, 646, 647, 655, 655, 660, 661, 663, 666, 667, 668, 672, 673, 674, 677, 679, 683, 685, 685, 685, 687, 689, 691, 696, 697, 700, 700, 701, 701, 701, 702, 705, 707, 709, 713, 716, 716, 717, 718, 720, 721, 723, 725, 727, 729, 731, 736, 739, 740, 742, 744, 749, 749, 751, 754, 756, 761, 763]
  | 6 => [765, 767, 771, 771, 773, 775, 778, 778, 782, 787, 789, 792, 796, 799, 799, 799, 800, 801, 804, 805, 806, 809]
  | _ => []
def Sd1_0_cbT_L8 : Nat → List Nat
  | 0 => [0, 2, 5, 5, 8, 12, 14, 14, 14, 17, 19, 20, 24, 26, 27, 28]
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
  | 0 => checkCutEntry dom_d3_2 roots_d3_2 8 s ws hint
  | 1 => checkCutEntry dom_d9_8 roots_d9_8 8 s ws hint
  | 2 => checkCutEntry dom_d17_16 roots_d17_16 7 s ws hint
  | 3 => checkCutEntry dom_d3_0 roots_d3_0 6 s ws hint
  | 4 => checkCutEntry dom_d5_4 roots_d5_4 6 s ws hint
  | 5 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 6 => checkCutEntry dom_d21_4 roots_d21_4 5 s ws hint
  | 7 => checkCutEntry dom_d49_16 roots_d49_16 5 s ws hint
  | 8 => checkCutEntry dom_d65_0 roots_d65_0 6 s ws hint
  | 9 => checkCutEntry dom_d23_16 roots_d23_16 4 s ws hint
  | 10 => checkCutEntry dom_d35_2 roots_d35_2 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_2 _ hc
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
theorem Sd1_0_z3 : ∀ i, 0 ≤ i → i < 2 → Sd1_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 3) 2 0 = true)
theorem Sd1_0_z4_0 : span (Sd1_0_Z 4) 4 0 = true := by decide +kernel
theorem Sd1_0_z4_1 : span (Sd1_0_Z 4) 4 4 = true := by decide +kernel
theorem Sd1_0_z4_2 : span (Sd1_0_Z 4) 2 8 = true := by decide +kernel
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 10 → Sd1_0_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_0_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd1_0_z4_1 i (by omega) (by omega) else span_ok Sd1_0_z4_2 i (by omega) (by omega)))
theorem Sd1_0_z5_0 : span (Sd1_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_0_z5_1 : span (Sd1_0_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_0_z5_2 : span (Sd1_0_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_0_z5_3 : span (Sd1_0_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_0_z5_4 : span (Sd1_0_Z 5) 4 16 = true := by decide +kernel
theorem Sd1_0_z5_5 : span (Sd1_0_Z 5) 1 20 = true := by decide +kernel
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 21 → Sd1_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_0_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_0_z5_1 i (by omega) (by omega) else span_ok Sd1_0_z5_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok Sd1_0_z5_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok Sd1_0_z5_4 i (by omega) (by omega) else span_ok Sd1_0_z5_5 i (by omega) (by omega))))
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
theorem Sd1_0_z6_20 : span (Sd1_0_Z 6) 2 80 = true := by decide +kernel
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 82 → Sd1_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 40 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_0_z6_0 i (by omega) (by omega) else span_ok Sd1_0_z6_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_0_z6_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_0_z6_3 i (by omega) (by omega) else span_ok Sd1_0_z6_4 i (by omega) (by omega)))) else (if h2 : i < 28 then (if h3 : i < 24 then span_ok Sd1_0_z6_5 i (by omega) (by omega) else span_ok Sd1_0_z6_6 i (by omega) (by omega)) else (if h3 : i < 32 then span_ok Sd1_0_z6_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_0_z6_8 i (by omega) (by omega) else span_ok Sd1_0_z6_9 i (by omega) (by omega))))) else (if h1 : i < 60 then (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd1_0_z6_10 i (by omega) (by omega) else span_ok Sd1_0_z6_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd1_0_z6_12 i (by omega) (by omega) else (if h4 : i < 56 then span_ok Sd1_0_z6_13 i (by omega) (by omega) else span_ok Sd1_0_z6_14 i (by omega) (by omega)))) else (if h2 : i < 72 then (if h3 : i < 64 then span_ok Sd1_0_z6_15 i (by omega) (by omega) else (if h4 : i < 68 then span_ok Sd1_0_z6_16 i (by omega) (by omega) else span_ok Sd1_0_z6_17 i (by omega) (by omega))) else (if h3 : i < 76 then span_ok Sd1_0_z6_18 i (by omega) (by omega) else (if h4 : i < 80 then span_ok Sd1_0_z6_19 i (by omega) (by omega) else span_ok Sd1_0_z6_20 i (by omega) (by omega))))))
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
theorem Sd1_0_z7_20 : span (Sd1_0_Z 7) 1 80 = true := by decide +kernel
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 81 → Sd1_0_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 40 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_0_z7_0 i (by omega) (by omega) else span_ok Sd1_0_z7_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_0_z7_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_0_z7_3 i (by omega) (by omega) else span_ok Sd1_0_z7_4 i (by omega) (by omega)))) else (if h2 : i < 28 then (if h3 : i < 24 then span_ok Sd1_0_z7_5 i (by omega) (by omega) else span_ok Sd1_0_z7_6 i (by omega) (by omega)) else (if h3 : i < 32 then span_ok Sd1_0_z7_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_0_z7_8 i (by omega) (by omega) else span_ok Sd1_0_z7_9 i (by omega) (by omega))))) else (if h1 : i < 60 then (if h2 : i < 48 then (if h3 : i < 44 then span_ok Sd1_0_z7_10 i (by omega) (by omega) else span_ok Sd1_0_z7_11 i (by omega) (by omega)) else (if h3 : i < 52 then span_ok Sd1_0_z7_12 i (by omega) (by omega) else (if h4 : i < 56 then span_ok Sd1_0_z7_13 i (by omega) (by omega) else span_ok Sd1_0_z7_14 i (by omega) (by omega)))) else (if h2 : i < 72 then (if h3 : i < 64 then span_ok Sd1_0_z7_15 i (by omega) (by omega) else (if h4 : i < 68 then span_ok Sd1_0_z7_16 i (by omega) (by omega) else span_ok Sd1_0_z7_17 i (by omega) (by omega))) else (if h3 : i < 76 then span_ok Sd1_0_z7_18 i (by omega) (by omega) else (if h4 : i < 80 then span_ok Sd1_0_z7_19 i (by omega) (by omega) else span_ok Sd1_0_z7_20 i (by omega) (by omega))))))
theorem Sd1_0_z8_0 : span (Sd1_0_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_0_z8_1 : span (Sd1_0_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_0_z8_2 : span (Sd1_0_Z 8) 4 8 = true := by decide +kernel
theorem Sd1_0_z8_3 : span (Sd1_0_Z 8) 4 12 = true := by decide +kernel
theorem Sd1_0_z8_4 : span (Sd1_0_Z 8) 1 16 = true := by decide +kernel
theorem Sd1_0_z8 : ∀ i, 0 ≤ i → i < 17 → Sd1_0_Z 8 i = true := fun i _ hi =>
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 11 ≤ t :=
  lower_to_circuitN fn goalT 11 hTN (by unfold IsConst; decide +kernel) low_127

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_105735__k11_aux

theorem PEqualNP.Outside.V_meta_105735__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920912777349857556303970304000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920912777349857556303970304000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_105735__k11_aux.upper, PEqualNP.Outside.V_meta_105735__k11_aux.lower⟩
