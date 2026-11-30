import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112385__k11_aux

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

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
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
end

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
  [(((((((0xaaaaaaaaaaaaaaaa : Nat) <<< 64) + 0xaaaaaaaaaaaaaaaa) <<< 64) + 0xaaaaaaaaaaaaaaaa) <<< 64) + 0xaaaaaaaaaaaaaaaa),
   (((((((0xcccccccccccccccc : Nat) <<< 64) + 0xcccccccccccccccc) <<< 64) + 0xcccccccccccccccc) <<< 64) + 0xcccccccccccccccc),
   (((((((0xf0f0f0f0f0f0f0f0 : Nat) <<< 64) + 0xf0f0f0f0f0f0f0f0) <<< 64) + 0xf0f0f0f0f0f0f0f0) <<< 64) + 0xf0f0f0f0f0f0f0f0),
   (((((((0xff00ff00ff00ff00 : Nat) <<< 64) + 0xff00ff00ff00ff00) <<< 64) + 0xff00ff00ff00ff00) <<< 64) + 0xff00ff00ff00ff00),
   (((((((0xffff0000ffff0000 : Nat) <<< 64) + 0xffff0000ffff0000) <<< 64) + 0xffff0000ffff0000) <<< 64) + 0xffff0000ffff0000),
   (((((((0xffffffff00000000 : Nat) <<< 64) + 0xffffffff00000000) <<< 64) + 0xffffffff00000000) <<< 64) + 0xffffffff00000000),
   (((((((0xffffffffffffffff : Nat) <<< 64) + 0x0) <<< 64) + 0xffffffffffffffff) <<< 64) + 0x0),
   (((((((0xffffffffffffffff : Nat) <<< 64) + 0xffffffffffffffff) <<< 64) + 0x0) <<< 64) + 0x0)]





def dom_d4_00_21 : Nat := 0x5050505050505050
def goal_d4_00_21 : Nat := 0x5040400040000000
def roots_d4_00_21 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_11 : Nat := 0x4444444444444444
def goal_d4_00_11 : Nat := 0x4440440044000000
def roots_d4_00_11 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_31 : Nat := 0x5500550055005500
def goal_d4_00_31 : Nat := 0x5400440044000000
def roots_d4_00_31 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_41 : Nat := 0x5555000055550000
def goal_d4_00_41 : Nat := 0x5440000044000000
def roots_d4_00_41 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d4_00_51 : Nat := 0x5555555500000000
def goal_d4_00_51 : Nat := 0x5440440000000000
def roots_d4_00_51 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_d4_10_21 : Nat := 0x3030303030303030
def goal_d4_10_21 : Nat := 0x3020200000000000
def roots_d4_10_21 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_21_31 : Nat := 0xf000f000f000f000
def goal_d4_21_31 : Nat := 0xf000e000c0000000
def roots_d4_21_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_21_41 : Nat := 0xf0f00000f0f00000
def goal_d4_21_41 : Nat := 0xf0e00000c0000000
def roots_d4_21_41 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d4_21_51 : Nat := 0xf0f0f0f000000000
def goal_d4_21_51 : Nat := 0xf0e0e00000000000
def roots_d4_21_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_d4_10_41 : Nat := 0x3333000033330000
def goal_d4_10_41 : Nat := 0x3220000000000000
def roots_d4_10_41 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d4_41_51 : Nat := 0xffff000000000000
def goal_d4_41_51 : Nat := 0xfee0000000000000
def roots_d4_41_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_d4_01_21 : Nat := 0xa0a0a0a0a0a0a0a0
def goal_d4_01_21 : Nat := 0xa0a0a00080000000
def roots_d4_01_21 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_10_51 : Nat := 0x3333333300000000
def goal_d4_10_51 : Nat := 0x3220220000000000
def roots_d4_10_51 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_d5_00 : Nat := 0x5555555555555555
def goal_d5_00 : Nat := 0x5440440044000000
def roots_d5_00 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_21 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_d5_21 : Nat := 0xf0e0e000c0000000
def roots_d5_21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_41 : Nat := 0xffff0000ffff0000
def goal_d5_41 : Nat := 0xfee00000cc000000
def roots_d5_41 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d5_01 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_d5_01 : Nat := 0xaaa0aa0088000000
def roots_d5_01 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_10 : Nat := 0x3333333333333333
def goal_d5_10 : Nat := 0x3220220000000000
def roots_d5_10 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_31 : Nat := 0xff00ff00ff00ff00
def goal_d5_31 : Nat := 0xfe00ee00cc000000
def roots_d5_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_51 : Nat := 0xffffffff00000000
def goal_d5_51 : Nat := 0xfee0ee0000000000
def roots_d5_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_d5_20 : Nat := 0xf0f0f0f0f0f0f0f
def goal_d5_20 : Nat := 0xe000e000c000000
def roots_d5_20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfee0ee00cc000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_d4_00_21
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (22, 30), (22, 54), (28, 30), (28, 60), (38, 46), (38, 54), (44, 46), (44, 60), (52, 54), (52, 60)]
def r1sG : List Nat := [14, 14, 22, 22, 28, 28, 38, 38, 44, 44, 52, 52]
def r2sG : List Nat := [30, 46, 30, 54, 30, 60, 46, 54, 46, 60, 54, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_21.map (· &&& dom_d4_00_21)
def goalM : Nat := goal_d4_00_21 &&& dom_d4_00_21
def NN : Nat → Nat
  | 2 => 8
  | 3 => 28
  | 4 => 26
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x7b6d46c54030fade3d5463ef25b86e7a2056916713de33b3109114f60ac8cb97
  | 3, 0 => 0x69d42c8f62c348d44dc28302460cc4b63d5463ef39b870f52bbabcb82a6a946e290ef22e287ef8501caf02d01b171e3e18a9a4fe16b9cc241696f55c163261811412864213de33b310ec6318109114f60eabec830e01dd240c2c4fe509fab65a07c78bdc0748552e062c8bf600652db7
  | 4, 0 => 0x822dc15862c348d45fb006d24ccf6953460cc4b6355d3de33161bae42a17917a26969a0625ce913d23cf7f0522b1510e18bfea6515ff810c158af36e14f8041612f3ca2212b53d100eb8424a09fab65a097e040807fe7ddc0794f411070df4b804197d9d02edde17
  | 5, 0 => 0x62c348d44ccf69532a17917a18bfea6507fe7ddc
  | 6, 0 => 0x62c348d4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50405000504050005040500050005000504040405040404050400000504000005040000040400000501050105010501050005000505050505000500050005000500050005000000050005000400040005000500000000000500040005000400050004000500000005000000050000000404040404040505040404040404040404040404040400000404040404000400040404040000000004040400040404000404040004040000040404000400040004040000040400000404000000000000040004000400040001010101010101010101000001010000000505050005050500000505000005050000050500000000000001010000010100000000050505050
  | 0, 1 => 0x505050505000500050505050500000005050505040404040505050504040000050505050000000005050504050505040505050000000000050504040505040405050404000000000505040005050400050500000505000505050000050500000505000005040000050500000500000005050000040400000505000000000000050405040504050405040504000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2d48c3224d032654e32950932654a32260f32d70732260b3
  | 3, 0, 0 => 0xb6660c4b666104b6660f4b6660e402654e3b676104b585094be658d4b6660a4b5b6104a66510489549049a360d4b667474c6654e49185504b66611402260f3b66807402d7073b667c749a25d04b667904be660d4b625d04c226104b656104b6658d4
  | 4, 0, 0 => 0x2d998408500b6661042fb6660d500b66606400b6660e42d99840252db2661052d99840352da2661052d9a140752d89849052d99851052daa661052dae661052d99840552fb6361052d99a6105006100c042d998404500be660d42689855052d99849052d99840152d99961052eb6661052fb665905
  | 5, 0, 0 => 0xb66610400b6660642d99840352daa661052d9984905
  | 6, 0, 0 => 0xb666104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 24
  | 3 => 28
  | 4 => 36
  | 5 => 36
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33f000000000000033300000000000000ff000000000000003c000000000000000c0000000000000f33000000000000033f000000000000033300000000000003300000000000000303000000000000030000000000000000330000000000000030000000000000003000000000000000cf00000000000000cf00000000000000cc00000000000000c300000000000000c0000000000000000f000000000000000c0000000000000003000000000000000c000000000000000000000000000000030000000000000f300000000000000c300000000000000fcf00000000000003c300000000000003c00000000000000300000000000000003f
  | 0, 1 => 0xff30000000000000ff00000000000000fcf0000000000000fcc0000000000000fc00000000000000fff0000000000000f000000000000000cff0000000000000cc00000000000000c3f0000000000000c3c0000000000000c3c0000000000000c3c0000000000000c300000000000000c0c0000000000000c0000000000000003ff00000000000003c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fff0000000000000fff0000000000000ebd0000000000000ebd0000000000000b770000000000000b770000000000000b770000000000000b770000000000000b770000000000000b620000000000000b770000000000000b770000000000000a3500000000000005df00000000000005df00000000000005df00000000000005df00000000000005ca00000000000005df00000000000005df00000000000005df000000000000049d000000000000048800000000000001570000000000000a200000000000000a2000000000000005ca0000000000000142000000000000014200000000000000000000000000000015
  | 0, 1 => 0xfff0000000000000fff0000000000000fff0000000000000fff0000000000000fea0000000000000fff0000000000000fea0000000000000fff0000000000000fea0000000000000fff0000000000000ebd0000000000000ebd0000000000000ebd0000000000000ebd0000000000000ebd0000000000000ea80000000000000fff0000000000000fea
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 6 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 64, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 64 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 6 0 < 64 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_21 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_21 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_21 == dom_d4_00_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_21 goalM u ys) : RunD dom_d4_00_21 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 8 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 28 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 28 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 26 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d4_00_21 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_21 roots_d4_00_21 goal_d4_00_21 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_21 goal_d4_00_21 := by
    have h0 : isConstB dom_d4_00_21 goal_d4_00_21 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_21

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_21 : Lower dom_d4_00_21 roots_d4_00_21 goal_d4_00_21 7 := S_d4_00_21.noCircuit

namespace S_d4_00_11
def pairsG : List (Nat × Nat) := [(10, 26), (10, 42), (14, 30), (14, 46), (18, 26), (22, 30), (22, 54), (34, 42), (38, 46), (38, 54), (50, 54), (50, 58)]
def r1sG : List Nat := [10, 10, 14, 14, 18, 22, 22, 34, 38, 38, 50, 50]
def r2sG : List Nat := [26, 42, 30, 46, 26, 30, 54, 42, 46, 54, 54, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_11.map (· &&& dom_d4_00_11)
def goalM : Nat := goal_d4_00_11 &&& dom_d4_00_11
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdcebbb5f98c96499
  | 3, 0 => 0xccc0572b9c14a37749f25dfa31b96495
  | 4, 0 => 0xccc0572b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444444440000000044440000444400004440444044404440444044400000000044400000444000004400440044004400404040404040404040404040000000004040000040400000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x75338433
  | 3, 0, 0 => 0x87324876348731487304
  | 4, 0, 0 => 0x87324
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000c70000000000000036f00000000000003000000000000000060000000000000000f000000000000036c00000000000003000000000000000060
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfca0000000000000e750000000000000fff0000000000000fca0000000000000e7500000000000009bf000000000000076c00000000000007480000000000000664
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_11 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_11 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_11 == dom_d4_00_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_11 goalM u ys) : RunD dom_d4_00_11 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_11 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_11 roots_d4_00_11 goal_d4_00_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_11 goal_d4_00_11 := by
    have h0 : isConstB dom_d4_00_11 goal_d4_00_11 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_11

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_11 : Lower dom_d4_00_11 roots_d4_00_11 goal_d4_00_11 5 := S_d4_00_11.noCircuit

namespace S_d4_00_31
def pairsG : List (Nat × Nat) := [(10, 26), (10, 42), (14, 30), (14, 46), (24, 26), (28, 30), (28, 60), (40, 42), (44, 46), (44, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [10, 10, 14, 14, 24, 28, 28, 40, 44, 44, 56, 56]
def r2sG : List Nat := [26, 42, 30, 46, 26, 30, 60, 42, 46, 60, 58, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_31.map (· &&& dom_d4_00_31)
def goalM : Nat := goal_d4_00_31 &&& dom_d4_00_31
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x87316f07636c6593
  | 3, 0 => 0xf463a6baa766b70914ef72ff0fd361f9
  | 4, 0 => 0xa766b709
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055000000550000005400540054005400540054000000000054000000540000005000500050005000500050000000000050000000500000004400440044004400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x84037503
  | 3, 0, 0 => 0x87204873048710487604
  | 4, 0, 0 => 0x87304
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000c70000000000000036f00000000000003000000000000000060000000000000036c00000000000003000000000000000060000000000000000f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfca0000000000000e750000000000000fff0000000000000fca0000000000000e750000000000000b6c0000000000000b480000000000000a6400000000000005bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_31 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_31 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_31 == dom_d4_00_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_31 goalM u ys) : RunD dom_d4_00_31 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_31 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_31 roots_d4_00_31 goal_d4_00_31 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_31 goal_d4_00_31 := by
    have h0 : isConstB dom_d4_00_31 goal_d4_00_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_31

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_31 : Lower dom_d4_00_31 roots_d4_00_31 goal_d4_00_31 5 := S_d4_00_31.noCircuit

namespace S_d4_00_41
def pairsG : List (Nat × Nat) := [(18, 26), (22, 30), (22, 54), (24, 26), (28, 30), (28, 60), (50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [18, 22, 22, 24, 28, 28, 50, 50, 52, 52, 56, 56]
def r2sG : List Nat := [26, 30, 54, 26, 30, 60, 54, 58, 54, 60, 58, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_41.map (· &&& dom_d4_00_41)
def goalM : Nat := goal_d4_00_41 &&& dom_d4_00_41
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1d0b2693
  | 3, 0 => 0x78fac85335207c781d0b2693194f7b4f
  | 4, 0 => 0x194f7b4f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55550000000000005500000055000000505000005050000050500000000000004444000044440000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xc83
  | 3, 0, 0 => 0x68848c840c838d04
  | 4, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000c380000000000000336000000000000030000000000000000c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe40000000000000ebb0000000000000b760000000000000b6400000000000005df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_41 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_41 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_41 == dom_d4_00_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_41 goalM u ys) : RunD dom_d4_00_41 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_41 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_41 roots_d4_00_41 goal_d4_00_41 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_41 goal_d4_00_41 := by
    have h0 : isConstB dom_d4_00_41 goal_d4_00_41 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_41

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_41 : Lower dom_d4_00_41 roots_d4_00_41 goal_d4_00_41 5 := S_d4_00_41.noCircuit

namespace S_d4_00_51
def pairsG : List (Nat × Nat) := [(34, 42), (38, 46), (38, 54), (40, 42), (44, 46), (44, 60), (50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [34, 38, 38, 40, 44, 44, 50, 50, 52, 52, 56, 56]
def r2sG : List Nat := [42, 46, 54, 42, 46, 60, 54, 58, 54, 60, 58, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_51.map (· &&& dom_d4_00_51)
def goalM : Nat := goal_d4_00_51 &&& dom_d4_00_51
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc17fa373
  | 3, 0 => 0xd994f958c17fa373b789a6e71734f3eb
  | 4, 0 => 0xb789a6e7
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55550000000000005500550000000000505050500000000050500000000000004444444400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xc83
  | 3, 0, 0 => 0x8c840c838d046884
  | 4, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000c380000000000000336000000000000030000000000000000c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe40000000000000ebb0000000000000b760000000000000b6400000000000005df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_51 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_51 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_51 == dom_d4_00_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_51 goalM u ys) : RunD dom_d4_00_51 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_51 roots_d4_00_51 goal_d4_00_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_51 goal_d4_00_51 := by
    have h0 : isConstB dom_d4_00_51 goal_d4_00_51 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_51

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_51 : Lower dom_d4_00_51 roots_d4_00_51 goal_d4_00_51 5 := S_d4_00_51.noCircuit

namespace S_d4_10_21
def pairsG : List (Nat × Nat) := [(13, 45), (21, 53), (28, 60), (29, 61), (37, 45), (37, 53), (44, 45), (44, 60), (52, 53), (52, 60)]
def r1sG : List Nat := [13, 21, 28, 29, 37, 37, 44, 44, 52, 52]
def r2sG : List Nat := [45, 53, 60, 61, 45, 53, 45, 60, 53, 60]
def mpG : Nat := 0x3ff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_10_21.map (· &&& dom_d4_10_21)
def goalM : Nat := goal_d4_10_21 &&& dom_d4_10_21
def NN : Nat → Nat
  | 2 => 3
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x87c83640856b8b4750291aaa
  | 3, 0 => 0xdbb10c7dd95461843d4267b410f37d1a
  | 4, 0 => 0x3d4267b4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303000000000303000003030000030300000000000003000300030003000300030000000000020202020202020202020202000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x150311831113
  | 3, 0, 0 => 0xd514d194d594d584
  | 4, 0, 0 => 0xd594
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f0000000000000030e000000000000030000000000000000cd00000000000000c0000000000000003b0000000000000030
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff00000000000003ae00000000000003ae00000000000002dd00000000000002dd000000000000017b000000000000017b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_10_21 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_10_21 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_10_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_10_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_10_21 == dom_d4_10_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_10_21 goalM u ys) : RunD dom_d4_10_21 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_10_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_10_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_10_21 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_10_21 roots_d4_10_21 goal_d4_10_21 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_10_21 goal_d4_10_21 := by
    have h0 : isConstB dom_d4_10_21 goal_d4_10_21 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_10_21

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_10_21 : Lower dom_d4_10_21 roots_d4_10_21 goal_d4_10_21 5 := S_d4_10_21.noCircuit

namespace S_d4_21_31
def pairsG : List (Nat × Nat) := [(13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (28, 30), (28, 60), (29, 31), (29, 61), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [13, 14, 14, 15, 15, 28, 28, 29, 29, 44, 44, 44]
def r2sG : List Nat := [45, 30, 46, 31, 47, 30, 60, 31, 61, 45, 46, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_21_31.map (· &&& dom_d4_21_31)
def goalM : Nat := goal_d4_21_31 &&& dom_d4_21_31
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8788055d31f4c4a5
  | 3, 0 => 0xf68d6ab498bb08084cd83fd224652b5c
  | 4, 0 => 0x24652b5c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000a000f000a000f000a000f0000000f0000000f0000000e000e000e000e000e000e000c000c000c000c000c000c000a000a000a000a000a000a00000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x86238533
  | 3, 0, 0 => 0x85204875248542485214
  | 4, 0, 0 => 0x85214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0000000000000001f900000000000001e000000000000001e0000000000000019f000000000000001e000000000000001e00000000000001990000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf550000000000000bfb0000000000000bfb00000000000009ea00000000000007bf00000000000007bf00000000000004be00000000000003990000000000000311
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_21_31 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_21_31 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_21_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_21_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_21_31 == dom_d4_21_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_21_31 goalM u ys) : RunD dom_d4_21_31 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_21_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_21_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_21_31 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_21_31 roots_d4_21_31 goal_d4_21_31 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_21_31 goal_d4_21_31 := by
    have h0 : isConstB dom_d4_21_31 goal_d4_21_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_21_31

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_21_31 : Lower dom_d4_21_31 roots_d4_21_31 goal_d4_21_31 5 := S_d4_21_31.noCircuit

namespace S_d4_21_41
def pairsG : List (Nat × Nat) := [(21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (28, 30), (28, 60), (29, 31), (29, 61), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [21, 22, 22, 23, 23, 28, 28, 29, 29, 52, 52, 52]
def r2sG : List Nat := [53, 30, 54, 31, 55, 30, 60, 31, 61, 53, 54, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_21_41.map (· &&& dom_d4_21_41)
def goalM : Nat := goal_d4_21_41 &&& dom_d4_21_41
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xeb11266cc846597c
  | 3, 0 => 0xf6d4cddff5b45e86abd824f28d3340c9
  | 4, 0 => 0xf5b45e86
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0a00000f0a00000f0a00000f0000000f0000000f0000000e0e00000e0e00000e0e00000c0c00000c0c00000c0c00000a0a00000a0a00000a0a0000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x85338623
  | 3, 0, 0 => 0x85204852148752485424
  | 4, 0, 0 => 0x85214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0000000000000001f900000000000001e000000000000001e0000000000000019f000000000000001e000000000000001e00000000000001990000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf550000000000000bfb0000000000000bfb00000000000009ea00000000000007bf00000000000007bf00000000000004be00000000000003990000000000000311
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_21_41 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_21_41 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_21_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_21_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_21_41 == dom_d4_21_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_21_41 goalM u ys) : RunD dom_d4_21_41 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_21_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_21_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_21_41 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_21_41 roots_d4_21_41 goal_d4_21_41 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_21_41 goal_d4_21_41 := by
    have h0 : isConstB dom_d4_21_41 goal_d4_21_41 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_21_41

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_21_41 : Lower dom_d4_21_41 roots_d4_21_41 goal_d4_21_41 5 := S_d4_21_41.noCircuit

namespace S_d4_21_51
def pairsG : List (Nat × Nat) := [(37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (44, 45), (44, 46), (44, 60), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [37, 37, 38, 38, 39, 39, 44, 44, 44, 52, 52, 52]
def r2sG : List Nat := [45, 53, 46, 54, 47, 55, 45, 46, 60, 53, 54, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_21_51.map (· &&& dom_d4_21_51)
def goalM : Nat := goal_d4_21_51 &&& dom_d4_21_51
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5dbb1051
  | 3, 0 => 0xb34248875dbb10511282324b0295996a
  | 4, 0 => 0xb3424887
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f000f00000000000e0e0e0e000000000c0c0c0c000000000a0a0a0a000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x11a3
  | 3, 0, 0 => 0x8c8411a38d048d14
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0000000000000001c0000000000000003f000000000000003c0000000000000033
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf2a00000000000009d500000000000006ff00000000000004bc0000000000000273
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_21_51 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_21_51 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_21_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_21_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_21_51 == dom_d4_21_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_21_51 goalM u ys) : RunD dom_d4_21_51 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_21_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_21_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_21_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_21_51 roots_d4_21_51 goal_d4_21_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_21_51 goal_d4_21_51 := by
    have h0 : isConstB dom_d4_21_51 goal_d4_21_51 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_21_51

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_21_51 : Lower dom_d4_21_51 roots_d4_21_51 goal_d4_21_51 5 := S_d4_21_51.noCircuit

namespace S_d4_10_41
def pairsG : List (Nat × Nat) := [(21, 53), (25, 57), (28, 60), (29, 61), (49, 53), (49, 57), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [21, 25, 28, 29, 49, 49, 52, 52, 56, 56]
def r2sG : List Nat := [53, 57, 60, 61, 53, 57, 53, 60, 57, 60]
def mpG : Nat := 0x3ff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_10_41.map (· &&& dom_d4_10_41)
def goalM : Nat := goal_d4_10_41 &&& dom_d4_10_41
def NN : Nat → Nat
  | 2 => 3
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x992fa7145295de7c08a34e47
  | 3, 0 => 0xf3481706d94ca10b8f5a10d648c0483e
  | 4, 0 => 0xf3481706
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333000000000000330000003300000033000000000000003030000030300000303000000000000022220000222200002222000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x111311831503
  | 3, 0, 0 => 0xd594d194d514d584
  | 4, 0, 0 => 0xd594
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f0000000000000030e000000000000030000000000000000cd00000000000000c0000000000000003b0000000000000030
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff00000000000003ae00000000000003ae00000000000002dd00000000000002dd000000000000017b000000000000017b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_10_41 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_10_41 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_10_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_10_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_10_41 == dom_d4_10_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_10_41 goalM u ys) : RunD dom_d4_10_41 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_10_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_10_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_10_41 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_10_41 roots_d4_10_41 goal_d4_10_41 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_10_41 goal_d4_10_41 := by
    have h0 : isConstB dom_d4_10_41 goal_d4_10_41 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_10_41

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_10_41 : Lower dom_d4_10_41 roots_d4_10_41 goal_d4_10_41 5 := S_d4_10_41.noCircuit

namespace S_d4_41_51
def pairsG : List (Nat × Nat) := [(49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [49, 49, 50, 50, 51, 51, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [53, 57, 54, 58, 55, 59, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_41_51.map (· &&& dom_d4_41_51)
def goalM : Nat := goal_d4_41_51 &&& dom_d4_41_51
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3a04100c
  | 3, 0 => 0xde299167d975868c58e646d93a04100c
  | 4, 0 => 0xd975868c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f0f0000000000000eeee000000000000cccc000000000000aaaa000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x11a3
  | 3, 0, 0 => 0x8d048c848d1411a3
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0000000000000001c0000000000000003f000000000000003c0000000000000033
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf2a00000000000009d500000000000006ff00000000000004bc0000000000000273
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_41_51 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_41_51 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_41_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_41_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_41_51 == dom_d4_41_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_41_51 goalM u ys) : RunD dom_d4_41_51 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_41_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_41_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_41_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_41_51 roots_d4_41_51 goal_d4_41_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_41_51 goal_d4_41_51 := by
    have h0 : isConstB dom_d4_41_51 goal_d4_41_51 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_41_51

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_41_51 : Lower dom_d4_41_51 roots_d4_41_51 goal_d4_41_51 5 := S_d4_41_51.noCircuit

namespace S_d4_01_21
def pairsG : List (Nat × Nat) := [(13, 45), (15, 31), (15, 47), (21, 53), (23, 31), (23, 55), (29, 31), (29, 61), (37, 45), (37, 53), (39, 47), (39, 55)]
def r1sG : List Nat := [13, 15, 15, 21, 23, 23, 29, 29, 37, 37, 39, 39]
def r2sG : List Nat := [45, 31, 47, 53, 31, 55, 31, 61, 45, 53, 47, 55]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_01_21.map (· &&& dom_d4_01_21)
def goalM : Nat := goal_d4_01_21 &&& dom_d4_01_21
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe1451f7d82c97093
  | 3, 0 => 0xae8967674fffd3b13e49b156018ae7fd
  | 4, 0 => 0x3e49b156
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a080808080a0a0a0a000000000a0a00000a0a00000a0a0000080800000a000a000a000a000a000a00080008000808080808080808080800000808000008000800080008000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x75437633
  | 3, 0, 0 => 0x76404876447642476414
  | 4, 0, 0 => 0x76424
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf360000000000000f0000000000000000f8000000000000003000000000000000c700000000000000060000000000000c3600000000000000300000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fad0000000000000afa0000000000000afa00000000000005d700000000000005d70000000000000c7600000000000008720000000000000456
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_01_21 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_01_21 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_01_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_01_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_01_21 == dom_d4_01_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_01_21 goalM u ys) : RunD dom_d4_01_21 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_01_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_01_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_01_21 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_01_21 roots_d4_01_21 goal_d4_01_21 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_01_21 goal_d4_01_21 := by
    have h0 : isConstB dom_d4_01_21 goal_d4_01_21 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_01_21

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_01_21 : Lower dom_d4_01_21 roots_d4_01_21 goal_d4_01_21 5 := S_d4_01_21.noCircuit

namespace S_d4_10_51
def pairsG : List (Nat × Nat) := [(33, 41), (37, 45), (37, 53), (40, 41), (44, 45), (44, 60), (49, 53), (49, 57), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [33, 37, 37, 40, 44, 44, 49, 49, 52, 52, 56, 56]
def r2sG : List Nat := [41, 45, 53, 41, 45, 60, 53, 57, 53, 60, 57, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_10_51.map (· &&& dom_d4_10_51)
def goalM : Nat := goal_d4_10_51 &&& dom_d4_10_51
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x2ab9a17e
  | 3, 0 => 0x67512eb152538d212ab9a17e06e89545
  | 4, 0 => 0x67512eb1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33330000000000003300330000000000303030300000000030300000000000002222222200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xc83
  | 3, 0, 0 => 0x8d0468840c838c84
  | 4, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000c380000000000000336000000000000030000000000000000c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe40000000000000ebb0000000000000b760000000000000b6400000000000005df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_10_51 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_10_51 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_10_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_10_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_10_51 == dom_d4_10_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_10_51 goalM u ys) : RunD dom_d4_10_51 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_10_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_10_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_10_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_10_51 roots_d4_10_51 goal_d4_10_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_10_51 goal_d4_10_51 := by
    have h0 : isConstB dom_d4_10_51 goal_d4_10_51 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_10_51

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_10_51 : Lower dom_d4_10_51 roots_d4_10_51 goal_d4_10_51 5 := S_d4_10_51.noCircuit

namespace S_d5_00
def pairsG : List (Nat × Nat) := [(10, 26), (10, 42), (14, 30), (14, 46), (18, 26), (22, 30), (22, 54), (24, 26), (28, 30), (28, 60), (34, 42), (38, 46), (38, 54), (40, 42), (44, 46), (44, 60), (50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [10, 10, 14, 14, 18, 22, 22, 24, 28, 28, 34, 38, 38, 40, 44, 44, 50, 50, 52, 52, 56, 56]
def r2sG : List Nat := [26, 42, 30, 46, 26, 30, 54, 26, 30, 60, 42, 46, 54, 42, 46, 60, 54, 58, 54, 60, 58, 60]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_00.map (· &&& dom_d5_00)
def goalM : Nat := goal_d5_00 &&& dom_d5_00
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x35c580f
  | 5, 0 => 0x35c580f
  | 6, 0 => 0x35c580f
  | 7, 0 => 0x35c580f
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d4_00_21 roots_d4_00_21 7 s ws hint
  | 1 => checkCutEntry dom_d4_00_11 roots_d4_00_11 5 s ws hint
  | 2 => checkCutEntry dom_d4_00_31 roots_d4_00_31 5 s ws hint
  | 3 => checkCutEntry dom_d4_00_41 roots_d4_00_41 5 s ws hint
  | 4 => checkCutEntry dom_d4_00_51 roots_d4_00_51 5 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_00 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_00 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_51 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_00 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_00 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_00 == dom_d5_00) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_00 goalM u ys) : RunD dom_d5_00 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_00 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 0 → Z 7 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_00 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d5_00 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_00 roots_d5_00 goal_d5_00 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_00 goal_d5_00 := by
    have h0 : isConstB dom_d5_00 goal_d5_00 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_00

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_00 : Lower dom_d5_00 roots_d5_00 goal_d5_00 8 := S_d5_00.noCircuit

namespace S_d5_21
def pairsG : List (Nat × Nat) := [(13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (28, 30), (28, 60), (29, 31), (29, 61), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (44, 45), (44, 46), (44, 60), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [13, 14, 14, 15, 15, 21, 22, 22, 23, 23, 28, 28, 29, 29, 37, 37, 38, 38, 39, 39, 44, 44, 44, 52, 52, 52]
def r2sG : List Nat := [45, 30, 46, 31, 47, 53, 30, 54, 31, 55, 30, 60, 31, 61, 45, 53, 46, 54, 47, 55, 45, 46, 60, 53, 54, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_21.map (· &&& dom_d5_21)
def goalM : Nat := goal_d5_21 &&& dom_d5_21
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x16fa13bf
  | 5, 0 => 0x16fa13bf
  | 6, 0 => 0x16fa13bf
  | 7, 0 => 0x16fa13bf
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d4_00_21 roots_d4_00_21 7 s ws hint
  | 1 => checkCutEntry dom_d4_10_21 roots_d4_10_21 5 s ws hint
  | 2 => checkCutEntry dom_d4_21_31 roots_d4_21_31 5 s ws hint
  | 3 => checkCutEntry dom_d4_21_41 roots_d4_21_41 5 s ws hint
  | 4 => checkCutEntry dom_d4_21_51 roots_d4_21_51 5 s ws hint
  | 5 => checkCutEntry dom_d4_01_21 roots_d4_01_21 5 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_21 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_21 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_21_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_21_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_21_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_21 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_21 == dom_d5_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_21 goalM u ys) : RunD dom_d5_21 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 0 → Z 7 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d5_21 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_21 roots_d5_21 goal_d5_21 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_21 goal_d5_21 := by
    have h0 : isConstB dom_d5_21 goal_d5_21 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_21

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_21 : Lower dom_d5_21 roots_d5_21 goal_d5_21 8 := S_d5_21.noCircuit

namespace S_d5_41
def pairsG : List (Nat × Nat) := [(18, 26), (19, 27), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (25, 27), (25, 57), (28, 30), (28, 60), (29, 31), (29, 61), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [18, 19, 21, 22, 22, 23, 23, 24, 25, 25, 28, 28, 29, 29, 49, 49, 50, 50, 51, 51, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [26, 27, 53, 30, 54, 31, 55, 26, 27, 57, 30, 60, 31, 61, 53, 57, 54, 58, 55, 59, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_41.map (· &&& dom_d5_41)
def goalM : Nat := goal_d5_41 &&& dom_d5_41
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb841774d31d6813
  | 6, 0 => 0x3eb59e01
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa000000ff000000ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x568852c6886
  | 6, 0, 0 => 0x58d15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc0000000000003803f800000000000703c7c00000000000f007b00000000000cf36600000000007fc07f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffea540000000003cabfab0000000002757c7c00000000012f15fb00000000009cf3660000000000354054
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 32
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x3eb59e01
  | 5, 0 => 0xf2de3e66ed0a3a57ecec7e27e3f0d309e2db1f5ccf61a470c6ac6730be52acb7bb33ce0cb9ff2231aad931cba6ced00fa223f48b9ef090559cb44f668efe77fc8c0073787c69c0f46f0df2885d97d4ce5af5b48f4e8869064894d25a48595b33446de85d3eb59e013cfa5f7c28d0d3f6171682a61269446e034b911a02d802bf
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1000003000000000001000000000000000000000000000000000002000002000001000000000000000001000001000001000003000000000002000002000003000000000002000001000000000001000000000002000003000002000003
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 8 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d4_00_41 roots_d4_00_41 5 s ws hint
  | 1 => checkCutEntry dom_d4_21_41 roots_d4_21_41 5 s ws hint
  | 2 => checkCutEntry dom_d4_10_41 roots_d4_10_41 5 s ws hint
  | 3 => checkCutEntry dom_d4_41_51 roots_d4_41_51 5 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_41 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_41 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_21_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_41_51 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_41 == dom_d5_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_41 goalM u ys) : RunD dom_d5_41 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d5_41 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_41 roots_d5_41 goal_d5_41 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_41 goal_d5_41 := by
    have h0 : isConstB dom_d5_41 goal_d5_41 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_41

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_41 : Lower dom_d5_41 roots_d5_41 goal_d5_41 7 := S_d5_41.noCircuit

namespace S_d5_01
def pairsG : List (Nat × Nat) := [(9, 41), (11, 27), (11, 43), (13, 45), (15, 31), (15, 47), (19, 27), (21, 53), (23, 31), (23, 55), (25, 27), (25, 57), (29, 31), (29, 61), (33, 41), (35, 43), (37, 45), (37, 53), (39, 47), (39, 55), (49, 53), (49, 57), (51, 55), (51, 59)]
def r1sG : List Nat := [9, 11, 11, 13, 15, 15, 19, 21, 23, 23, 25, 25, 29, 29, 33, 35, 37, 37, 39, 39, 49, 49, 51, 51]
def r2sG : List Nat := [41, 27, 43, 45, 31, 47, 27, 53, 31, 55, 27, 57, 31, 61, 41, 43, 45, 53, 47, 55, 53, 57, 55, 59]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_01.map (· &&& dom_d5_01)
def goalM : Nat := goal_d5_01 &&& dom_d5_01
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x75385509
  | 5, 0 => 0x75385509
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d4_01_21 roots_d4_01_21 5 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_01 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_01 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_21 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_01 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_01 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_01 == dom_d5_01) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_01 goalM u ys) : RunD dom_d5_01 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_01 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_01 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_01 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_01 roots_d5_01 goal_d5_01 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_01 goal_d5_01 := by
    have h0 : isConstB dom_d5_01 goal_d5_01 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_01

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_01 : Lower dom_d5_01 roots_d5_01 goal_d5_01 6 := S_d5_01.noCircuit

namespace S_d5_10
def pairsG : List (Nat × Nat) := [(9, 41), (13, 45), (21, 53), (25, 57), (28, 60), (29, 61), (33, 41), (37, 45), (37, 53), (40, 41), (44, 45), (44, 60), (49, 53), (49, 57), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [9, 13, 21, 25, 28, 29, 33, 37, 37, 40, 44, 44, 49, 49, 52, 52, 56, 56]
def r2sG : List Nat := [41, 45, 53, 57, 60, 61, 41, 45, 53, 41, 45, 60, 53, 57, 53, 60, 57, 60]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_10.map (· &&& dom_d5_10)
def goalM : Nat := goal_d5_10 &&& dom_d5_10
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0xeb72542e
  | 5, 0 => 0xeb72542e
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d4_10_21 roots_d4_10_21 5 s ws hint
  | 1 => checkCutEntry dom_d4_10_41 roots_d4_10_41 5 s ws hint
  | 2 => checkCutEntry dom_d4_10_51 roots_d4_10_51 5 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_10 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_10 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_51 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_10 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_10 == dom_d5_10) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_10 goalM u ys) : RunD dom_d5_10 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_10 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_10 roots_d5_10 goal_d5_10 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_10 goal_d5_10 := by
    have h0 : isConstB dom_d5_10 goal_d5_10 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_10

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_10 : Lower dom_d5_10 roots_d5_10 goal_d5_10 6 := S_d5_10.noCircuit

namespace S_d5_31
def pairsG : List (Nat × Nat) := [(9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (24, 26), (25, 27), (25, 57), (28, 30), (28, 60), (29, 31), (29, 61), (40, 41), (40, 42), (44, 45), (44, 46), (44, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [9, 10, 10, 11, 11, 13, 14, 14, 15, 15, 24, 25, 25, 28, 28, 29, 29, 40, 40, 44, 44, 44, 56, 56, 56]
def r2sG : List Nat := [41, 26, 42, 27, 43, 45, 30, 46, 31, 47, 26, 27, 57, 30, 60, 31, 61, 41, 42, 45, 46, 60, 57, 58, 60]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_31.map (· &&& dom_d5_31)
def goalM : Nat := goal_d5_31 &&& dom_d5_31
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x2e634c68
  | 5, 0 => 0x2e634c68
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d4_00_31 roots_d4_00_31 5 s ws hint
  | 1 => checkCutEntry dom_d4_21_31 roots_d4_21_31 5 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_31 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_31 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_21_31 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_31 == dom_d5_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_31 goalM u ys) : RunD dom_d5_31 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_31 roots_d5_31 goal_d5_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_31 goal_d5_31 := by
    have h0 : isConstB dom_d5_31 goal_d5_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_31

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_31 : Lower dom_d5_31 roots_d5_31 goal_d5_31 6 := S_d5_31.noCircuit

namespace S_d5_51
def pairsG : List (Nat × Nat) := [(33, 41), (34, 42), (35, 43), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 41), (40, 42), (44, 45), (44, 46), (44, 60), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [33, 34, 35, 37, 37, 38, 38, 39, 39, 40, 40, 44, 44, 44, 49, 49, 50, 50, 51, 51, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [41, 42, 43, 45, 53, 46, 54, 47, 55, 41, 42, 45, 46, 60, 53, 57, 54, 58, 55, 59, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_51.map (· &&& dom_d5_51)
def goalM : Nat := goal_d5_51 &&& dom_d5_51
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x3c9b2768
  | 5, 0 => 0x3c9b2768
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d4_00_51 roots_d4_00_51 5 s ws hint
  | 1 => checkCutEntry dom_d4_21_51 roots_d4_21_51 5 s ws hint
  | 2 => checkCutEntry dom_d4_41_51 roots_d4_41_51 5 s ws hint
  | 3 => checkCutEntry dom_d4_10_51 roots_d4_10_51 5 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_51 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_51 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_21_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_41_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_51 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_51 == dom_d5_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_51 goalM u ys) : RunD dom_d5_51 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_51 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_51 roots_d5_51 goal_d5_51 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_51 goal_d5_51 := by
    have h0 : isConstB dom_d5_51 goal_d5_51 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_51

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_51 : Lower dom_d5_51 roots_d5_51 goal_d5_51 6 := S_d5_51.noCircuit

namespace S_d5_20
def pairsG : List (Nat × Nat) := [(9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (18, 26), (19, 27), (24, 26), (25, 27), (25, 57), (33, 41), (34, 42), (35, 43), (40, 41), (40, 42), (49, 57), (50, 58), (51, 59), (56, 57), (56, 58)]
def r1sG : List Nat := [9, 10, 10, 11, 11, 18, 19, 24, 25, 25, 33, 34, 35, 40, 40, 49, 50, 51, 56, 56]
def r2sG : List Nat := [41, 26, 42, 27, 43, 26, 27, 26, 27, 57, 41, 42, 43, 41, 42, 57, 58, 59, 57, 58]
def mpG : Nat := 0xfffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_20.map (· &&& dom_d5_20)
def goalM : Nat := goal_d5_20 &&& dom_d5_20
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa3624d80
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f00000f0f00000f000f000f000f000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0000000000000f83e000000000000c639f000000000003187e0000000000029759
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe1500000000000f83ea00000000000fffff00000000000b59fe000000000006b759
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_20 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_20 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_20 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_20 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_20 == dom_d5_20) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_20 goalM u ys) : RunD dom_d5_20 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_20 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_20 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d5_20 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_20 roots_d5_20 goal_d5_20 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_20 goal_d5_20 := by
    have h0 : isConstB dom_d5_20 goal_d5_20 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_20

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_20 : Lower dom_d5_20 roots_d5_20 goal_d5_20 5 := S_d5_20.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (18, 26), (19, 27), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (25, 27), (25, 57), (28, 30), (28, 60), (29, 31), (29, 61), (33, 41), (34, 42), (35, 43), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 41), (40, 42), (44, 45), (44, 46), (44, 60), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [9, 10, 10, 11, 11, 13, 14, 14, 15, 15, 18, 19, 21, 22, 22, 23, 23, 24, 25, 25, 28, 28, 29, 29, 33, 34, 35, 37, 37, 38, 38, 39, 39, 40, 40, 44, 44, 44, 49, 49, 50, 50, 51, 51, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [41, 26, 42, 27, 43, 45, 30, 46, 31, 47, 26, 27, 53, 30, 54, 31, 55, 26, 27, 57, 30, 60, 31, 61, 41, 42, 43, 45, 53, 46, 54, 47, 55, 41, 42, 45, 46, 60, 53, 57, 54, 58, 55, 59, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [57394591443253, 48546891707689, 61796848638524, 56140175387162, 57299548117564, 48443425364522, 57342850509366, 56139906947626, 42979992148534, 61796848576828, 57273879370294, 31985497814554, 57273643244085, 57342362720821, 57299413047868, 57363837557308]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 15
  | 5 => 63
  | 6 => 219
  | 7 => 151
  | 8 => 19
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xac4145875f11e210
  | 4, 0 => 0xf5f9bf6df22b2158a8ca5bf6a0b69cbb8d73531085f305197b25d7376ca4a50c561ff0c847599440421a56683c07ae9d2b698e5b1fc20cfe00f17de0
  | 5, 0 => 0xf5b8a660f53c5330f42a0410ec19b949ebccede0e10eeeb0dd1a1ecfd800a7abd642f3cac9569630bbe4aec6b6a92439b65d1ef2b2cfa604ad567979a70f0346a0bd61afa08a33789db569e39b0165288f611a618afe001089c69f5d8919033485d17df6843bf8a381a34ed6809abdd97cab59777a52a6ac7522084172864b956d0e4906694858ad62380df25b9f93445a89545b59caff5b561a2718524ab164514c97f44be80bc3477d83824753ca9044df64a540e635ff3fc613863dce9c993624aaa02b5fa54f2984e9572634438d258bbab122779d131aa7f19a16ec236b1498424513b1408b117f5f560e7202b30b94c413085f5ae802f06098
  | 6, 0 => 0x9bbf974a9af3c4e49a78a5f19944722c9936a6e198640730977d11579649242795e020bb95d1ceda95ae427b93c08b19921246c98ebdc07b8e1918238dd5052a8c6dd5a68c03be3c8aa377e28698f3ae86208dc484ac83f9832674298300d084829fc5087fb2424e7f27524f7f21dd3f7bef44d17b1d20f2791a8032770ad5d775c5d236753ab20c747e99656d150dfa6cbebef56b60bfd06a0d162e69f64c47696392906759117362c90b7c626ed91260b264f4603737845fa8b7375e4603d25d8918f85c9ac1555bb8c6ac5b12822d59ee3d02598fea52564d79735570af7f54251fc452ccb0b75269200752292a4151379d0a4dfafb214cf26a244c1e25e64b615f954890309348576ecb46cc387b46aa52f7440c341a42f030884237d04d4225808340afff453fb1b6343e9f00863e3ea1a73aaea9623a8d6add3a46eba6364dbd00358567c63351a5ed3336239a31c6219b2f5bd9f72ef9cff92d71a88b2cd68c5c2c7ec24d2959455128b1b8cc28462eef24520b7323ee7ac3201de4ad1ff54c1d1f38944f1f0eb7c81da4443f1cddb2b71be120131b7d4b8f1a2e5ee018cc8b3d183fb80e179ec46d1356af2f12e9fa7e12ae10e9113710f0110d57fe0f1ac1460ef0cbd80e7ce2760e6b8d560de71a920d3de24a0d17a3240b2f0dec0a2648e4091e747e07e0e30707d317bc067aa8af05b13e0a04bb7e5600c24fb0
  | 6, 1 => 0xfec7457ffd591065fbd3a24bfaa02f17f889e404f8731a9ef6a70071f659f76df5dc95a2f5b2dcb0f586c6e2f53cb121f1e366fcf1ae9469f13c35e3f02237ccefb20a67ee8ee9b7eaa523b3e9241f29e6ff9de5e6f36c34e66a63fae52af083e4d62415e343cfb6e2dafc98e29b2c2fe04f8be5df1db787dc46ee44db17bc37d9fd30abd9b19d2fd892bd22d800036bd6040205d4998e7cd414a010d39b5f72d3865b74d2e68c47d0ef3b5fd068bc0ccf2b4387ced56238ce44e8e8cd0c9b29cbf82398cbc017eecbaa7acbcb105497ca4bf96cca4bba42c8c2ba6dc82c5b2dc72eaa7fc699d181c43c7accc21052abc1692192c08cec0dbee1a990bde3917ebc4faa6eb878c6f0b858eac4b68934e2b557dc32b55209e8b54cf374b47f984ab2b4cd57b167fee4afc5bda0af537851ac7d18ceab3d1aa0aa87ee23a80aceb4a55c8c61a44d89a3a3fcc073a29aa015a2891630a243bc31a1ee16c89e91f5e59e7b32499d7d7e549d2fd587
  | 7, 0 => 0xdb2b843cdb1e8c11d9af4535d92a0020d8442a1dd7bf8c97d72cd2e0d5b6168fd575c247ce1944e2cde4ead6cd71f787cd71b85dcb525948ca89a869c8ae7a54c7592aa2c51edddbc4b54baec218795cc1ee6014c125af35c095f107be771157bcadaecebc69e762bc069423b90c46c9b7a59665b6bd56f2b63ff527b5ea2667b5db4b29b5131823b246c681b21aefaba5e3023ea3a72f3ba11ae63da0e844369dbec55a9caa4dc99c5ca4fc9ad1ebbb9aa5946398cc360e97f4d41194e2375d93e9baf9921b4bc391529ae4913f163e909427178f93d3c18f8cdcb38d01d49f8c0dda5089468bdf85c5c323854003d28273b2308235543579fd453e72b803e27295c9fa6f647e016f59b1d66b12d45a69894321693d012562fdff9a5f77d4b95d93350c5cb5e86d599a0666595a46d25925797f58299650574b1ddf5611a2005351ef3952f2614850ed6a8850646c7f4fc1804b4e538c5b4e113df34b829ffa4a6fd5ee48e7cc6147bd000847a3844c4364300941649fc23f8ab1d43a21984b3973bb1b376e355c3683504032985acb2d786d7f2b6c2d0a2a7075b329e2869229c6f21527bc70f82789280826207aa9237edae8231b4a3821ff46a6207e8d5e1fee6bfa1ec0cc521e2adf1b15d40f041216c9f31063e0650e5e5aa60c4472990af915d709cbc0b608f39018070db27c06ffe7310548d69803e84dcb01bf35eb
  | 7, 1 => 0xff3d727ffe1dcde6fb517c44f9ccfe8cf9614d46f7291f98f5096517f462fae0f46233fef399831ff0ab790df0690558f01c6e1cebb7bd31eb285412e850ee9ee786ec0de5483ba8e51e3e16e0814432dce62f1fdc9de982dc682683
  | 8, 0 => 0xf38f0373d8dc14aaca7f28bdc7db49c9c5145e2fc44bad50c11b2f89bbda7e43b839163eb56cc49c91481b385cc004815677ed5452e77e664aaf6f6f23a48b790a25e54c086ed4b308205f8d
  | 9, 0 => 0xc4412da4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000ccc0ccc0cc00cc00ccc0cc00ccc0cc00cc00cc00cc00cc00c0c0c0c000000000c0c00000c0c00000aaaaaaaaffffffffaaaaaaaaaaaaaaaa3333333333333333333333333300330033333333000000003333000033330000330033003300330011111111ffffffff11111111111111110f0fffffffffffff0f0fffff0f0fffff0f0fffff000000000f0f0f0fffffffff0f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0000ffff000000ffffff00ffffff00ff00ffffffffff00ff00ffff00ff0000ff00ff33ff33ff00ff00ff00ff00ff0000ffffffffffff0000ffff3333ffff0000ffff00ffffff0000ffff0000ffff00000000ffffffff
  | 0, 1 => 0xfaaaaaaafaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f000f000f0f0f0f0f000000000f0f0c0c0c0c0c0c0f0f00000fffffffff0f00000f0f00000f0f00000f0000000f0f00000c0c00000f0f0000000000000f000f00000000000f0000000f0000000eeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeee00ee00eeeeeeeeaaaaaaaaeeeeeeee00000000eeeeaaaaeeeeaaaaeeeeaaaa00000000eeee0000eeee0000eeaaeeaaeeaaeeaaeeaaeeaa00000000ee00ee00ee00ee00eaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaccffccffccffccffccccccccffffffffcccccccccccccccccccccccccc00cc00cccccccc00000000
  | 0, 2 => 0xffffffffff00ff00fffffffff0f00000ffffffffccccccccffffffff00ff00ffffffffff00000000ffffccccccccccccffff0000ffff0000ffff0000ff000000ffff0000cccc0000ffff000000000000fff0fff0ff00ff00fff0ff00fff0ff00fff0ff0000000000fff00000ff000000ffccffccffccffccffccffccccccccccffccffcc00000000ffccccccffccccccffcc0000ffcc0000ff00ff00ffffffffff00ff00ff00ff00ff00ff00cc00cc00ff00ff0000000000ff000000ff000000ff00000000000000fcfcfcfcccccccccfcfcccccfcfcccccfcfc0000cccc0000fcf0fcf0cc00cc00fcf0cc00fcf0cc00fcf00000cc000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x122030312a02d3
  | 4, 0, 0 => 0xb1221304ad29f124b12a12d4ad29aad494f9683492f96814acf9685491011184b125bad4ad29bad4950dd2d4b0f96864b52a030494d169f4b125f124
  | 5, 0, 0 => 0x5790f8c175005aad29ab0500589ce8e18500577c88c085005894e94225005190e91185005a94f98035005892f982d5005a92f98015005894b510d52c487cb53a26005aacf98055005694f982d5005874b51055004a74b5101500528edd1185005894e969c5005890f97a2500487c88c025005cb0f96855005790f98225005c94f96815005ab125bb05005894d16a2500589525f2d5005790d91185005aad29bb0500587c88c075005a950dd305004a6ec0f805005ab0f98065005ab125f115
  | 5, 0, 1 => 0x5cb129bad5005a94dd69f5005aad29f115005a94d181f5005a9501118500488ed11185005a6ec0f855005a94c0f8f5005894e96975005594f969f5005894e9112500589f29f2d50058910911850058ad29f2d5005790dd11852d477ca93a2600589515d2d5005cb129f125005890f969c50059b129f2d5005892f96a25005890e981c5005a94dcf9150000b125f2d4005894f16a252d4a6ec139f6005894e969f5005694f96a25005890e8f1850000ad29f2d4005ab12a1305
  | 6, 0, 0 => 0x2d4a7cb51016002d589460b8f6002c4a90e98226002d5894c110d6002d5894f969c616ac477cc13a27002f5890f8c176002d4a7c88c036002c5790f9118616ac487cc13a27002c4a7ca51006002d5894f58226002d587c88c856002d497c88c016002d5874c11056002c4a74c16a26002d589510d186002d4a7c88c816002c5294dd1186002c4a6e88c806002d538edd1186002d4a74c11016002d587888c056002f587c88c086002d5894e981c6002d4a7888c016002d567c88c056002d3e60882816002c4a6ec11006002ed894d11186002d587cc0e056002d4a7cc0e016
  | 6, 0, 1 => 0x2c487488e186002d587cc0f856002d589cf8e186002d5894e5118600005aad29f30500005894e96a25002c488ee91186002c3e44642806002d5894f95a26002d5894e93226002c4a74c11006002d5894dce98600253e44640806002d5894f94226002d589514d986002c3e6088280600253e60880806002d5895091186002d5894d0c176002c4a7cc0e006002c4a90f96a26002d4a6ec15226002e5894f96a26002d5694d51186002d5994f8f986002d5794dd1186002d5894e96a2600005cb129f2d5002d4a7c84c016002d586e60b856002d587cb51056002d5894f98146
  | 6, 0, 2 => 0x16ac4a7ca93a27002c5490e91186002d4a88dcf986002d589515d306002d589488c0a6002c4a90e8c176002d5890f981c6002d589460b8d6002d5894dd8176002d59b129f306002d5894fdba26002d4c94dd1186002d5894f969f6002d4a8ed11186002d5894f4c176002d5894dd7226002d587460b856002d58a0dce186002d5892f98226002c4a7488c08616a5477cc15227002d4a7460b816002f5890dd118600005ab125f305002d3e305c2816002c4a6e60b806002c4a7cb51006002d5894f18226002d476e88c056002d5894e981f6002d5694f98226002d4a8e88c0f6
  | 6, 0, 3 => 0x2d58a6c91186002d5894f91126002e5894dd0186002d5694f8c176002d4a7cc0b816002d4a447cc0f6002d5894e97226002d4a8edd8226002d589488c0c6002d58a0e8e186002d5594f981f6002d5794d91186002d587cb91056002d589488c0b6002d4a7cb91016002d5844607856002d507c70c016002c4a7460b806002ac88ef91186002c3e305c2806002f487c88c016002d5894dd1116002d589488c0e6002d589f29f30600253e305c08060025476e88c006002d58ad29f30616ac4a6ec13a27002d5894e11186002c4a7cc51006002dd87488c056002c4a7cc0f806
  | 6, 0, 4 => 0x2e5ab129bb06002c3744602806002c4a7cb91006002c507c70c006002d5894e91116002c4a44607806002d587c88885616ac4a74c13a27002d488edd1186002d5894dd4a26002d5894f96976002d5894f97a26002d4a7c888816002d4a6e88c096002d5894f8e116002c4a90d11186002d589ef8e186002d4a6888f986002c4a7088c006002d4a7c88c026002d5892f8c176002d5794f98226002d5894f8c976002d5894e96226002d5894e98176002e5ab129f116002d587688c056002d586888c056002d587cb11056002d5894f0c176002d37447cc056002d587cc0b856
  | 6, 0, 5 => 0x2d4a8edcc17600005790f91185002d5894dd119600005a94dd81f5002d5894f8c166002c487488c056002d5194e91186002d5844606856002d586ec110560025487488c016002d4a44606816002d5694dd1186002c4a7c64b806002d5894f98136002d5894c110f6002d5894dd81c6002c4a6888c006002f5890f98226002d4a86e91186002e587c80c056002c4a7cb11006002537447cc006002d5894dd2a26002c4a7cc0b80616ac4a7cb53a27002d4a7a88c016002e4a7c80c016002d587c88c066002d3a44602816002d5895051186002d58a8cd1186002c5594f96a26
  | 6, 0, 6 => 0x1625487cc16a27002c4e94e91186002d5894e8f186002c3a44602806002d5894d91186002d5894dd098600253a44600806002d587cc12056002e5ab0f98056002e5894f982d6002d5894f98246002d5894f8f916002e5a94f98016002d5794f8c176001f2230140806002d5894dd6a2616ac4a7cc139f7002d5894e94a26002d5894d51186002d587ca51056002d5894d18226002c4a7c888806002c4a9088c0d6002d4a7ca51016002d589488c106002d589525f306002d5892dd1186
  | 7, 0, 0 => 0x2c4a7cc1100616253e447cc00716ac4a6ec9118716ac4a74d1118716ac4a8ae91187002d5894f9098616ac487c88e18716ac5094e9118716ac4a6e88c17716acd894f9118716ac5594d1118716ac4a7c60b937002d5894dcc176002d5894f96a2616ac488ef9118716a84a7c88c01716ac4a6e88c05716ac4a7cc1100716ac4a7c88c097002d5892f91186002d5894f91196002d5894e9822616ac4a7488f987002d5894f11186002d587cc1105616aaca8ef9118716ac3e447cc057002d5694f91186002d4a7cc1101617ad4a7c88c017002d5894f981c616ac4a8ef98227
  | 7, 0, 1 => 0x16ac4a8cf9118716ac4a88dd118716ac4a7488d98716ac4a7c60b80716ac5094f9822716ac4a7488c0d716ac4a7488c177002d5794f9118616ac3e4460b857002d5894e8c17616a53e4460b817162aca90f9118716ac4a7488c05716ed587c88c057002d587c60b85616aaca7c88f987002d4a7c60b81616284a7c88c00716ac5594e91187002d4a8edd118616a53e4460281717ad5894f9822716ac4a8ef8c17716ac557c88c05716ac4a90f8c17716ac4a7c88c157002d5894f981f6172d5894f8c17716ac4f94f91187002c4a7c88c80616ac5694f9118716ac4a7c88c087
  | 7, 0, 2 => 0x16ac5094f8c17716a5487c88c017172d4a7c88c01716ac4a7cc13a2716ac4a6e88c00716ac4a92f91187002d5894d1118616ac4a7c88c047002d5894f96226002d4a6e88f986002d5894f9817616ac4a7cc1522717ad5894f8c17716ac4a7cc1105716ac5794f9118716ac4a6e89018716ac4a7c88c137002d586e88c05616ac4a6e88e187002d5894f9722616ac5594f98227002d58a0f8e18616ac4a6e88d187002d589488c0f616253e4460b807002f5890f91186002c4a7c60b80616ac4a90dd1187172d5894dd118716253e44602807162aca7c88c00716ac4a7c60b947
  | 7, 0, 3 => 0x176d5894dd118716ac4a7c60b95716ac3e44602807002c4a90e911861625ca7c88c007002d589488c0d6002d5894dd822616a53e4460080717ad5894dd118716ac4a7489018716ac4c94f91187002d5894f51186002e5894f90186002d587488c05616ac4a7488e18716ac3e4480c057002d4a7488c01616ac3e4470c05716a53e4480c01716ac4a8ee91187002d3e4460281616a53e4470c017002c4a6e88c00616ac4a90e9118716ac477c88c05716ac4a7c8d118716ac4a74cd118716ac487c88c057002d5894f9111616ac3e4888c057172d587c88c05716ac4a7c911187
  | 7, 0, 4 => 0x16ac4d94f9118716ac4a90f98227172d5894f98227002c4a7488c00616ac4a6ed1118716253e4480c007002e5ab129f30616ac5494e91187002c3e4460280616253e4470c00716ac5094dd118700253e4460080616ac4a7cc16a2716253e4688c0071625477c88c007002d5894f94a261625487c88c00716ac4a6e88c0f716ac4a7c60b85716ac4a7c88c14716ac5594f8c17716ac5394dd118716ac4e94f91187
  | 8, 0, 0 => 0x2c4a7c88c00616ac4a7c88c007002d5894e9118616ac4a7c890187002d587c88c05616ac4a7c88e187002d4a7c88c01616ac4a8ef9118716ac4a90f91187172d5894f91187002d5894dd118616ac4a7c88c177002d5894f8c17616ac4a7c88c05716ac5594f9118716ac5094f91187002d5894f9822617ad5894f9118716ac4a7c88f987
  | 9, 0, 0 => 0x2d5894f91186
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 32
  | 5 => 48
  | 6 => 56
  | 7 => 56
  | 8 => 56
  | 9 => 48
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000001ec0000000001e00003de000000000001e3de00000000000003de00000001e0000000000000000001e00000000cc19dffffff00000cc19dcd9b390003f0fe19fe10210003f0fe19fe00210003f0fe190000000003f0c000fe10000003803e00fe00210003f03e00ffffff0003f03e0032000000038fffffffffff00038fffff0e0fff00038fffff00000000038fc607ffffff00038fc607fe1c3f00038fc6070ffc1f00038fc000fffc0000007fffff01ffff00007fc1ffffffff00007fc1fffe03ff00007fc1fffffc2100007fc1ff01fc000000003fffffffff0000003ffffe13ff0000003fff01ffff0000003fff0003ff0000000000ffffff
  | 0, 1 => 0xcc19dfd9b3900007039f8f1f3e000007039f8f003e000007039f801e3c000007039f801f00000007039f800000000007001e001e3c00000700000ffffff0000700000f1f0000000700000f00000000070000001e000000070000000000000000038000000000000000000f0000000000fc1ffffffff00000fc1ffcdffff00000fc1ffcc03ff00000fc1ffcd9b3900000fc1ff00000000000fc19dcdff3900000fc19d00000000000fc000cdfc0000000cc19dcd9bff00000cc19d0000000000000000cc03ff00000cc1fdcd9b3900000cc19dcdfb3900007fc1ff01ffde00000f01e6ffffff00000f01e601efde00000f01e60003de00000f01e6000000
  | 0, 2 => 0x3fffffffe03ff0003fffffff1f0000003ffffff01efde0003ffffff01fc000003ffffff0000000003ffc1e601efde0003ffc000fffc000003ffc000fe00000003ffc00001ec000003ffc0000000000003f03ff8fe03ff0003f03e00fff3ff0003f03e000000000003f00000fe000000038f3fe6ffefff00038f3fe601efde00038f3fe600000000038f01e6ffefde00038f0000ffec000003803e00ffffff0003803e00fe03ff0003803e000003de0003803e000000000003800000fe0000000380000000000000007f39fe01efde00007f01e6f1ffde00007f000001ec0000007039f80003de0000700000f1f3de0000700000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x12f014057ed4a00012f15e657efde00012f15e657efde00010a14a656afde00002511e0014280000025014051e14000009ccb9ddfbf7b00009ccb9dcd9b390002d0ea19a810210002d0ea19a810210002d0ea19a810210002d0e010a810000002c0aa09a80021000240200076ad4a000240200020000000018a9eaf5eafff00018a9eaf0e0ebf00018a9eaf0802b500018a86075ead5f00018a86070e0c1f00018a86070e0c1f00018a80005ead4a0000355fff0152b5000035415057fd4a000035415057fd4a000035415001500000003541500150000000001eaf56afff0000001eaf0002b50000001eaf0002b50000001eaf0002b5000000000056ad4a
  | 0, 1 => 0x2dceb9dfdbb7900027579f8f1f3e000027579f8f1f3e000027579f8f1f3e000027579f8a152a000027579f8a152a000027571f0f1f3c00002756150f7fd4a0002756150f1f1400002756150f1f1400002756150f1f1400002756150a1500000024038a8a002a00002402000f0a1400001bfdfffdfffff0001bfdfffdfffff0001bfdfffdfffff0001bfdfffcddbbd0001bfdfff8952b50001bfcbdddfff7b0001bfcbdd8952310001bfc150dffd4a00019edfbfdfbfff00019edfbf8912b500018a9eafdeafff0000bddbfdcddbb90000bdcbddddfb7900013f55f657ffde00012f15e657efde00012f15e657efde00012f15e657efde00012f15e6014294
  | 0, 2 => 0x3ffffffffffff0003fffffff9f3f50003ffffffffffff0003ffffffa952b50003ffffffa952b50003fff5f6ffffde0003ffe150fffd4a0003ffe150fffd4a0003ffe150fffd4a0003ffe150a950000003ffffffffffff0003ffffffffffff0003ffffffa952b50003ffe150fffd4a0003efbfefffefff0003efbfefffefff0003efbfefa942b50003efb5e6ffefde0003efa140ffed4a0003cabeaffeafff0003cabeaffeafff0003cabeaffeafff0003cabeafa802b50003caa000fead4a0003caa000a8000000037f7dfef7fffe00037f75f6f7ffde00037f6150f7fd4a00037f7dfef7fffe00037f75f6f7ffde00037f6150f7fd4a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 7 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 128, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 128 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 7 0 < 128 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 5 => 29
  | 6 => 89
  | 7 => 193
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 5, 0 => 0xf5f9eaacec8d25aedf2b1459d9e69414d1a0d25dcc48c5e3ba71f796aa2f36d29777ccff84be854e84716ee67a449a2c75f828c670b4fdc16e66146b6b7e3da4676b081063601f365f9fb7e35f0104fd5cfdaf745baeaa984ce84e103e5b2d5a38f062cc34f734262eefb3e52247990005241fd5
  | 6, 0 => 0xfe4e0df6fb476030f2eef59aedb80e20ed3a3fa2e89a1c82e4a0eddce28f0571e14be1ebde8dcf17d7430c58d406d4c5cefad237ccaa2cd4cb7430dec8b0fe2ec6780acebd6ff2ecbad76328b81ec7b6b28386acb056d7beab79559ba9824826a828b885a440814fa42f89dfa3151537a117c5f39df4e8229c9808aa9a98c73f9a49f39999fc52c198dde9dd966cb648902e66758ef54da88c89e04889dbd68482a8ca2f8129feec7c2296097b30a699771191ec7686e31d7627e57f6c11e8566bb56e826ac5b2ee67172a4e637a05926094f6315f441d005e0f3b045e0dbbf9571bbfae56c30d2f54e847a950c91b314c96dd8c4c3b566d49dc5615469c4677449701ed3d9743123d0caa0c398c47aa387dcbee37d5e9ef37851b7b321a50ed2ee10d792e2122472b58b1482948c93924573ae6231b4a3822c209eb2058dccd1e13bb111d610ef91ced809e1714c1c614c3ed9c11b186120dfeca0307296b30070d6266
  | 7, 0 => 0xabe3e677ab57cc7fa929b16ba90d54d6a3934d199e06a6bd9ba359da9ab28b2a9a2f53e599bee53499900387982c71a19783ec0e97804ca19547c09c94541aa692158213914e91f690ed8e6c905aec008eef222f8e1c536d8bceee918b735fde8b04ba07898e321888dba227876fc4e48654d4f7853a3a22850c7801839559a480335bd97f464ab77dadbc587d7982d87c25d1537b63512d7b005ff977ae5aa372f7503f708028d1703da9186fef33f26ddc49dd6dca514a6c78b7f76b155e436a5c3f946a4cad6469b1cc5d697c62ac68e91b7e671c2f9d6716da7f65b89db764697995626c4c5561e2d73e61db7e57617b7da56087d7af6077ec7160747ceb5f91de6f5e5fea2e5e493f1c5e3a16525cd6846c5c7b4e455b5dd7d85a65019a5a0a32ca58f51fa058b170fc57336f715691d2bd566bd2f45298a41750cd8f4f4bd56a7c4bab45224b01e0384a9a4c4e49e775894933b55f45632df5453a86b940aae90f3f7ce6893e866f363cbb5ba43a70e3fb3a02ccef389c353b37491b4c34a30695324dfd222faa1e2e2f8c11b02e04a48b2ce332942c5a5fb22c1a81b5291e0d5f28ea03ee28e604b027e9c73e2698bea325b7a9cb24bf9b8723a952a823791138236beb1620ac6fc32007eaa31d5ac5381d3b99011a80575218177618168728ac107f7d470c8dd7b70a0c34e3092df04504f4c9d502c10495015d72af
  | 7, 1 => 0xffd629faff89ff47fc78ed68fb155b82faa3681bfa6b5f6cf916ef9df8e87e7af88da247f79c950df784ec94f6aa3975f4f145d2f234672ef231ca7ff1d80c10f0f8172cf0b06f83f069539cef4cdd9def079b62ee389bd9ee1edbf3ebc890bfeb737031ea58aec5e99cd0d4e7f561e2e30b40c4e27a4414dd389fe8dba3e5f4db9d8555da974484d9d271c3d6a35dc9d5e03a20cf37d219ced96c44cca327cfc9ffc460c9a58b8dc8810bfec841f9a7c48ed8e6c3c265e0c37de012c2cebfeac0902757be658788be46c1b9bc1a6d19bab652cbba1c5952b96a695eb5c8990ab3ff9ed0b27e43d4b006702aaec3537aaebe545dae215fa1ad22e011ad0c42e1acbdcdbb
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 5, 0 => 0x1081061081060411060c41040411060c41040c41040411060411060411060411060411060411060411060411060411060121000c41040411060411060c410404110604110610410000a10000e1000411061081060c4100
  | 6, 0 => 0xc41000411060c410010810204110100a10100e1010c410404110201210100e10204110200610200a10010810600e10000610201210204110200210000e10100a10004110601210000a10101210200e10100610200e1021081021041000411020c41040c41040c41000c41040c410000e10201210200e1010411021081020411061081020411010411060c410401210210810604110201210210810201210000210000e1020021000c410004110210810204110610810210810600210004110604110200e10204110600610100a10204110610410000a1000c410400e10004110610110004110610010000e1000061021001000c410410810601210104110200e102041106006102012101
  | 7, 0 => 0x610100a10100e10100e10210410004110204110110410000e10010410001210001210110510110410000a10000a10000a10000e10000210000e10001210000e1000061020811000801000411020c81000121020061011081000121010021000c41001041000411010121011011000c41000021000121000121021041001091000c010010010004110110410100a1000c410008010000a1010c810108410100e10001210100e1011081010411010121010c81000c41000c41000c810100a1000411011081020c410010810010810100e10001210000a10010510100e10210910101210100a10100e10000e1010c410001210100210000610100210010810200a10000210000e10001210004110200610100610100610204110100a1010c410000e10110410010010000210001210000a10010c10108010001210100e1000121020c41010c410000210000e1010c810000210001210101210010810000a10110110000a10101210000e10110810100e102041101085101104100002100006101
  | 7, 1 => 0x10810200a10000210000610100a10100e1020c410000a10000a10010410000a10100e10100a10104110100a10000210000e10110c10004110110c10110410000e10004110200210010410000610200a1000061011081020121000061010c81010121010021000121010121010061020121020c01000121000061010811000121000851010021000121000021000121000121000c410000210000a10100a10000610110410010810100a10010c10000e1000411010061010c010000a1011091010c4101
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 10 0 (CN1 s)
def CN2 : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 16
  | 6 => 100
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 3, 0 => 0x77c71b8e
  | 4, 0 => 0xd9a85d66b109a042891903347a52a6ac4d4161c03eb9250e35968b272db67162215ba4c01ef014da
  | 5, 0 => 0xfa0e1dadf59cf8b4eb47c125dc46ee44cd4f26fab8b7738484ecfa135570af7f481e604a46aa52f7440c341a3f04a4f33031e9162cbe92740b10d159090b5da8
  | 6, 0 => 0xfd4c1df3fbe88c0df9ea2028f952ef4df7ef5d67f762a826f6656c93f4d0a904f2cbb5e1f1156044ed949788ec5a6e36e6020df0de112949dc8d1bbbd7768e54d69944c6d37d5faed0099b38cf4bad8fcdc6bf33c9bbdb2bc97fdafcc7b8b866c746a91ec484bcd2c451109dc057e1f7bf19f244bb20c39eba717d32b83340e4b6b43821af968405abab20aaab9d555faa4e313da885bbf9a62b2404a11ae63d9d1c15609a63341299a6d34598ffa22c966a056c95067386933b016f9084cda68ecd33bf8cee5ccc8b4daf4d8a473cbe7f2b00347dc08cab7da2e369741346fe73b05ae5720f268b7153595c6edc86e16d5a2ab668da1d7967ef6028678667b96696f11b668bce4263635a80619bd2f15c4304935c3108635837d9bd471be6514535b5a142ab4ddd425c338841c8ae5740fa132a40f8d4853f8e60fc381c4bd735dc846c3594d3d53540cbec35408cc2343141ef33212dad3302d4b32f27ff072de3fa0d2bc6c3372a63315129bd34792864c56c21889d9c1d6590631c88157108e9baa20479222e041542e702b6e881
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 3, 0 => 0x54180434c4400
  | 4, 0 => 0x18043504300001804250830000188405003000018c4050030000180434c4300000004204120600000420412065418841441401001804350c3005418c41441401
  | 5, 0 => 0x188414413010018c514123000018c4144130100000310c02000015041441301000005010d2000018c4250830100000521012000018c425083000000053101200000004110020000000411002000000050109200000004210020000000420412060019020480300
  | 6, 0 => 0x420412010000021041201000004210420000000540c42000000054081200000000480a2000000041441201000000480a201000000480e200000000480e2010000050109200000003100220000000411002000000050484201000003100220000000038412010000042104200000000590420000000521012000000051101200000000480e20100000415042010000002904200000005310120000000039042000000004806201000000380a200000003104120100000048c4200000000380a20100000310c020000000049042000000005841201000000480a200000000480e20000000540c4200000000380a20100000310c020000000504c420100000420c820100000018412010000042104200000000590420000000028c420000000505042010000020480200000005110920000000405002000000021484201000000290420000000058c42000000003904200000004250820100000048022000000004806201000000380a20000000048c4200000003204120100000320c4200000000484120100000540c420000000310c020000000531092010000041002200
  | 6, 1 => 0x2802200000000280620100000028c420000000038022000000003806201000002048020000000320c420000000058c42000000004802200000004250820000000048022000000031041201000005041220100000048412010000052101200000000480a2010000003806201000000480e201000005110920100000540412010000053101200000004100220000000310022000000054041201000005310920000000410022000000002802200000000380220000000028022000000003802200000005210520100000320c42000000050412201000000284120100000531052010000003841201
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 9 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_00 roots_d5_00 8 s ws hint
  | 1 => checkCutEntry dom_d5_21 roots_d5_21 8 s ws hint
  | 2 => checkCutEntry dom_d5_41 roots_d5_41 7 s ws hint
  | 3 => checkCutEntry dom_d5_01 roots_d5_01 6 s ws hint
  | 4 => checkCutEntry dom_d5_10 roots_d5_10 6 s ws hint
  | 5 => checkCutEntry dom_d5_31 roots_d5_31 6 s ws hint
  | 6 => checkCutEntry dom_d5_51 roots_d5_51 6 s ws hint
  | 7 => checkCutEntry dom_d5_20 roots_d5_20 5 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  checkCutEntry dom_d5_10 roots_d5_10 6 s ws 0 ||
  checkCutEntry dom_d5_51 roots_d5_51 6 s ws 0 ||
  checkCutEntry dom_d5_41 roots_d5_41 7 s ws 0 ||
  checkCutEntry dom_d5_00 roots_d5_00 8 s ws 0 ||
  checkCutEntry dom_d5_31 roots_d5_31 6 s ws 0 ||
  checkCutEntry dom_d5_21 roots_d5_21 8 s ws 0 ||
  checkCutEntry dom_d5_01 roots_d5_01 6 s ws 0
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 52 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold autoCut0 at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_01 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_21 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_31 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_00 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_41 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_51 _ hk
  exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_10 _ h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_63 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_00 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_01 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_20 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 63 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 63 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 219 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 27 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 219 → Z 6 i = true := (range_split (range_split z6_0 z6_64) (range_split z6_128 z6_192))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 151 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 23 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 151 → Z 7 i = true := (range_split z7_0 (range_split z7_64 z7_128))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 19 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def dom_7 : Nat := (1 <<< 128) - 1
def goal_7 : Nat := (((0xfef0e0e0ee000000 : Nat) <<< 64) + (0xcc00000000000000 : Nat))
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_7_x31 : Nat := (((0xff00ff00ff00ff00 : Nat) <<< 64) + (0xff00ff00ff00ff00 : Nat))
def goal_7_x31 : Nat := (((0xfe00e000ee000000 : Nat) <<< 64) + (0xcc00000000000000 : Nat))
def roots_7_x31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def ms7to6 : List (Nat × Nat) := [
  ((((0xff00ff00ff00ff : Nat) <<< 192) + ((0xff00ff00ff00ff : Nat) <<< 128) + ((0xff00ff00ff00ff : Nat) <<< 64) + (0xff00ff00ff00ff : Nat)), 8),
  ((((0xff000000ff00 : Nat) <<< 192) + ((0xff000000ff00 : Nat) <<< 128) + ((0xff000000ff00 : Nat) <<< 64) + (0xff000000ff00 : Nat)), 8),
  ((((0xffff0000 : Nat) <<< 192) + ((0xffff0000 : Nat) <<< 128) + ((0xffff0000 : Nat) <<< 64) + (0xffff0000 : Nat)), 16),
  ((((0xffffffff00000000 : Nat) <<< 128) + (0xffffffff00000000 : Nat)), 32)
]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_7_x31 : Lower dom_7_x31 roots_7_x31 goal_7_x31 10 :=
  lower_iso ms7to6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_7 : Lower dom_7 roots_7 goal_7 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(xs256.getD 3 0 &&& dom_7, (50, 58))] (by decide) (by decide +kernel) low_7_x31

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem roots_7_bits : ∀ r : Fin 128, roots_7.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel

set_option maxRecDepth 40000 in
theorem dom_7_lt : ∀ r : Fin 128, dom_7.testBit r.val = true := by decide +kernel

theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_7 T)
    (hlow : Lower dom_7 roots_7 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_7, Avail mask256 roots_7 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_7 hfan 0 roots_7 roots_7 rfl hsup0
  set out := (execN C.gates roots_7).getD C.output 0
  have hout : out &&& dom_7 = T &&& dom_7 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_7_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_7 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_7_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_7).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_7)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_7.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h128 : dom_7 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le h128 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_7).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd7 : dom_7 &&& mask256 = dom_7 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_7 = T &&& dom_7 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_7, hd7, hout]
  have hnc_m : ¬ IsConst dom_7 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd7]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws7 : ∀ w ∈ ws, Avail dom_7 roots_7 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_7, hd7]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd7 hd7 hnc_m hrun (show NatReach dom_7 roots_7 0 roots_7 from rfl) hws7
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩], 17⟩

def targetF (x : Fin 7 → Bool) : Bool :=
  goal_7.testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 targetF 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem hT7 : ∀ r : Fin 128, goal_7.testBit r.val = targetF (pt7 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 targetF t → 11 ≤ t :=
  lower_to_circuit7 targetF goal_7 11 hT7 (by unfold IsConst; decide) low_7

end PEqualNP.Outside.V_meta_112385__k11_aux

theorem PEqualNP.Outside.V_meta_112385__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338874623255934043869980773108588478464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338874623255934043869980773108588478464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112385__k11_aux.upper, PEqualNP.Outside.V_meta_112385__k11_aux.lower⟩
