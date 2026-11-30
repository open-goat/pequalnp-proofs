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
namespace PEqualNP.Outside.V_meta_112313__k12_aux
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
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 64 then 18446744073709551615 else if w == 128 then 0xffffffffffffffffffffffffffffffff else if w == 256 then mask256 else 2 ^ w - 1)
def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo
def hw256 (seed w : Nat) : Nat :=
  let w0 := (w &&& 4294967295) ^^^ seed
  let w1 := ((w >>> 32) &&& 4294967295) ^^^ (seed + 1)
  let w2 := ((w >>> 64) &&& 4294967295) ^^^ (seed + 2)
  let w3 := ((w >>> 96) &&& 4294967295) ^^^ (seed + 3)
  let x := (w0 * 2654435761) &&& 4294967295
  let y := (((x ^^^ (x >>> 16)) ^^^ w1) * 2246822519) &&& 4294967295
  let z := (((y ^^^ (y >>> 16)) ^^^ w2) * 3266489917) &&& 4294967295
  let u := (((z ^^^ (z >>> 16)) ^^^ w3) * 668265263) &&& 4294967295
  ((u ^^^ (u >>> 13)) * 2246822519) &&& 4294967295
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
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def dom_298 : Nat := 0x303030300000000
def goal_298 : Nat := 0x302020000000000
def roots_298 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_298
def pairsG : List (Nat × Nat) := [(33, 41), (33, 49), (40, 41), (40, 56), (48, 49), (48, 56), (32, 41), (32, 49), (32, 56), (33, 57), (40, 57), (48, 57)]
def r1sG : List Nat := [33, 33, 40, 40, 48, 48, 32, 32, 32, 33, 40, 48]
def r2sG : List Nat := [41, 49, 41, 56, 49, 56, 41, 49, 56, 57, 57, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [52948914155817, 52948913174577, 52948913695032]
def xsM : List Nat := roots_298.map (· &&& dom_298)
def goalM : Nat := goal_298 &&& dom_298
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6b4bd9ad
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000000003000300000000000202020200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x830000000000000040c0000000000000203
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfba0000000000000f6d0000000000000ed7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 3 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 3 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_298 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_298 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff00, 8)], [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff000000ff000000ff000000ff00, 8)], [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xff000000ff000000ff000000ff00, 8)], [(0xaaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_298 == dom_298) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_298 goalM u ys) : RunD dom_298 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_298 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_298 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_298 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_298 roots_298 goal_298 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_298 goal_298 := by
    have h0 : isConstB dom_298 goal_298 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_298
theorem low_298 : Lower dom_298 roots_298 goal_298 4 := S_298.noCircuit

def dom_406 : Nat := 0x202020202020202
def goal_406 : Nat := 0x202020002000000
def roots_406 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_406 : Lower dom_406 roots_406 goal_406 4 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0x22222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff000000ff000000ff000000ff00, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_298

def dom_507 : Nat := 0x40404040000000004040404
def goal_507 : Nat := 0x40404000000000004000000
def roots_507 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_507 : Lower dom_507 roots_507 goal_507 4 :=
  lower_iso [(0x33333333333333333333333333333333, 2), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0x22222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_298

def dom_509 : Nat := 0x10101010000000001010101
def goal_509 : Nat := 0x10101000000000001000000
def roots_509 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_509 : Lower dom_509 roots_509 goal_509 4 :=
  lower_iso [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0x22222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff000000ff000000ff000000ff00, 8), (0xffff0000ffff0000, 48)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_298

def dom_545 : Nat := 0x11000000110000001100000011
def goal_545 : Nat := 0x11000000100000001000000000
def roots_545 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_545 : Lower dom_545 roots_545 goal_545 4 :=
  lower_iso [(0xff00ff00ff00ff00ff00ff00ff00ff, 8), (0x22222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xff00ff0000000000ff00ff00, 24), (0xffff0000ffff0000, 48)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_298

def dom_587 : Nat := 0xf0f0f0f00000000
def goal_587 : Nat := 0xf0e0e0c00000000
def roots_587 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_587 : Lower dom_587 roots_587 goal_587 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c00000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_298

def dom_592 : Nat := 0x3333333300000000
def goal_592 : Nat := 0x3332323000000000
def roots_592 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_592 : Lower dom_592 roots_592 goal_592 5 :=
  lower_iso [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_587

def dom_641 : Nat := 0x303030303030303
def goal_641 : Nat := 0x302020003000000
def roots_641 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_641 : Lower dom_641 roots_641 goal_641 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303030300000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_298

def dom_645 : Nat := 0xa0a0a0a0a0a0a0a
def goal_645 : Nat := 0xa0a0a080a000000
def roots_645 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_645 : Lower dom_645 roots_645 goal_645 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 33, 35)] (by decide +kernel) (by decide +kernel) low_406

def dom_651 : Nat := 0x2222222222222222
def goal_651 : Nat := 0x2222222022000000
def roots_651 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_651 : Lower dom_651 roots_651 goal_651 5 :=
  lower_iso [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645

def dom_697 : Nat := 0x3030303000000000303030300000000
def goal_697 : Nat := 0x3030303000000000302020000000000
def roots_697 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_697 : Lower dom_697 roots_697 goal_697 5 :=
  lower_iso [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xffffffff00000000ffffffff, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccccccc00000000cccccccc, 30), (0xcccccccccccccccc, 62)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_587

def dom_701 : Nat := 0x30303030000000003030303
def goal_701 : Nat := 0x30303020000000003000000
def roots_701 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_701 : Lower dom_701 roots_701 goal_701 5 :=
  lower_iso [(0x33333333333333333333333333333333, 2), (0x22222222222222222222222222222222, 1), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645

def dom_713 : Nat := 0x111111110000000011111111
def goal_713 : Nat := 0x111111100000000011000000
def roots_713 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_713 : Lower dom_713 roots_713 goal_713 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645

def dom_725 : Nat := 0x33000000330000003300000033
def goal_725 : Nat := 0x33000000320000003000000000
def roots_725 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_725 : Lower dom_725 roots_725 goal_725 5 :=
  lower_iso [(0x33333333333333333333333333333333, 2), (0x22222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f0, 4), (0xffff0000ffff0000, 48), (0xffff000000000000ffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645

def dom_739 : Nat := 0x303000003030000030300000303
def goal_739 : Nat := 0x303000003020000020000000000
def roots_739 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_739
def pairsG : List (Nat × Nat) := [(1, 65), (8, 72), (9, 41), (9, 73), (32, 96), (33, 41), (33, 97), (40, 41), (40, 104), (64, 65), (64, 72), (64, 96)]
def r1sG : List Nat := [1, 8, 9, 9, 32, 33, 33, 40, 40, 64, 64, 64]
def r2sG : List Nat := [65, 72, 41, 73, 96, 41, 97, 41, 104, 65, 72, 96]
def mpG : Nat := 0xfff
def pool6G : List Nat := [9929985900841, 9929985968193, 9929987475784, 9929987547209, 9929988006240, 9929983879265, 9929985436008]
def xsM : List Nat := roots_739.map (· &&& dom_739)
def goalM : Nat := goal_739 &&& dom_739
def NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x730d0b553abc9b3b36166b0918ccc59614ac286d
  | 4, 0, 0 => 0x5c40af425a58625346105de62f38d6992a147ec018ccc5960705a3a103ad1e2b037ef8fa
  | 5, 0, 0 => 0x18ccc596
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30200000302000003020000030200000200000002000000020000000200000003030000000000000300000000000000020200000202000002020000020200000303000003030000000000000000000003030000020200000202000002020000030300000000000003030000000000000300000003000000030000000300
  | 0, 1 => 0x30300000202000003030000020200000303000000000000000000000000000000000000000000000303000003030000030300000303000003030000000000000000000003030000000000000303000003000000000000000300000000000000030300000303000002020000020200000202000002020000000000000000
  | 0, 2 => 0x3000000030000000300000003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x484084184e64194044184044188204
  | 4, 0, 0 => 0x808d418404828de10114617008a30808d500c20223061011403011683081445
  | 5, 0, 0 => 0x184044
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ef000000000000000c0000000000000180000000000000006d0000000000000e00000000000000006d00000000000001f0000000000000018e
  | 0, 1 => 0x1fd000000000000000000000000000001ff0000000000000ff00000000000000e0f00000000000001800000000000000e6d0000000000000000
  | 0, 2 => 0xe71
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ef00000000000000ac00000000000009f400000000000002ed0000000000000f5b0000000000000bfd00000000000009f400000000000005ae
  | 0, 1 => 0xbfd000000000000095000000000000000a40000000000000fff000000000000060b00000000000001a40000000000000fff0000000000000249
  | 0, 2 => 0xa51
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 17 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 17 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_739 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_739 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff00, 24)], [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff00ff0000000000ff00ff00, 24)], [(0xaaaaaaaa00000000aaaaaaaa, 31), (0xff00ff0000000000ff00ff00, 24)], [(0xaaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_739 == dom_739) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_739 goalM u ys) : RunD dom_739 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_739 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_739 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_739 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_739 roots_739 goal_739 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_739 goal_739 := by
    have h0 : isConstB dom_739 goal_739 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_739
theorem low_739 : Lower dom_739 roots_739 goal_739 6 := S_739.noCircuit

def dom_755 : Nat := 0x1111000011110000111100001111
def goal_755 : Nat := 0x1111000011100000101000000000
def roots_755 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_755 : Lower dom_755 roots_755 goal_755 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffff0000ffff0000, 48), (0xffff000000000000ffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645

def dom_763 : Nat := 0x30003000300030003000300030003
def goal_763 : Nat := 0x30003000300020002000000000000
def roots_763 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_763 : Lower dom_763 roots_763 goal_763 6 :=
  lower_iso [(0xff000000ff000000ff000000ff00, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_739

def dom_779 : Nat := 0x110011001100110011001100110011
def goal_779 : Nat := 0x110011001100100010001000000000
def roots_779 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_779 : Lower dom_779 roots_779 goal_779 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccccccccccccccc, 62), (0xcccc0000cccc0000cccc0000cccc, 14), (0xffff000000000000ffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645

def dom_786 : Nat := 0x2020202020202020202020202020202
def goal_786 : Nat := 0x2020202020202020202020002000000
def roots_786 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_786 : Lower dom_786 roots_786 goal_786 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0x33333333333333333333333333333333, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccccccc00000000cccccccc, 30), (0xaaaaaaaaaaaaaaaa, 63), (0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc, 14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_587

def dom_787 : Nat := 0x1010101010101010101010101010101
def goal_787 : Nat := 0x1010101010101000100000001000000
def roots_787 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_787 : Lower dom_787 roots_787 goal_787 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccccccccccccccc, 62), (0xcccccccc00000000cccccccc, 30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645

def dom_789 : Nat := 0xffffffff00000000
def goal_789 : Nat := 0xfffefefc00000000
def roots_789 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_789 : Lower dom_789 roots_789 goal_789 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc00000000, 32, 34), (0xf0f0f0f000000000, 32, 36)] (by decide +kernel) (by decide +kernel) low_298

def dom_799 : Nat := 0xf0f0f0f0f0f0f0f
def goal_799 : Nat := 0xf0e0e0c0f000000
def roots_799 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_799 : Lower dom_799 roots_799 goal_799 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 32, 34), (0xf0f0f0f00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_298

def dom_803 : Nat := 0x3333333333333333
def goal_803 : Nat := 0x3332323033000000
def roots_803 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_803 : Lower dom_803 roots_803 goal_803 6 :=
  lower_iso [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_799

def dom_805 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_805 : Nat := 0xaaaaaaa8aa000000
def roots_805 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_805 : Lower dom_805 roots_805 goal_805 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 33, 35), (0xa0a0a0a0a0a0a0a0, 33, 37)] (by decide +kernel) (by decide +kernel) low_406

def dom_818 : Nat := 0x33333333000000003333333300000000
def goal_818 : Nat := 0x33333333000000003332323000000000
def roots_818 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_818 : Lower dom_818 roots_818 goal_818 6 :=
  lower_iso [(0x33333333333333333333333333333333, 2), (0xffffffff00000000ffffffff, 32), (0xcccccccc00000000cccccccc, 30), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f0f0f0f0f0, 60)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_789

def dom_820 : Nat := 0x333333330000000033333333
def goal_820 : Nat := 0x333333320000000033000000
def roots_820 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_820 : Lower dom_820 roots_820 goal_820 6 :=
  lower_iso [(0x33333333333333333333333333333333, 2), (0x22222222222222222222222222222222, 1), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_805

def dom_835 : Nat := 0x3333000033330000333300003333
def goal_835 : Nat := 0x3333000033320000323000000000
def roots_835 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_835
def pairsG : List (Nat × Nat) := [(1, 65), (4, 36), (4, 68), (5, 37), (5, 69), (8, 72), (9, 41), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (32, 36), (32, 96), (33, 37), (33, 41), (33, 97), (40, 41), (40, 44), (40, 104), (64, 65), (64, 68), (64, 72), (64, 96)]
def r1sG : List Nat := [1, 4, 4, 5, 5, 8, 9, 9, 12, 12, 13, 13, 32, 32, 33, 33, 33, 40, 40, 40, 64, 64, 64, 64]
def r2sG : List Nat := [65, 36, 68, 37, 69, 72, 41, 73, 44, 76, 45, 77, 36, 96, 37, 41, 97, 41, 44, 104, 65, 68, 72, 96]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [36421998486593, 44014913201224, 36288267109441, 5514757481764, 5514759056684, 5514759521604, 5514759851081, 5514761625952]
def xsM : List Nat := roots_835.map (· &&& dom_835)
def goalM : Nat := goal_835 &&& dom_835
def NN : Nat → Nat
  | 3 => 1
  | 4 => 13
  | 5 => 26
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xbf071f6b
  | 4, 0, 0 => 0xe7aeec23ca36c4b19611298f84f0cc0f6c5a0f395abe6fab5628d03a3fb8638839b29cb92689d8e720db09e2155671d1113645e1
  | 5, 0, 0 => 0xfa1152bae7dbbb7de1e5c94edfbfc677d695ece2b42229b7a685369896d9a303962d47218b90eced8727123972802ab5704771716fb2252567364bcc60a964635c5681d555ebfda0557aa6c136640ba8111529ce0c31af4402597f1501d2e81c015ced2900804d44
  | 6, 0, 0 => 0xdaf07c62ca9bdbb28c5de66988092c7b6cc0306b63cca99f5cfabb8f161beb3a0f30e32a
  | 7, 0, 0 => 0xee57a7ec
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303000003030000030300000333300003333000033220000330000003300000030300000303000003030000030300000222200002222000022220000222200003333000033330000000000000000000033330000333000003330000033300000333300003232000032320000323200003333000000000000333300000000
  | 0, 1 => 0x222200002222000022330000223300003333000033300000303000003030000033000000330000003300000033330000333300002222000033330000222200003333000000000000222200000000000033330000333300003333000000000000333300003030000030300000303000003300000033000000330000003300
  | 0, 2 => 0x333300000000000000000000000000000033000000330000003300000033000000000000333300000000000033330000222200003333000022220000333300003333000033000000330000003300000033330000333300002222000022220000333300002222000000000000000000003333000022220000222200002222
  | 0, 3 => 0x33330000333300000000000000000000000000003333000033330000000000003333000033330000000000003333000033330000333300000000000011110000000000001111000033330000333300003333000033000000333300003333000000000000333300002222000022220000333300003333
  | 0, 4 => 0x3333000000000000222200002222000022220000000000000000000033330000000000000000000033330000333300003300000033000000333300003300000033330000330000000000000000000000003300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc20404
  | 4, 0, 0 => 0x34d0005500a24811030490085283408155244020550c9400214300814f50ce008114300d14450cc2c8154a0c920450c020711431801445
  | 5, 0, 0 => 0xc020511e600324020450d001720560c02c814460dd00814460c020511c60c020511b6683008144664300814462835c814460c020560460c901720460d0008144600314459550d100814460c02055046
  | 5, 0, 1 => 0xc0205125628300816460c0205123600a5c81445003400205500814455f5883840144628384814460c0205120600014459f5
  | 6, 0, 0 => 0x28300814460c0205115600320511550c05c814460c020511f60030051165883008144600020511f50cc0081446
  | 7, 0, 0 => 0x30081445
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff00000000000e0fe00000000000000f1e000000000001ccd90000000000f0000000000000000e0ffe000000000001cfdf00000000000ff000
  | 0, 1 => 0x1fcdf0000000000000f1e00000000000e0fff00000000000ffcd9000000000001c0000000000000fff0000000000000000f1e00000000000e0fe0
  | 0, 2 => 0xf1f01f0000000000f00fff0000000000f1cfff00000000000e0fe00000000000f1ccd90000000000000000000000000001ccd9
  | 0, 3 => 0xfffff0000000000000fff00000000000fffff0000000000ffffff0000000000f003260000000000ffffe00000000000f00fff00000000000fffff
  | 0, 4 => 0xff000000000000001c0000000000000f000000000000000fe0fe000000000000fffe0000000000001f01f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x245f1e0000000000dfaff10000000000245f1e000000000013ccd90000000000f92ab50000000000effffe0000000000bfffdf00000000008ff54a
  | 0, 1 => 0x13dcdb0000000000ed7fbe00000000004e8fe000000000009ffddb00000000008be4480000000000ffffff0000000000ad7f1e00000000004e8fe0
  | 0, 2 => 0x8920000000000000b1701f0000000000700ab5000000000073cefd0000000000cfafe00000000000fbeefd000000000099289100000000009becd9
  | 0, 3 => 0x6d54a000000000000000000000000008ff54a000000000076dfff00000000006002240000000000ffffff0000000000f92ab5000000000017dddb
  | 0, 4 => 0x6d54a000000000013ccd90000000000700ab50000000000ffaff50000000000cfffea000000000000500a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 38 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 38 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 54
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xee57a7ecd7b33eccd695ece2c36c093ea213a10f809483e87bf95d77785a39c962ad0a8f59b13e22146e21b811e8a6c603beeb9e010a60f2
  | 5, 0, 0 => 0xffa01067ef956513ee57a7eced1352a1e5f2539fd737a309d0470119ca9bdbb2c3b520c8ba347095b5f28b77ad8c78829b3bf5ba952861f48df7a02e89a2e64081c1366a79a5624e78e1e7227554d11a72fb8ce26e59ea306cc0306b6aa06d706828b31265666364649bf9f6629d43c65f60fb76511425844cad79b14b4901d649b09641454211453b2b93813aed772734b4714833e84c4a28d7843827b1593a2706793a2393ab9a230c7cfa19cf09de17b5a4ff14694a80123d9c5210ca9cef106a20140f68014e0e6f84680913a3c20782e29d0363671f
  | 6, 0, 0 => 0xee57a7ecdb9f23d1d4abde2ba69587348bd9a48a65060a3858b45e2f474f77d4379774722fa1c6fc1bb4f3e414694a8007ed5a7e0322fea800261b38
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x100000404c8200000000000000100000400c920000000000000000000000000001000000000000000000424c02000000000000001000000000000300000404c8200000000008510200000414c8200
  | 5, 0, 0 => 0xe10000000000c910000000000811000000000006100000000000000300000000000020000000000000000000000610000000000000010000000000000000000008510200000000000020000000000002000000008510000000000c110000000000c9100000000000000300000000000000000000000002000000000a10000000000000010000000000000000000000e100000000000610000000000000000000000081100000000000000100000000000020000000000001000000000e1000000000000001000000000e100
  | 5, 0, 1 => 0x300000000c8100000000000000000000000c910000000000c910000000000000010000000000000000000000a1000000000000003000000000000200000000c5100000000000210000000000000030000000000000000000000a10000000000c810000000000c9100000000000a100000000000a100000000000000100000000c5100000000000e100
  | 6, 0, 0 => 0x300000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000002
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_739 roots_739 6 s ws hint
  | 1 => checkCutEntry dom_725 roots_725 5 s ws hint
  | 2 => checkCutEntry dom_755 roots_755 5 s ws hint
  | 3 => checkCutEntry dom_545 roots_545 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_835 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_739 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_725 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_755 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_835 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_835 == dom_835) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_835 goalM u ys) : RunD dom_835 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_835 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_835 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_835 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_835 roots_835 goal_835 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_835 goal_835 := by
    have h0 : isConstB dom_835 goal_835 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_835
theorem low_835 : Lower dom_835 roots_835 goal_835 8 := S_835.noCircuit

def dom_847 : Nat := 0x330033003300330033003300330033
def goal_847 : Nat := 0x330033003300320032003000000000
def roots_847 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_847 : Lower dom_847 roots_847 goal_847 8 :=
  lower_iso [(0xff000000ff000000ff000000ff00, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_835

def dom_854 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def goal_854 : Nat := 0xc0c0c0c0c0c0c080c0c0c0c0c000000
def roots_854 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_854 : Lower dom_854 roots_854 goal_854 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080808080808080808, 66, 67), (0xc0c0c0c000000000c0c0c0c00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_507

def dom_855 : Nat := 0x3030303030303030303030303030303
def goal_855 : Nat := 0x3030303030303020302020003000000
def roots_855 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_855
def pairsG : List (Nat × Nat) := [(1, 65), (8, 24), (8, 72), (9, 25), (9, 41), (9, 73), (16, 24), (16, 80), (17, 25), (17, 49), (17, 81), (32, 96), (33, 41), (33, 49), (33, 97), (40, 41), (40, 56), (40, 104), (48, 49), (48, 56), (48, 112), (64, 65), (64, 72), (64, 80), (64, 96)]
def r1sG : List Nat := [1, 8, 8, 9, 9, 9, 16, 16, 17, 17, 17, 32, 33, 33, 33, 40, 40, 40, 48, 48, 48, 64, 64, 64, 64]
def r2sG : List Nat := [65, 24, 72, 25, 41, 73, 24, 80, 25, 49, 81, 96, 41, 49, 97, 41, 56, 104, 49, 56, 112, 65, 72, 80, 96]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [52815769708824, 18731163981849, 18731028191257, 44054036424984, 9929983858968, 9929985439793, 9929986427208, 9929987547217, 9929982767208]
def xsM : List Nat := roots_855.map (· &&& dom_855)
def goalM : Nat := goal_855 &&& dom_855
def NN : Nat → Nat
  | 5 => 34
  | 6 => 52
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd6713563d5a0f11ccab3f6dac8f02436bdc7427db691dd87aef19d1caeb864eb952869b09066790b8d9ac78b82a5376f7958921378884dcc745b95b4680c2c216051ae195bc446bf578d21bd4ed389ee3f1bce583e4b6ff43d7b2bad3b04093a35db378c2f80ba962c1ab56e25400db0233e7ec1226e3a7a21c5677617cf4ec509d3a0ad00a77bb9
  | 6, 0, 0 => 0xfcfe9ed2ea79d5cee9880eabc0cab998bc9fe7ceacc59e7caa7a3d7ba9a9f934a2735d53a1ae558e9a8b1a8099bad63997e3a79094cb7cb18ff0b8618d9e66238cce21dc80b9cceb7e2aeb8c73cd188e691a740d5f87447e56474b78557f53a754af0f60528a920551ba4dbe4a3398974963545047f4ec4243a4cb693fffd9013f2f94ba3c75fde33b0837e532420b0629d37dd426ffea28247a225f1e93add11acde3f8167fb1480ee734820c3f04620c315e9d0a0e7aca096d312c075fd3e3070c446c03b11d3a01d6c64601a1a8da
  | 7, 0, 0 => 0xe847e117d0a88839af83006e90a8efe680b9cceb73cd188e3bae061238b9447030624b02262e8b6c0dfee0da02192eac0148ea65
  | 8, 0, 0 => 0xe847e117
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030300000000030303030000000000000000000000000303030003030300030303030303030303030303000000000303030300000000000000000000000003030300030303000303030003030300030300000303000003030000030300000300030003000300030003000300030002020202020202020202020202020202
  | 0, 1 => 0x101010101010101010101010101010100000000000000000303030303030303030303030202020203030303000000000003000300030003000300030003000303030303030303030303000003030000020202020202020202020200020202000000030300000303000003030000030303030303030303030000000000000000
  | 0, 2 => 0x30003000300030003000303030303030303030303020203030000030303030303000003030000030300000300030003000300030003030300030303030303030303030300030003000300000000000303030300000000030303030303030203030302030303020303030202020200020202000202020002020200
  | 0, 3 => 0x303020203030000030302020303000003020302030203020302030203020302020202020202020202020202000000000303030003030300030303000000000003030302030303020303030003030300030203020300030003020302030003000303030303030300030303000303030003030303030003000300030003000300
  | 0, 4 => 0x303030303030300030303030303030003030303030300000303030303030000030303030202020203030303020202020202020200000000020202020000000003030303030303000303030300000000030303030303030302020202000000000303030303030303030303000303030003030300030303000000000000000000
  | 0, 5 => 0x3000300030003000000000000000000000303000003030202020202020202000000000000000000000003000000030000000300000003030303030000000003030000000000000303030303000300030303030300030003030303030303030202020202020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x21960708060081c201755881c204062151c3040600854700c520709404062d32070c0600808f3125207442050600708f30e520d0c2040600834200c52c81c204a6005101009520708100661440c20406
  | 5, 0, 1 => 0x700c24e52230c204060081cf30952e21c2040600204f48e58481c204a62c70e0040600b4c70c052077c278162070c268062070c205d60081c274c52070c204a620770204062076c204064c81c26806
  | 5, 0, 2 => 0x2250c2064600894290c5
  | 6, 0, 0 => 0x81c2040ad802261c200c60002151c1014b207a82040700860708101800080813d25008a470813d800070813ce501320704025802077c2040600020d0810140a0808101262271c308101e12c81c2040700898204091802070409096
  | 6, 0, 1 => 0x708102439800081c205d58481c308101c81c308100f70081c200f31852070c2040700520708031881c40c204070081c408031802c708100e62070c2040adc81c308100e70081c200c39808481c2040600b2070813d800081c03095
  | 6, 0, 2 => 0x22508191481c380204072251c308101c02251c200c62d320708101c81c308101070070c2040398000708030e52c81c204091c08881c2040600b2070c101802070c204f600020708f314000708100e5000a07081b1400081c204f5
  | 6, 0, 3 => 0xb4c708101881c308102470081c2040b98b20708102d7
  | 7, 0, 0 => 0x81c2040520708102462c81c204062251c2040600708100e50081c204f520708100f61481c20406207102040620708100e62261c204062070c204060081c200c5
  | 8, 0, 0 => 0x81c20405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 4
  | 5 => 40
  | 6 => 46
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ff80000000000001f87fe0000000001fff800000000000000000000000000001f87fe00000000001c07c0000000000003803e0000000000007739
  | 0, 1 => 0x1ff88c600000000001fffff00000000001ff8000000000001fc7fc10000000001fc07c000000000000007380000000001e3f83f0000000001e00000
  | 0, 2 => 0x1fc7fc10000000001fc77c000000000001c07c0000000000003f83f0000000001e3803e0000000001e007ff00000000001ff7ff0000000000000738
  | 0, 3 => 0x1c77c0000000000003f73f000000000000700000000000001f800000000000001f87fe000000000003f03e00000000001f87fe000000000003803e
  | 0, 4 => 0x1ffffe00000000001fffc000000000001fff39000000000000700000000000001ff8000000000001e070000000000001ff87fe0000000000000000
  | 0, 5 => 0x1c7fc1000000000003f83f00000000000000000000000001e0780100000000001c000000000000001ff83e0000000001e07739
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x11ffa1000000000000db35a0000000001fffeb500000000011248000000000000dfb7fe00000000009d27ca00000000004b917e000000000024f739
  | 0, 1 => 0x1db08c600000000000db35a00000000013ffe310000000001b46e810000000001ff6fef000000000024f739000000000162d8350000000001f24ca5
  | 0, 2 => 0xa426810000000001ffffff00000000019f6fca00000000004b917e0000000001fbddff0000000000e005ef0000000000fff7ff000000000004b738
  | 0, 3 => 0x9df7da00000000006ff77f000000000024f6310000000000dfb6b40000000000fff7ff00000000004ff37e0000000001dffffe00000000015bd97e
  | 0, 4 => 0x1dffffe00000000019fffda00000000013fff39000000000004f2100000000001dffeb40000000001f6feb50000000001ffffff0000000000d204a4
  | 0, 5 => 0x4220000000000000090100000000000204421000000000120480100000000011f6a0000000000015ffb7e0000000001f6ffbd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 47 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 47 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 31
  | 5 => 143
  | 6 => 183
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xfbc99cb6f7a95dccf4dda162dea279d2b47c8adca2893d1ca18f4a7a77f9658173ab70146f075ad563416e0e621bc0cc5eb1a81e5a8a481f59da227f54c2011c4cca7f644740efef33efb5182393b13421a94efc1e04048319015a2a17a007ed0f07cc5b0c00051f08d8033c0727a6e501f8294001b7483f016e15e7
  | 5, 0, 0 => 0x3569d66e3539dc3731d62db32f483ea52f1b91b22dc223b42dbe1e6c2b166a352934617428cb093426fcb12226c263d52634c752261c9c0d243713ba24137e7923883090226b35a3222af0832114b0a320dd84461fff21471eceb80b1ec4659c1a9eb5f7195c310518dbe639185207cb17a554d5176a7f44167fb148165e563c160d69cc15bf9b58156645fc148e0b2514328fe2135779c1121321c511ff29c60ea5c9640e2770410d2a45b90cd67d660c3f04620c0a774f0bef31dc0bb3aa4409c64c6608e641cd0836f89c07a6975507a156c80798b0b7073d56cd06189ebc050b4378031701e70308e88f0239dd3802192eac0148ea6501388d3e00823f24
  | 5, 0, 1 => 0xa824498da42b9ef2a300b476a1df1d009e00391499bad639970816f694f268a39396a45591adb235902bd6fb8cce21dc8c1bf28f8b48a4e08a5019638a31ce4b855d102583db072582e52aa180c2dc4680b9cceb80ac94937b9ff2227b571c1b73cd188e7177574b6fe2992a6f282ac66b4eccd06a30d1fc68caa18768682b6e685d2944650360ae6467b43064418393603cf4fe5f87447e5e15918b5de2bb075cd356275a8a481f5a5260045511d3a25379d1e753428ff75306e9c651b294ba4b12dd0c44a44e39449338174371f41742e8666542db1179424f5b723f6925c53c75fde33c6c7e313c471ac23bae06123a433c4b39848282383fd39d371db881
  | 5, 0, 2 => 0xf7f93052ea6df341e847e117e3a2fe03d63346abd4981731d0db5dbec9ca0eadc9b36c45c1f59722c15a26e3be50a4babaa87d69af83006eae1c10ec
  | 6, 0, 0 => 0x262e8b6c262bd5ec261495c5252ef69124950517243a306e24137e79240ead34239faa0d2352a7e7214232fd1fc4b9431f6c15951c2e275d1c2b9a2b1bd3e8df1b1a37fa1ad60bf71a19a78b19dfb6b1191ee85118edebc717f5275b1785f554164d312a1589e77613722ddd1370e62912b91fef1270d1b011cdd63911609dcb0fca9e660ee273090ebb6e0b0e6bdc290e2059eb0dfee0da0c0eb70a0b0872fe0967b31509127f3908f5dc75079e4168078d295306e9885306d36dc106abf103065697ef0614e2bb05c4d6830453601c03c1b19c034464eb02ef7bb902e9256902bc4f9202192eac01ef85a101de8a0f0148ea6500ef3dbf001a8720000c7e7a
  | 6, 0, 1 => 0x60ad118a5fe643e25fd4a4415ded8d9b5c2dbfb05aa5c89f57e40f3d5758597e56ef8b91566c64a456629a445644446856046cf5554292465535d34054667c1052b7a87e52b0b55e5238ba0751e07117516471d54e4ec81f4b6151be4a5e923a497fb04748768f8f46f9298e46bdb23046b2abb94623d9bf460bd910452d5c7444cdd53840e033ce406845273f471b363f089acf3ef8017b3d7383853bb71ed53bae06123a5fd2e239d5977938df67c938b94470387a205637dfb819351c8a173500d27f331ea62832670f9d308d44a530624b022ba9a1552ae8ca8129f443b429a3cbfb294c7c36291adbba289842c427e44a5627d02e6f2768320226a57841
  | 6, 0, 2 => 0xed02202cea3be716e847e117e6c0b3f3e07c210fdc7abef1db6bdd2ad9d3ff96d6291dddd562c74ed314e3bcd2e96082d151539dd12b3044d0a88839cecf3750c9544e03c8de6ea6c281627ab9cd9007b8136024b5618254b43d3f83b1b3c2e3b156eb44aff8a7d7af83006eab43e609a79f44c0a3b5de48a1b4ed1a9e3a6eb695632efb92f450e790a8efe68c458cc48c1f696b87dd07f985740c008480d5528069fa657edcc4ac7ddb45567994b067788757a377662db27709bc8e6e73eefa6ba5a0a86b80f5226b111f0e69e7827d682015b4665b879f62523561
  | 7, 0, 0 => 0xed02202c4e4ec81f38df67c9308d44a5
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x800000400c9200000000000000200000414c02000000000000000000000000000300000424c020000000000000010000000000001000000000000400000000000020000000000001000002148420000000400c52000000000000001000002048020000000000c510100000424c420000000414c0201000000000000100000420c520000000000000020000000000000000000000000400000000000000000000000001000000000000000000410c1200000000000000000000400c52000000000000004
  | 5, 0, 0 => 0xc810000000000000050000000000003000000000000500000000c5101000000000000300000000000010000000000002000000000000400000424c0200000000008010100000000000040000000000009000000000000700000000021000000000000006000000000a1000000000000002000000000000200000424c02010000000000002000000000000300000000c010000000000000070000000000001000000000000100000000000050000000000007000000000000000000000000000000000000005000000000a100
  | 5, 0, 1 => 0x414c820100000400c92000000000006101000000008010100000324c82000000000000001000000000000300000000c410000000414c820000000000811000000000000002000000000000300000000c0105000002048020100000414c020000000000c01010000000000004000000000000200000000000020000000000000000000000000300000000401000000000000003000000000000100000414c02000000000000004000000000e1000000000000004000000000a100000000000000500000000000080000000000003
  | 5, 0, 2 => 0x2000000000000400000000c510100000400c920000000000000000000000000002000000000000700000000000020000000000002000000000000200000000000070000000000003000000000000200000324c8201000000000000700000424c02000000000000003000000000000700000000000020000000000006000000000000400000000c51000000000000001000000000000600000000c5100000000000000500000000000010000000002100000000000610100000400c9201000000000610000000000c5100
  | 5, 0, 3 => 0x610000000000c510000000000c010500000000000050000000000001000000000e10000000000000060000000000002000002048020000000000000080000000000001000000000210000000000c81010000000000001000000000000200000000000020000000085100000000000000300000304c02000000000000003000000000e1000000000000002000000000000000000000000050000000002100000000000000100000000000000000000000001000000000e101000000000000500000000801000000000000007
  | 5, 0, 4 => 0x30000000000004000000000000000000000c5100000000000000200000000c510000000000c910000000000c5101000000000000100000000061000000020480200000000000e10000000000c810200000000c51000000000000001
  | 6, 0, 0 => 0x40000000000002000000000000200000000c9100000000000000100000000000010000000000000000000000000800000000000000000000000000000000000000000000000000000000000000005000000000000600000000000000000000000004000000000000300000000c81000000000000002000000000000400000000411000000000000000000000000000200000000000090000000000004000000000000000000000c91000000000000000000000000000000000000000030000000000001000000000a100
  | 6, 0, 1 => 0x500000000000070000000000007000000000000500000000c51000000000000004000000000000200000000000020000000000005000000000000500000000000010000000000002000000000000900000000000060000000002100000000000000300000000000000000000000001000000000000100000000000010000000000005000000008010000000000000030000000000000000000000000500000000c5100000000000000600000000000010000000085100000000000000100000000000030000000002100
  | 6, 0, 2 => 0xc01000000000000001000000000210000000000000020000000000006000000000000100000000c91000000000000000000000000000200000000c110000000000c5101000000000000100000000000070000000000000000000000000200000000c8100000000000000000000000851010000000000006000000000000000000000000040000000000003000000000e100000000000000600000000000050000000000003000000000000300000000000040000000000004000000000000100000000000020000000000000
  | 6, 0, 3 => 0xa1000000000006101000000000a100000000000000700000000000020000000000001000000000000300000000000050000000000006000000000e10000000000000040000000085100000000000e1010000000000003000000000a10000000000000060000000000008000000000000100000000000010000000006101000000000000000000000000000000000000002000000000000000000000021000000000000002000000000e10000000000000020000000000006000000000000600000000000020000000000006
  | 6, 0, 4 => 0x90000000081100000000000000700000000000010000000000001000000008010000000000c510000000000021000000000000002000000008110000000000000050000000000006000000000210100000000000080000000000002000000000e10000000000000020000000000000000000000000600000000000060000000000009000000000210000000000000020000000000005000000000e1000000000006101000000000000400000000000060000000000007000000000000000000000811000000000000007
  | 6, 0, 5 => 0x20000000000000000000000e10000000000000010000000000000000000000000700000000021000000000000006000000008010000000000000040000000000008000000000e10100000000000030000000000002000000000000000000000000010000000000007000000000000200000000000000000000000002000000000000200000000c5100
  | 7, 0, 0 => 0x10000000000000
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_763 roots_763 6 s ws hint
  | 1 => checkCutEntry dom_739 roots_739 6 s ws hint
  | 2 => checkCutEntry dom_787 roots_787 5 s ws hint
  | 3 => checkCutEntry dom_298 roots_298 4 s ws hint
  | 4 => checkCutEntry dom_701 roots_701 5 s ws hint
  | 5 => checkCutEntry dom_641 roots_641 5 s ws hint
  | 6 => checkCutEntry dom_786 roots_786 5 s ws hint
  | 7 => checkCutEntry dom_697 roots_697 5 s ws hint
  | 8 => checkCutEntry dom_509 roots_509 4 s ws hint
  | 9 => checkCutEntry dom_406 roots_406 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_855 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_763 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_739 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_787 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_298 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_701 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_641 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_786 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_697 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_509 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_406 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_855 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff00, 8)], [(0xaaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa, 31), (0xff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_855 == dom_855) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_855 goalM u ys) : RunD dom_855 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_855 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 52 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 52 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool := scr dom_855 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_855 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_855 roots_855 goal_855 9 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_855 goal_855 := by
    have h0 : isConstB dom_855 goal_855 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_855
theorem low_855 : Lower dom_855 roots_855 goal_855 9 := S_855.noCircuit

def dom_862 : Nat := 0x22222222222222222222222222222222
def goal_862 : Nat := 0x22222222222222222222222022000000
def roots_862 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_862 : Lower dom_862 roots_862 goal_862 6 :=
  lower_iso [(0x22222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_854

def dom_863 : Nat := 0x11111111111111111111111111111111
def goal_863 : Nat := 0x11111111111111101110101011000000
def roots_863 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_863
def pairsG : List (Nat × Nat) := [(4, 36), (4, 68), (8, 24), (8, 72), (12, 28), (12, 44), (12, 76), (16, 24), (16, 80), (20, 28), (20, 52), (20, 84), (32, 36), (32, 96), (40, 44), (40, 56), (40, 104), (48, 52), (48, 56), (48, 112), (64, 68), (64, 72), (64, 80), (64, 96)]
def r1sG : List Nat := [4, 4, 8, 8, 12, 12, 12, 16, 16, 20, 20, 20, 32, 32, 40, 40, 40, 48, 48, 48, 64, 64, 64, 64]
def r2sG : List Nat := [36, 68, 24, 72, 28, 44, 76, 24, 80, 28, 52, 84, 36, 96, 44, 56, 104, 52, 56, 112, 68, 72, 80, 96]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [13228568747032, 13228570063916, 13228571379780, 13228572693584, 13228567982184]
def xsM : List Nat := roots_863.map (· &&& dom_863)
def goalM : Nat := goal_863 &&& dom_863
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 10
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x48534c0a
  | 4, 0, 0 => 0xb002d3c317bc5c6c01299644
  | 5, 0, 0 => 0xf19e4499679e5cc764ed3e224ee1ad86453062183c2631272387f4df189a78041657a44b083aa989
  | 6, 0, 0 => 0xf19e449992fede42679e5cc74177844816b155700f8dd402
  | 7, 0, 0 => 0xf8dd402
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1010101010101010101010101010101011111111111111111010101010101010111111110000000011111111000000001110111011101110000000000000000011111111111111111111111100000000111111111110111010101010101010101111000011110000111100001111000011001100110011001100110011001100
  | 0, 1 => 0x111111111111111100110011001100110011001100110011000000001111111100000000111111110000000000000000001100110011001111001100110011001111111111111111111100001111000011110011111100111111111111111111000000000000000011111111111111001111000011110000
  | 0, 2 => 0x111111111111111111110000111100000000000000110011000000000011001111111111111100000000000000000000111111111111111111001100110011001111111111001100111111111100110011111111111111111111111111001100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x188204
  | 4, 0, 0 => 0x24aa01d528280ea6284805
  | 5, 0, 0 => 0x14203bd525080ef6494203d19332840769262509da09284076004076bd40909dcd5494203b19250ac076
  | 6, 0, 0 => 0x14203bd531284076494203bd809080ed5aa4a101d809284075
  | 7, 0, 0 => 0x9284075
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe730000000000f00e7300000000000ff00000000000000000000000000000fff0000000000000000e7300000000000e0f80000000000001c07c
  | 0, 1 => 0xfffff0000000000fe3f830000000000f00fff00000000000e3f8300000000000fffff00000000000e3f830000000000f0000000000000000e0f80
  | 0, 2 => 0xfe0f800000000000f00f8300000000000000000000000000f1c07c00000000000ff07c0000000000fff07c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x125e730000000000fb7f7b00000000008ff421000000000031084a0000000000fffd6b0000000000bb7e7b00000000004e8f94000000000025c2fc
  | 0, 1 => 0x6d6b50000000000da3d030000000000700bde0000000000021401000000000027d6fd00000000004e9f950000000000f9294a0000000000efafdc
  | 0, 2 => 0xffafde00000000005009020000000000c929000000000000fdebfe0000000000aff6fd0000000000ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 22 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 22 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 27
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2833951f122d28100f8dd4020dab05f40c261439
  | 5, 0, 0 => 0x92fede428a0ca40b8a09323d7d2e21906e5e1d916298f9295bba3d764efa2b87417784483e7de904312f0d912cff4b962b74db8729ff6eb628eb284726c0242b23faddcd1f4263d41a96c59016b155700f8dd4020c2f3108065701aa05c45208059fc6e10384d33e00214bae
  | 6, 0, 0 => 0x8a09323d6298f9295bba3d760c2f310800214bae
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x81100000000000000000000000000020000000000004
  | 5, 0, 0 => 0x100000000000050000000000000000000000000300000000000030000000000000000000000000100000000000030000000000004000000000000000000000000030000000000005000000000000400000000000020000000000000000000000000000000000000020000000000003000000000000100000000000020000000000000000000000000100000000000020000000000002000000000000400000000000010000000000001
  | 6, 0, 0 => 0x100000000000010000000000005
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_787 roots_787 5 s ws hint
  | 1 => checkCutEntry dom_779 roots_779 5 s ws hint
  | 2 => checkCutEntry dom_755 roots_755 5 s ws hint
  | 3 => checkCutEntry dom_509 roots_509 4 s ws hint
  | 4 => checkCutEntry dom_713 roots_713 5 s ws hint
  | 5 => checkCutEntry dom_545 roots_545 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_863 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_787 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_779 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_755 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_509 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_713 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_863 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)], [(0xf0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16)], [(0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff0000000000ff00ff00, 24)], [(0xf0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f0, 28), (0xff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_863 == dom_863) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_863 goalM u ys) : RunD dom_863 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_863 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_863 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_863 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_863 roots_863 goal_863 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_863 goal_863 := by
    have h0 : isConstB dom_863 goal_863 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_863
theorem low_863 : Lower dom_863 roots_863 goal_863 8 := S_863.noCircuit

def dom_875 : Nat := 0x33333333333333333333333333333333
def goal_875 : Nat := 0x33333333333333323332323033000000
def roots_875 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_875
def pairsG : List (Nat × Nat) := [(1, 65), (4, 36), (4, 68), (5, 37), (5, 69), (8, 24), (8, 72), (9, 25), (9, 41), (9, 73), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (16, 24), (16, 80), (17, 25), (17, 49), (17, 81), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (32, 36), (32, 96), (33, 37), (33, 41), (33, 49), (33, 97), (40, 41), (40, 44), (40, 56), (40, 104), (48, 49), (48, 52), (48, 56), (48, 112), (64, 65), (64, 68), (64, 72), (64, 80), (64, 96)]
def r1sG : List Nat := [1, 4, 4, 5, 5, 8, 8, 9, 9, 9, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 17, 20, 20, 20, 21, 21, 21, 32, 32, 33, 33, 33, 33, 40, 40, 40, 40, 48, 48, 48, 48, 64, 64, 64, 64, 64]
def r2sG : List Nat := [65, 36, 68, 37, 69, 24, 72, 25, 41, 73, 28, 44, 76, 29, 45, 77, 24, 80, 25, 49, 81, 28, 52, 84, 29, 53, 85, 36, 96, 37, 41, 49, 97, 41, 44, 56, 104, 49, 52, 56, 112, 65, 68, 72, 80, 96]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [70575578421328, 70540748663904, 44123007555625, 70386467218500, 44015045387336, 14345530782756, 52918965835825, 36288267109441, 70540698134880, 70541353424968, 52811121564696, 13228654532888, 23163569182745, 70373108620312, 5514756626712, 5514758008108, 5514759521604, 5514760377425]
def xsM : List Nat := roots_875.map (· &&& dom_875)
def goalM : Nat := goal_875 &&& dom_875
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 52
  | 6 => 174
  | 7 => 329
  | 8 => 133
  | 9 => 14
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830acfbb
  | 4, 0, 0 => 0xf36d2342dfb51561c522fc469d1cf43157c223d4287df90c1c260fd812bd6dc8
  | 5, 0, 0 => 0xee8f2902eb0f850ce561c539df3520bcdf0a140ddbbd8cecd56f9459d43a675acf459b14ab1782e1a9a45ea799da505f92796b1e8d093bfc791558b76e5074166e084aab6d54b6c66a96259769380a22686b158f67ec34b46095ac2a5e3e3c6359b536fa5778aa4b54d59a534e87446c4d7ca2cc4a9d24ab4a9040b34a896e1c4241ce3b4160450c40ca80943a33fef735854fcd330033b32c0e673a2a6523472a5f7d1e28ad7a4e278716de23a5012721cd41ec20a6a1ae14cc223814b6967f10cbc47d08c6b139085430600047240b
  | 6, 0, 0 => 0x471d5254463a9bd445ee5e39449b3b1f444e13b9413a471d3e489e643dee31283dbbe6403d9d70f23d26f5e73bbec20239a5329c36e518bf357534ca331ea94030481313303bfca4301010582db9e56f2c077a672c004b572bc5272429e953aa296fc3cb28fd42f228e178d026f38ee626ef917c23638a37230b45ff22c3dcec22b8301720ef7b602073c8d21f8bb96b1e67f9461e4c7e081dd60d9b1d8e6d3c1cbdbba31bc6d8851ae1ee8d19ab4ad21787c0e416149f88155bf54314fff6c312068c760f12b64d0ebc04c10e48c3a50db756f80c21a1c20aa6d6a60a51c10c08a14d7807670571059371840416219d03d0f777038b95f30155448d00f34a91
  | 6, 0, 1 => 0x90bf238790a82e3d8f94cf578d10df398adf84c18a45f63487aa691f84303c6582da131e813ebebc7dca1ef37cd3b5577b4807be7af6f0f87ab79e7c798ca41f7909107f7821bcdd7304f388707d716e70548276704e4a656f3056fe6e43ce236e3c492d6dcafb6c6cd86baa6c624cae6b471dfc6a5db38969e1a87369b81ae16956a85f6891cd6266eb9111664a4bbd61c33e0f5fb20c3c5fa8bbc65ef17c895db8eb0d5ac8c7145a832c1e5a4e7cd55a04b03f585ef01157fb54b056a504a9568f12825664d55c549a5ea6547ec6a2540e655d52b9e01e520920854ed4c4574e873f134e54c9544d124b6e4b6145574b396ea8499d92094948569747c13f12
  | 6, 0, 2 => 0xf94bcd2ff047533bea5039a3e94be93ee7d0bd87e09fa01fd59142ffd213afa2cea3ab29ca6a60feca635071c878a468c8224da0c81436adc5921f78c3467d1bc20ca62ac1819697c0f4c7dbbf2c0206bbbacd97bab7aef9ba9c16f5b87b224ab3227db0b3146863b227c4e7b0634d1aab4d77c8aacbcebbaa39d28fa7ea733fa2818573a1e65fb99f810d2c9f5edd9f9c42ea599a88fef19a3a253298e98c7e9830bc9f9806e7bc946510ea9402525393f795af9298e8c1
  | 7, 0, 0 => 0x222b54bc2215e503213198a31ff670f21fc6b6101f20523f1eaca2541eac8f051cbd45961c963e261c62189e1c3dccbc1b942f8d1b15ed0f1a48052519da058f186e5a8717fd8c331757ee5a1658a5e314b7ec9d14204f55140cc8a413db780c1323ef9f124eeaa31235d56811cb92d71167379c102cf8ee0eaae7120e7c366b0dbe82540daae1b90d7b670f0d39a8490cd71dd20c1de82f0be4a1e30afba88a0af078cb0adad52808eceb3e08c6588707ef2cfb079b03f307741efe0722b3940577d654056d15c6054f698004b8c9160479f3140399a7c902f5a99802e8d7b8029460c30245d42101c18ea00179cff0013abf3400689b2c0061559e0012498e
  | 7, 0, 1 => 0x4fe032874f614a724f2065674e196f094d9f07ca4c6e39b64c3ac65f4ada28234a8a121d488c74724699e79a46466d03461eb5ca44ed800144cc2846428db9be424c8b0c41a2181e40eb5dff403e1796402774513f77f4ea3eafa0013dd53e9a3d66ce353d5da29c3bf2c0843b8830033b87002d3abeb15b3a4fedcb39ee132c38cbff5636cea03f36bdb21a3693bafe367822fa340583703353e9c931bae4b031610d723130bc2a2eabb28c2e09f3db2c3f591f2a1d522c2916aeac2842cdf62801cb1827e5df7027b06eff26f861a326ed18b126949777262c5d4225d6dd772563c83b251e43fa24e64fa1245be5662448f51a243468602354c64222840e96
  | 7, 0, 2 => 0x78b5de8f788935837738251476e6d2ac76cec8177692f710765e6d4275f7e2c6758bceba7527d9347475989f744cb0e2743e00cf73c6c44b7362f2b0728e56a170b16ff0708248e76ed8d7206ec38f776e5ebda16d9ed3566a46a49b69f1692969a3c5776947c2836939320e686a51a467c664e667487747662c45a8660f016e6608c95d65444db16501853f64d36f7664b16f396448ce42633fcb066315f258627f6e0a61e359af60c144b66090ef54604612e65fe60abe5f7299d95f6f55d85e3f2d815cc4b33a5ab0fc545a4e452e5a47804d592da8675892ee9357ae61a15654e5e854b17a045417a15e53c7bbd252f388725221cbc051a27c9c50cb974b
  | 7, 0, 3 => 0xaa38c61ea7806ee0a64eee44a612809ea53fd973a50f7d0ea4d94ef7a4c1e25ca3fa6111a3effa3da3ab0f4ea32f9fd7a2c49fcfa10ab467a0c450e7a028c3eb9d7cc7e99c3b2ebd9b070f9899fea20e99b219a098f5892f9895744c97e5da3f97641d8395ddbb6b94f76044946e56759421213f937e1da892877edd921fe95891fd695190e1500a9034df128fee062a8ebe226b8e740dfe8cfc68328c3c0b368c3393348c05c96789ffbaf189dff521882c35fc8679a27f84eea42f844bd469832968f181bfaf708051ee147fad037c7f388c917e67c8f67d14ac867ce29d967b4055cc7aeb9cfe7aadc2d17a599ac87a3dc3e57a335d117a1e072f791b640b
  | 7, 0, 4 => 0xea1fda28e946e0d9e8bd493fe7232a01e63b320ae5967e90e33d4f18e314675bdda71012dd8b3c7fdc63e029db452987d9c1b5b3d9bfe147d92434dcd78da21ad73f9e7ed5f60b47d5cc4654d54d059ad50b8ae5d35ed437d2d0d779d10c5facce95ec23ccdd1ec1cc4995fbc82fceb1c73d515cc5df5ee9c5adb77cc4fdfea1c4eae4e4c45e2a21c40b32b3c3e16fb0c1a56ec3c03e8805c02a1fbebf2f936dbcea7960bc66be43bbab4da7bae337c4b9dbdd0eb997f245b8e4dd7db8d9cf31b865eeb0b830ab2ab759c5d9b64e11cbb5813ea1b4a0a841b439f176b3bc581db15140cfaf6d6d0eadc5af07ad77567aacf3c6e8ac63bd56aaef08c6aa40f989
  | 7, 0, 5 => 0xffa90683fd218469fd1acac1fa908f81f9a5b9ecf774fb77f2bcc234ef869ddfeb0c6303
  | 8, 0, 0 => 0x621bc06c5f58b2935c3142955b67c3ed582432125721358c562694675263f742520a2004505819f9502e411b4d1848c44ce86bb14af51b2549bfc13e4825a20047d10078473daa09467ff0094656ef3a44dd7af243fdd8d441daab3541cfcc01406fc8a23d66582834b5db36348ba9512ffc2e4e2f9864222e6794e62df9cab72d7a17192d6ece272c5892ed2a35654e283fc95b27b05bb020b5182320725e4a205bbb051ed9175b1e2364771b39a2131b1a8e271873e9a217e8ed1217b14b7816aeae64163167071498d8b11454ee7c13fd1c850e70e2710ddee03b0dbc95c10b5393c70b3a7e8c09161639070c104f05dbc6f604078e5a040051ae0078c822
  | 8, 0, 1 => 0xded012ffde0f5790dc4dfbcad8d9bdbcd7bfb85ad72d4183d62a5133d5e0eb6cd4656aafceb18427ce6ec199cd9cd97ac56af4eec4a373a3c4990ccfc13477d5c05d9284beb260a0bea3b08dbda2979fbaa7b4a0b93e86deb5ef2284b4ca33d1b427303ab330916fb2db730bb18a629caf6734fdada57ac4ace51dc8acaedbf9ab26f474a8a4dd3f9f1729c29e601a9b9b20496698fd1bc7987f1ec7977a15169777daa9953fd7e1951eab3194f5c3749288c4248f4c26df8b37bded7d507d8d78e3e7e976bd833a75bfcd3c755a8c96724b8f2e6fc977f96f83f3b86eca2f826e7a5eec6e481a5c6b833ab56b3324af6742fa2c66c7c85c62633bf1625cef1e
  | 8, 0, 2 => 0xf251d78bef3efeb5ec183406e1c7f5cde0436b29
  | 9, 0, 0 => 0xe551c875e1dd8a67df5b7332c7b62d4bbfc03c54b5e8ea739df9901f78cd44a4504176b44d01a57f4ade77e0367de3c4143e4b37021abf5d
  | 10, 0, 0 => 0xe85f3fdd
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333322222222222222222222222230303030303030303030303030303030333333333330333033303330333033303333000033330000333300003333000033333333333333333300000033000000333333333333333033333330333333303333333332323232323232323232323233333333000000003333333300000000
  | 0, 1 => 0x333300003333000033330000333333333333333333330000000000000000330000003300000033000000330000003333333330303030303030303030303033333300333333003333330033333300333333333333303033333030333330302222222222222222222222222222222233333333333333003333330033333300
  | 0, 2 => 0x3333333333330000333300003333000033333333333030303330303033303030333333333300330033003300330033003333333300000000000000003333333311111111111111111111111111111111003300330033003300330033003300333333333333333333333333330000000033003300330033003300330033003300
  | 0, 3 => 0x3333332233333322333300003333000000000000000000000033003300330033333333333333333333330000333300003333333333333333330033003300330033333333323232323030303030303030000000000000000000000000333333330000000003030303030303030303030300000000003300330033003300330033
  | 0, 4 => 0x3333333333333030303030303030303033330000330000003300000033000000330033003300000033000000330000003333333333333300333300003333000000000000000033330000333300003333222222222222222222222222000000003232323232323232323232323232323233303330333030303330303033303030
  | 0, 5 => 0x33003300330033003333333333333333332222222222222222333333303333333032323230323232300000001100000011000033330000333300000000030303030303030300000000333333333232323232323232303030303333333333330000330033003300000033223322332233223322332233223322
  | 0, 6 => 0x3333333333003300222222222200220033332222333322223333222233332222333333332222222233333333222222220000000000110011003300330033003333333333333333223333330033333300333333333333222233330000333300003333333332323232323232320000000000000000333333333333333300000000
  | 0, 7 => 0x3333333333003300333322223300220033330000333333333300000033003300333333333333333333332222000000003333333333333333332233223322332233333333330033003333333333003300333333330000000033003300000000003333333333333300330033003300330033333333000000000000000000000000
  | 0, 8 => 0x3333333333333330303030303030303033332222333322220000000000000000333333330000000033330000000000003333333300000000333333000000000030303030303030303030303033333333333333333333000033333300333300001111111111111111111111110000000033333333333300003333333333330000
  | 0, 9 => 0x333333330000000033333333333322222222222222222222333333333333332222222222222222220000000033333333000000003333333300000000000000003333333333333333000033330000333300003333000033002222222222222222222222223333333333333333333333003333333333333300
  | 0, 10 => 0x3333333300000000332233220000000033333333330033003322332233003300333333333333330033223322332233003333333333223322330033003300330000000011000000110033003300330033333333330000000022222222000000000000000000000000000033330000333333333333000000003333333333333333
  | 0, 11 => 0x3333333333333333000000003333333300000000333333330000000000000000000000330000003300000033000000333333333333333333333333333300330033333333330033000000000000000000333333003333330000000000000000000033003300330033003300220033002233333333333300003333222233330000
  | 0, 12 => 0x3333333333003300333300003300000033333333330000003300000033000000333333333333222233333333000000000000000033333333333333333333333333333333222222220000000000000000333333333333333333333300333333003232323232323232323232303232323033333333333300000000000000000000
  | 0, 13 => 0x3333000033330033333300003333003300000000111111111111111111111111333333333300330033333300330033003333330033333300333333000000000030303030303030303030303000000000333332323333323230303030303030303333333333333030323232323232303033003300333333333300330033003300
  | 0, 14 => 0x3322332200000000332233220000000033333333333333333333222233332222333333333333333333333333222222223333000033330000333300333333003333333322333333223333332233333322333300003333000033331111333311113333332233003300333333223300330033003300333333333300330033333333
  | 0, 15 => 0x3322332233223322000000000000000033333300000000003333330000000000222222222222222233333333333333330011001100110011001100110011001133332222333322223300220033002200000000001111111100000000111111110000000000000000111111111111111133003300330033003333333333333333
  | 1, 0 => 0x3333222200000000333322220000000033333333333333333333330000000000333333333333000022222222222200000000000033333333003300333333333300000000000000003333330033333300333333333333333333333333333300002222222222222222222222002222220033330000333333333333000033333333
  | 1, 1 => 0x3333330033333300222222002222220033333333333322223333333333332222000000000000000000000033000000332222222233333333222222223333333333333330333333303030303030303030333333330000000033332222000000000000000000003333000000000000333322222222333333332222222222222222
  | 1, 2 => 0x3333333333223322333333333322332233333333333333000000000000000000333300003333000033330000333333333333333333333300333333330000000033323332333233323030303030303030333300003333000033333333333333333333333333333333332233220000000033333322333333222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x30201004
  | 4, 0, 0 => 0x3020c0009503010c000b50e0201000d503080c00095030c07000b5030a05000950308070006503050100045
  | 5, 0, 0 => 0xe020c000d0960e021500042160011170c091250e1707002010600001f06091e51d1c07000b06600010c04101a500111b04091250e010c000b0d6000c10090f1a5001104091219500111706091850e17161500096001404060912500110c041312500110c07100f5
  | 5, 0, 1 => 0x112a0c041051d290028060960011010c041250e0807000d06600110c09120f500110c04221250e050100040d60011270409125030c0700041060e0807002606600110a01041050e080c002509600110c040918500240006091e500110710062350011041022195
  | 5, 0, 2 => 0x1404100613500041009191a503010c00041060011310c04105000c0410131a500111707061251d1c0c000b0960e0c07000b0d60004060912305001d0006092f52e0e002d0d096001c0006092c51d1c0800060960e160100041060e0a05000d09600110410092b5
  | 5, 0, 3 => 0xe0201000410600110410131950e160700041060e080c000d096
  | 6, 0, 0 => 0xe003e0410060973d1c00041006097000e150006092360e1b000b04100973c0e3b3a040609700001d3900060951d1c00380b060970e37003604100670e080c0004100971d1c35000b0609700110e170609126000e010c00100f600111d0c0410096000e000406093460e3332001006097000e000406092f6
  | 6, 0, 1 => 0xe40450609126110e070b04100671c0e3b440406097000e000410431361d1c070004100671d1c420010060970000111715060951c0e0c000b04097000e0004064112600110e0406091861d1c4000280609700000c0410091a50e010c0004100d7000e000609122360e150c000b040970e3f00041006097
  | 6, 0, 2 => 0x38041006131a6000e1006094c2360e02150004060970000100609234b6001d39001006096000e001006094a6000e000406491261d1c48000b060970000140410060950000110c04101351d0e07000b10067000e170700061260e47000b0410097002e004604061261c0e423b0406097001138100609236
  | 6, 0, 3 => 0xe070406124c61d0e0815000609700111c1710060960007000406124b60000111b0410095000e4e000406126110e081504060970e4d000b0410067001117151006096000e0c001009236000e0700040618600001c001f06095001107380406126000e041006414c600001104100919500110e0c0409126
  | 6, 0, 4 => 0xe35520406126000046100609516000e070006120f6000e0c0700041260e08150004210670000110c04091250e37000410210670011050c04100960e32000b10060970e170c0010250970e1507000426067000011150c040950e010c000b041070050040609124f6000e00044309126001d00460609126
  | 6, 0, 5 => 0x11380406131260e5800042810067000e00041013196110e080410060971c0e3b570406097001c001f04060960e08150700040670e020c0004100971c0e560004060970e5500041006097000e540006090f6000e050100041060038040609121a6001d1c000b06136000e00040609536000e17000613126
  | 6, 0, 6 => 0x5c1d1c000b060970000110c0410225110e150b04060971d1c150004060971d3c1c000b06097111d1c000b0609700001127041009500115b1006090f61d0e0800100609700040613124c4b6000e0004061318600005a1006095160011150c0410096000e00040609596111c170410060971d1c003a0b06097
  | 6, 0, 7 => 0x1c000b0609516000e000409121960e0c070004100d7001117380609126001d29001006096001d600006091260e0807000410067000e0c00041312600111d070410066000011010c04105000e0613120f4c6005f040609125e600000613120f4b61d0e15000b06097001d1c0006095d60e58000b1006097
  | 6, 0, 8 => 0xe1715660006097000e170c00091262e0e002d0410097110e0c0b0410097000e1b0004091261d1c0c000410097001d1c0b06094c6000e170609124c6000e650406091260060001006095160011040609126460017000609124b60e1507000b040670e0a05000410097002e6300040612600620e000410616
  | 6, 0, 9 => 0xc000409124b60e0c07000b04107000e006a040912600110c0b04100960e6900041006097000609120f4c4b600110c0004091260011380609120f600110c3804091260011380406221260000041006093050e081715000609700110e0704061260011630406091260e000b0468060970e6700361006097
  | 6, 0, 10 => 0x110c07041051d1c3b3a04060970011150704100660e33000410060970e1715000b060970e08150c0004097000e0c0009120f6000e000406126e61d1c2e000b06097000011150704065000e270004091261c0e6d0004060970e006c04106b097000e0c0409124c6
  | 7, 0, 0 => 0x1d0e000b1006094c80000041006095d4b7000e000b0406091e7002e041006094c4b7000e701006090f4c72e0e37000410060982e0e00041006091e8110e380b041006098000e3b1006090f4c70e000b041006095e8000e0800041006097111c2e00041006098000e006f04100609700000e320010060961d1c0038041006098003b001006090f4b7
  | 7, 0, 1 => 0x1d0e00040613127001c000b0406094b7000e73041006094c7000e0072041006097000e00381006130f7000e4000100609517000e0071041006097000e00701006090f700110e000410064171d0e00380b1006098000e1700380609127110e000b041006228000e041006095d4c71d0e35000b1006098000e001006130f4c71c0e0045041006098
  | 7, 0, 2 => 0x3c0e00041006094c8000e403b041006137006200041006094b762760e00041006098002e0e1006090f4c7761d0e40001006098000e000406091264700110e3a041006097110e400428100609800750e001006090f7002e001006090f4b7000e00041006131a7000e36042810064c7001c0e0b0406094c7000e0074041006097000e15000b0406097
  | 7, 0, 3 => 0x110e480b041006098005f0e001006090f70000040609124c4b71d0e0044041006098000e0004060912797000e00380406091870000781006090f4b7000004771006094b700110038040609127005c0e3a041006097000e000410061351700110e3b041006137005f0e1006090f4c71d0e4000281006098621c0e3b00040609800620e041006094c7
  | 7, 0, 4 => 0x1c0e00042806094c8001d0e041006134c7000e00781006090f7000b041006094c4b7002e0e042810064c7000038040609124b7002e0e00360406127000e35040609124c7001d00041006134b7000e48000410061370000110e150406096000e32000410060970e0700380b0410068000e00040609127a7003500040609124b70011380b041006097
  | 7, 0, 5 => 0x7e041006094b7000e0a0c00041009700000e00100609236000e00380609120f7000e0c00380409127000e1700100609237000e35000609120f7000004067d09124b7000e0700040609127000e000609120f4c7000e00771006090f7000e041006097c4c7000e63000406091271d0e48000b1006098000e38040609124c71c0e007b041006098
  | 7, 0, 6 => 0x1c0e00730b04060980e08150038040609800110e80041006097001c0e3b3a040609700000e3b3a040609600002e00047f10066000e0052040609127001d1c4000100609700000e00041006416000e0c000b041009700000e001f1006096000e00040609121a7000e001006097c0f7000e0004067d091272e0e00041006095d8000e041006094c797
  | 7, 0, 7 => 0xe08000b041006098000e5800041006097001d00040609124b7001d1c0004100613700000e0700040612600000e00041006496622e0e0004100609800110e00040613127001d0e00360609127821d0e00361006098000e400004061312700000e15070004066000e000406091251700620e0004100681700110e150410060971c2e0e000b0406098
  | 7, 0, 8 => 0x4000041006134b7760e0004100609518000e000410060923700001107380410066000e0036047710067000e0036100609517001d0e000b10061371c0e0004100609848000052041006094b7000e00040613124b70000041006094b8370000110e0c041009600000e24001006096001d0e17001006097001d0e040609124c7001d0e15000406097
  | 7, 0, 9 => 0x111d1c00041006098000007000410064b600110e041006134c700111d38041006097001d0e361006094c7000e4004701006097000e041006134c5e7000e8500041006097001100041006134b700000e4e000410066000e40041006134c72e0e3b00360410068000e041006094c517000e001f0410060971d1c003a0410060981c0e0052041006098
  | 7, 0, 10 => 0x1d0e1500041006098111d0e000b1006098000e041006134c4b75c1d1c00041006098001c0e0700041006700110e3b1006090f7000050041006094f600000e000410430960e080038041006098001d041006094c4b75f0e000b04100609800001d0046100609600000e070410064c60000115b041006096000e15070004100671d3c1c00041006098
  | 7, 0, 11 => 0x1d0e6d00041006098000e005204281006700000e35520410066000e240004100609700000e040613124c6000e04681006094c70e1500380b040609800000e15000406136001d1c0004280609700000e0c070004106002e0e35000406127000000040613124b6005c0e00041006137110e006c041006098000000110c041009500860e00041006097
  | 7, 0, 12 => 0x1d1c0e000b060971d0e008a041006098821d0e000b1006098001d0e0c0004100973c0e400004100609800001d005a1006096000e00046810060973c0e003a0410060982e0e5800041006098001d0e001006095d7000038041006091a61d0e000b1006094b8000e00041006138970000041006134b4f7000e04100688094c71c0e0087041006098
  | 7, 0, 13 => 0x1d1c041006094c700110e35040609127000e00041006098d72e0e00042810064c800110e040609124c70000041006134c4b6000e040609124c5e7001100040609124b75c3c0e00041006098000e04068c09124c7000011380410061361d0e004536100609800000e008b0410096001c00041006095171d0e3b0036100609800000e000613120f6
  | 7, 0, 14 => 0x5f041006095e600110e000609120f70e63000b04100609800110e0004062212700000e17150006096761d0e000b1006098000e040609124c4b7001c0e3b0004061372e0e008f041006098000e1500041006137000e8e000406091271d0e000470100609800110e38040609127000e00040609125e7000e0004068c09127000e4200041006097
  | 7, 0, 15 => 0x2e0e00730b0410068620e480004100609800003a041006094b7000e000609120f4b70e0c00380b041009800820e0004060912700000e0c000410136005000040609124b7000e00040609128970000040609124b4f7000410068c094c4b7621d0e0036100609800001d1c000b0609600000e1700060912600000e009004100660e07000b041006098
  | 7, 1, 0 => 0xe67000410060970000040609124c4b6000015000406094b6000e003a1006090f7000e070038040612700002e630004100661c0e00042806091e80000113804060912600000e00041009196003c0e041006094c7000e50000406091270e00520b041006098000e00040609124f70000111538040609600001d6000100609600910e00041006097
  | 7, 1, 1 => 0xe00950410060971d1c2e00041006098000e00041006135d700110e520410060971d0e00450b100609800000e9404100609600000e1b00041009600000e00049310096003c0e001006090f7000e07000b0410067000e004604060912700000e6504100609600000e150406094c6000e1715001006097001c009204100609700001104100609646
  | 7, 1, 2 => 0x1500041006094b700620e000410061370004281006094c4b70e96000b041006098000036040609124b7000080041006094b70000110e0704100660000116304100609600000e0c0004091260080041006094c4b70011153804100609700000e0609120f4c600000e150c0004096000e042810068c4c70000000609120f4b6000e1700040609127
  | 7, 1, 3 => 0xe5b001006090f7001c0e3b0006090f700000e0c0410094c6000e150c00041009700000c000410094b6000e0b041006134c72e0e35000b041006800000b041006134b70e00440b0410060980e1715000410060980000110c0004100960000110c380410096000e15041006094c7000e081500040609700001138041006226000e36040609124c7
  | 7, 1, 4 => 0x110e350b0410060981d1c350004100609800000e010c0004106002e0e000609120f70e0815000410060980000041006134c4b700000e000410066e6000e00047806091e700000e27000410096
  | 8, 0, 0 => 0x1c0e000b040609700110e40041006097005f0e041006094c71c2e0e00041006098000e0073041006097000e00041006095d70e000b041006094b8002e0e041006094c700750e00041006097002e00041006094b7000e3b001006090f7000e0045041006097000e0038041006137110e000b041006098000e0004701006097000e00041006134c7
  | 8, 0, 1 => 0xb041006094b7002e0e00042810067000e3500040609127000e00040609124c7000e1500380406097000e0004771006097000e0004781006097621c0e0004100609800620e00041006097000e6000041006097001d0e40001006097002e0e001006090f7005f0e000410060970e3b0036041006098000e0036042810067000004781006094b7
  | 8, 0, 2 => 0xe0004281006094c8000038041006094b7000e35041006094c7111d0e00041006098000e00041006097a7003500041006094b70000041006094c4b7000e007e041006097000e000410060979700110038041006097000e0004100609647000e00041006097c7000e0b041006094c7000e0038040609127001d0e000410061372e0e3b00041006098
  | 8, 0, 3 => 0xe00730b041006098000e0052041006097000e00041006091a7000e000410067d097001d0e00040609127000e0c00380410097821d0e0004100609800000410067d094b7000e07000410060971c0e00380410060981d0e00041006094b81c0e3500041006098000e63000410060971c0e00041006094c8000e38041006094c70e150038041006098
  | 8, 0, 4 => 0x1d1c0e000410060982e0e00041006094c81d0e0004281006098000e00041006134b7001d0e041006094c7001d00041006094b7000e4800041006097761d0e00041006098620e000b04100609800000e0700041006600110e00041006137001d0e00361006097000e4000041006137000e0004100609517000e403b0410060972e0e000b041006098
  | 8, 0, 5 => 0xe40041006094c7004000041006094b7000e00040609124b70e00380b0410060980e35000b0410060980e000b041006094c8001d1c000410060971d0e004504100609800000e041006134c600110e00040609127002e0e35000410067000000041006134b61d0e3b00041006098000e97000410060972e0e005204100609800000e00040613126
  | 8, 0, 6 => 0xe15000406096000000040609124b6005c0e000410060970e48000b04100609800110e00041006227000e041006094c4b7003c0e0004100609700110e38041006097000e00041006095e7000e000410068c097110e000428100609800110e3504100609700110e041006094c7000e041006094c5e7001100041006094b7000e0410068c094c7
  | 8, 0, 7 => 0xe04281006094c7000e0036040609127000004281006094b70000041006094c4b6000e00047f10060971c0e00041006091e8000e0700380410067000e80041006094c70000113804100609600000e000609120f6000e5000041006097000e00041006094f7005000041006094b7000e00041006098970000041006094b4f700000e040609124c6
  | 8, 0, 8 => 0xe005a04100609700000e0c000410096000e000b041006137112e0e00041006098000e1500041006097
  | 9, 0, 0 => 0xe0004281006097000e041006094c60000041006094b6000e000406091260e00041006094b7110e00041006097000e000410061361d0e000410060970e00380410060970e35000410060970e00041006094c70e000b0410060972e0e000410060970e3b00041006097
  | 10, 0, 0 => 0xe00041006096
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e71ce3990000000007e0fc1e0000001e07e0fffe000001e007ff000000003e0000000000000001fe07fffffe00000001e7fcff9f000001fff8000000
  | 0, 1 => 0x3e1ff800ffff00003e000000000000000000000000000000000007e0fc1e000001fe07ffffe0000001e007fffc1e00000001e71ce399000001fe07ffffe0
  | 0, 2 => 0x1e007ff00000000000007e0fc1e0000001e0000ffe00000000007ffffff00003ffe18e31c6600003fe1ffff001f00003ffff80000000000001e0000ffe0
  | 0, 3 => 0x1e007ff0000000001e1ffff001f00003fe007ff000000003e1e0000ffe00000000007e0fc1e0000000007ffffff00003ffff81f03e100003fe1ffff001f
  | 0, 4 => 0x7e0fc1e00000000000000000000000000000000000001e007ff000000003e1ff800ffff00000001e000000000000001e7fcff9f0000000007e0fc1e
  | 0, 5 => 0x3fe1ffff001f00003e01e71ce3990000000007fcff9e00003e1ff800ffff00003ffff800000000000001e7e0fc1e0000001e000000000000001fe71cfff9
  | 0, 6 => 0x1e000e380000001e1e7ffe399000001ffff1ce39900003fe1ffff001f000001fe07ffffe0000001e007ff000000000001e000000000003ffff8000000
  | 0, 7 => 0x1e1e000e38000003e000000ffe000003fe1e000000000003e1fe71cfff9000001fff800ffe00000001e000000000000001e0000ffe00000000000000000
  | 0, 8 => 0x7e0fc1e0000000000000000000001e000000000000001fe000000000000000007ffffff000001fe07ff000000003ffe18000000000001ffffff0000
  | 0, 9 => 0x1fff800000000000001e71ce39900000001e71ce39900003e0007ffffff000001ffffffffff00003e1ff800ffe000000001e7ffffff000001ffffffffe0
  | 0, 10 => 0x1fe00000000000001fe000ffe00000001fe71cffe00000001e0000ffe000003fe1ffff001f00000001e00000000000001ff800ffff000001ffffffffff
  | 0, 11 => 0x3e0007ffffff00003e000000000000003e01f800001f00003ffff800ffe00000000000000000000000000000000000003fe1e7ff0019000001e1e7ff0000
  | 0, 12 => 0x1e0000000000000000000000000000001fff800000000003fffffffffff000000000000000000003ffe07ffffe00000000007fcff9e0000000000000000
  | 0, 13 => 0x3fe007ff001f00003ffe18e31c66000001fe0000ffe0000001fe0000000000000000000000000000000007e0fc1e00000001e7fcfc1e00003e1e0000ffe0
  | 0, 14 => 0x1fe000000000003fe1e7ffe39900003fffff1ce399000001e1ffff001f000001ffe7fffff9000001fe1fff1c66000001ffe000ffe000003e1e07ffffff
  | 0, 15 => 0x1fe00000000000001ffffffffff00003fe018e30006000000000000e38000003e0000e31c66000001fe18e31c66000001ffffffffff
  | 1, 0 => 0x1e1e000000000003ffe0000000000000001e71c000000003fe1ffffffff000001fe07ffffe000003fffffff000000000000071ce38000003fe007ffffff
  | 1, 1 => 0x71ce380000001ffffffe39900000001f800001f00003e01e7ffffff0000000007e0fc1e000001e1e000000000003e000000ffff00003e01e71ce399
  | 1, 2 => 0x1ffff1cfff90000000000000000000001e007ffffff000001fff80000000000000007e0fc1e000001ffffffffff00003e1fe000000000000001e71ce399
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2333f71ce399000004442fe0fc1e00002ddf7fe5fffe000011e887ff24a000003f9915b7b6f500003dfffffffffe00002777fffcff9f000021fffa48490a
  | 0, 1 => 0x2e177800db5f00003f111492925500000088012524a0000025553fe0fc1e000019fec7ffffe0000035fdbffffcbe00000223e71ce399000039ffd7ffffe0
  | 0, 2 => 0x31f997ff24a0000025dd3fe5fcbe0000299f5125ffe000002111112524a000003ddc18e31c6600003761beda001f00003ffffedadb5f0000089e4125ffe0
  | 0, 3 => 0x1bf987ffb6f100000060aa48000a00003ff997ffb6f500003f9f55b7fff5000027553ff0fe1f00000000012524a000001aaac01f03e100001660aeda001f
  | 0, 4 => 0x35553ff2fc1e00000188012524a000000098012524a0000039f997ffb6e000000e066800db5f00000223e618c31900000667effcff9f000004dc2fe5fcbe
  | 0, 5 => 0x660aa48001f00003f33f79ef3dd00001d76effeffde000024067800490e00001aaac01a034100002777fff8ff1f0000319f55b76da000000abfe73dfff9
  | 0, 6 => 0x2933f30cf3c8000013ebe7ffe7b9000023ffff5ceb9b00001460aaca000e00003bffd7fffff1000033f997ffa6b100002777fed8db1f00001eeeeedadb5f
  | 0, 7 => 0x29fbf36df7e800001f8805b7b6f500003ffbf6dad35d00003fbff7bffffd000029fffb6dffea0000219f500049000000399f55b7ffe00000211110000000
  | 0, 8 => 0x3d553ff2fe5e0000130104928211000021f992480000000021ffd2484900000004442fe5fcbe000031ffd7ff6da000003ddc18c21846000031ffffff6daa
  | 0, 9 => 0xeeea48490a00003333f79ee39900003b33f79ef3d900001e0005b7b6f5000000eeeb6d6daa00002e177800db5f00000223e73de7b9000039ffffffffea
  | 0, 10 => 0x21bff2084908000029bff32dffe8000039bff7bfffe800002b9f5535fff100002460ba48000e00002133f2084108000000066800490a000021fffb6d6daa
  | 0, 11 => 0x3f1115b7b6f500001e0004929255000026013800001f00003fffffffffff0000291110009240000019100492924000003761b6da001d000031fbf7ff65a8
  | 0, 12 => 0x29f9936db6e000002199112524a0000033fffedacb1b00001eeeefffffff000023111410821100003fffd7fffff500000667effcff9f0000311114920000
  | 0, 13 => 0x17e887ff24b500001ccc08e31c66000029ffd36dffe0000019fec6dadb40000004442ec0d81e000017452ff2fe1f00003577fffefd9e00001e9e45b7fff5
  | 0, 14 => 0xbfe208490800003ffbf7fff7fd00003fffffdefbdf000011e8afff24aa00001bffe7fffff9000011ec8fff2ca2000009ffe36dffe800001e9e45b7fff5
  | 0, 15 => 0xa1104109251000001fec2484900000002efef7defbb0000354018c200060000138b45b7e7b100001c0000a31464000000cc08610c22000008feeb6dffea
  | 1, 0 => 0x1ebe248410800003fffd6dadb5500003133f79e618800001e60afffb6ff000000eec36d6da000003fffffffffff00000223c71ce39100001fe887ffb6f5
  | 1, 1 => 0x1932c79ef3c0000033ffffffefbb000000002800000a00001e23e7bff7fd00001d542ff2fe5e000021fbf248410800000e000000925500001e23e79ef3dd
  | 1, 2 => 0x2bffff7dfffb0000391114929240000011e887ff24a0000039fffedadb4a00000e552ff0fe5f000011eeefff6daa00003fbff69adb5d00001b33e79ef3d9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 152 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wd_0 : ∀ i, 0 ≤ i → i < 128 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 128 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wd_128 : ∀ i, 128 ≤ i → i < 152 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 128 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 152 → wireDOK i = true := (range_split wd_0 wd_128)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 152 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 152 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 128
  | 6 => 837
  | 7 => 2061
  | 8 => 476
  | 9 => 20
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd1d94955963d355950e264fc1df49c98
  | 5, 0, 0 => 0x5f3bc20b5ee4ffe0593d1163525d528b5229dfc550200f844ff61ab04f12d3074edf08d64e4a02844b7d60a0490cdde647183881469ce3f4468168b6435100d64043ed0c3fbb41863f02ce423cde1f013cd7bfa6384dec9037773d6137021f3636d99bb0353d0c8c32dbc154300393af2d7101c62d24879b2abca140296fc3cb293d074926b7478024caa74022ab08112294d7c81e9b369b1e6a14ff1cb6b2b01bb43e231b04793d1a567de3177415a51578af201482046c1283d5c00fc3f02a0e7b36d40d7387710d2649e30c21a1c20aa2987b08701c630859da32071fa75c0706739d06bc7fe606a0aee1059fec4c032c79d400fb9599008f946300505e28
  | 5, 0, 1 => 0xfd8364c0f9e863fbf7834ea4f6d895d7f1cbe492f1a99d79ec4f94e9eba07297ea966bdbe892a974e4dc96e9dbbc6c28d3705dddd2d7b451d07c77bece7024b0c8aea41ec86a8108c793c84dc477d507c41e65bdc1e73090bfdfbc82bf9e6388bb5e0f49b60d4618b3227db0ad4f6551ac2da342a3be47e1a2ec892aa1b5af219f9425519f921af49eb620e49e5402f49a07eda498b25c1c98833513982491b1981569db95193b7091ed058f900143488ceb90d88bfc39918858e6b6867025d881e6ce57813ebebc8093dabf7f5979cf7dc075077dba44ab7c31e6d8787a32fd73ef212b7362f2b07206e33870b2b92070ae200668bccdf266945cd25f78eaba
  | 6, 0, 0 => 0x10c8565d0f043ad10e94c4160e6df3b30ddf5c770d90cf690d4028ac0d3f0b740d17bf3e0ceed0460ce898350cce73650cbf489a0b6a40f00abe152e0a7c35f90a6c04550a5dd4c50a3dfe9909671b7f09620c140960e19509605e800922258408f3f03408bd5c9908915f1a088dd8b40866789e08472570083bfdf9082b75ef074c991f06fc586806f07e6806dd4ef906758753066f4f63065268b105fdcad205cd7a60057cae5d057b8ef705795926056523f5054c78660549a85f04b2ced803ed382e03eb51dd03dd61a1039e1886038fc06303046ddf03003d7602edefb702d4638c02476a7c0245cdb001c18ea001bc61da017f1d3701658d4800969d50
  | 6, 0, 1 => 0x1fd0bbd61fc93da61fc3134d1fa89b221f735d231ecee2581e34bf151e21d91b1e04a1e61de8fb6e1dc8bbd91d91bb261d7e10591d4b8f6c1d40fc181d1323e51ce919bb1ce2c7891ce1c49c1cb731c71c88f5111c238b241be282f61b6d78911b59387d1b49fed21b49adf21b1a8e271ad5914f1ac9de101a8cafa219f7e44c19c567eb183daf2b183cf90517ce637917cb4bff17a748621751ec4c1732f506171fe044170b274416eb6e5d16aeae64169094b0165637f31648487a16357c5115fe94d115d9fdec1581a0e31564725d154993c31521e54114c8495c14009db613f175e013b3651c134e410b132e2b2a12b7d44212596c861253af8411ed33da
  | 6, 0, 2 => 0x2e0adc332db7ff7a2d8a5df02d6ece272d484c282d025e982ce83d422cb942922c9681032c47a6862be4f0c52bc60e792bb22e0c2b45665c2b1f3a7f2b1384ea2b0846bb2a9bb0f429e8d7be29e154c029bc895f29a519ce296cf907291194d928fc18732896404c28634bac27681df4275df251275a34b7272498f9271c46dc270af74a26dcacdc26c98c3026b2416c26a44155267acc5d267405cb263f3c17263411f925cc9f2125babb7d25ac13a1253d8cdc24ea55ed24e64fa124b2dcdb24a3f26d248f7d9f2488e015247322982424aae123b288a32396f09f22df069322dcca8722bf60b022a957c12252d30b21c4d45f217493a8215c696f1fe0f4dd
  | 6, 0, 3 => 0x3bd7fd033bcc58663b39675f3b1dbcee3b07389a3aee498b3ad744013ab72e203aa97bd03a8d0c1b3a3bea243a20faca392dd6cc392b06ea3911d44338f63f7438e68e5b38d010333893e24f388049c7386a0a2a38027b2d379bf9a3377b13bf374de109373a1b4e3723a7a637021ea936ccda0036bdb21a36a7b8093698152235710b0e3531bbda3488039c3463018a34538a9f3438d325342a61243402193833ecc50733d74e85339671fd3389028e3387eb5e336b4e773358b21c332853473324531232eef3d9327f2f40324c97d5324a75e031a849ef318c9f7e3163a99d3135975a30e6c21e308f8bea30435edc3014ebfc2fd2f2cf2f8bcf792eceaa4c
  | 6, 0, 4 => 0x4be227f34b99ac754b5ae3c24ac3ef274a8408974a75f5bc4a5a978f4a2d44ff49efbbc749a76360498d590249202e7f4910245748be6ebb4885a0de47aa54934756b64d46cb838c46a2da31469f64b5461ed60745ec844045a55f57452fa3d7450455cc44cd51ff4495a0f14459afd0441e298b43a9af44436a6d0b4331775642f8446042bef43c429b7940428aa8c8427e52c741db109940f8a8e840f1809a40ed792040cf220f40562cbd403798bb3ffc3b923fcd05523fc4b78d3f5345c43f46c9ee3f00054b3ee3182c3ec2d94a3ec2a9b03eb03d313e99b5793dc6863e3dbb7e943d66ce353d42a0583cb970b73cac5cbd3c43598c3c34f5113c104cb0
  | 6, 0, 5 => 0x60b36326608959086055d3925f9a02c45f4c02205f2227535ec2983b5e9893965e4135535e1ac3a65df29e405dd1507b5dbeb6645d672e405d21e1dc5d03d6625be3c2855bcf3d815ba49aa75b7e32895b75d6a85b6b5b5e5b678f445b61a4395ac3c90658df8d0458ba0023588685ff5811bdb157871d9057457f5156f53a2b56b078ff5647111e54ec0132534c744d5317182b52fe68dc52f3887252ac15785223d41d51da3dee51be36b8518f6dd35108019250ec552f50c55afb50bcc52c503769894fff133c4ffac4a14fe6110a4f9520204f4c69e24f3073494eb3c0564deaa1174d9f07ca4d8b9b064d061fcc4c84dcfb4c71d2fc4c6e39b64c0f7037
  | 6, 0, 6 => 0x70557b486fb590746f762d506f6201d76f13fa876ed960756ea623be6e741f736e481a5c6e34b1f56e3458696df7f0c76de749f46d7b94d16d607e956d257ee16cf4161b6cb4abe16c6c5d1f6c55d7356c240c896c0741746bdee01e6ba972556b6470b16b4b79536b3324af6a080c6e694cb2b7685d009c67d1cbde67a23886679cf97e6783236a677c7e9c675cbcf66748774765444db1651f8ce66500c46464f1584964d26d326471620d63c9269c638f87e9636fb3b3631865706315f25862fddc1e62e7d32f62c6b06d62c0ca836278d7916277de2e624cbaa861fe0d9861ecd33b61e89c2e61e359af61a387de6152d627613e8c4d612e040660ed9c7e
  | 6, 0, 7 => 0x85b8447284f7ef4884483cb2842fa91d840b29be834a3e3782fbb36182b39c4e82ac384b827cbae68279e08081aa8086818d81a980cc996280ac28468043d890801b3e557fa6c72c7f6c8cfe7f2869517ed293cc7e1442247d507d8d7cd7a19e7c504fd27c43d3aa7c3379197c1012b67bd3acb77ab71f427a2da12b79192f9b7866046877e613807754b7ce76c9ae4476bc972f769c63ba764e59b775f7e2c675d8d84775c4700075add5be7513f8c77500423874c9e3af74b2dbd17479a2f873fa27cd739d8266736a63bf72d6757472a9b273729fb8c372660e567225785d7212e38771f1425f719ae2dc7171cb8070ab160a70aa2dea707d8806706091d9
  | 6, 0, 8 => 0x9e7622439e5799819d576ba19d41c6839c9427909bd5824c9bceacb79b5f70a29a9f05f79a429b7199608cc5994acf0c98b8525997c0843c9777daa99657469a95d0748395ad16f594f5c3749330642a92fa91879284216e924e895291fe306b9151faa29109ab8d90df79c990d821d890ae4cf590abc350906b511d8fc4e9ab8f9e4cb88f43a9a08f388a618eb908988e51a0658e3db40b8e26ff9a8ded752b8dcfe8d38dc265098d720a898d4faaa98d2b0be08ca633fc8c6b88228be92e248b9ffc2f8a17f355894f9376892dab328913da5288caba818899954187d1311c87ca9c0987a78487878402c58742bf51873d6f6486d6fb1486a6afee86939050
  | 6, 0, 9 => 0xb6daf75fb6ac37b0b62bc6c2b5ef2284b59d7d5cb572c075b46232d0b450708db43ae356b41f0fc3b40b4156b3b3545db3a73dd2b3437c2eb2e06a2cb2921e35b1df6b19b12dc0e6b1228783b1041230b0d81063b0c24976b001fd96af7316f0aeffc3b6aed2cefbae2c66a6ae1ef2cbad9c2becad4f0132ac9432dbabe4eedcabe0d8deab5e539fab3608e7aaef08c6aacf8b59aacf2a20a8d73f8da8c5f127a8c5a506a86107d6a84d7424a5e271b2a4cadfb8a46d5350a3429b64a2eb01e4a29974f3a1e8223aa1e75e27a195df28a1122c59a10ab467a106e48ea0a6b345a08a9a6da0750bd5a05ba3ad9f9575739f41fe0a9f35b1789f34d3b79e8680db
  | 6, 0, 10 => 0xca260e89ca1840d9c9cd0acec95c2e64c8d64263c8166fa1c799be8ac7596ca5c727aa40c68b5e83c66c16ccc5f34202c59124fac46291b2c42d8d8ac40715d7c3712acdc3579670c2bfa612c297d39dc172427bc1466fbbc13ac855c13477d5c104d346c0bb9be6c05d9284bfe777dfbfb98e09bfa201f1bf3af709bf2d0cdbbeb260a0be3984b1bda8d46cbd98995ebd413317bcf78ccdbccee15cbc66be43bc2a51d4bbe4d9e4bbac7474bae6cbd8baa05395ba75f867ba3253ffb9ee6a36b9d1225cb9ba394ab9a86a48b9a83a9fb9a02ae7b989adccb95d0e94b8f95f86b8adddf7b873a74bb7eb670fb7c45948b77c458fb759c5d9b73abb5ab7265313
  | 6, 0, 11 => 0xdefaaf95dec2ed06debcbcaade83003fde2de6b4dd0dd2d7dc00e90adbdf1905dbcaafc3dbc1de82db2c3062daf2016cdabf031cdaaa797dda9715e1da809fe3d9bfe147d9b09651d97caafcd8dccc65d8d9bdbcd8d9a765d8c7deb0d8776ab6d85561e4d8314477d81f5433d8055852d7a71137d63cd9c7d5e22ab3d5cb29d9d5a18c08d591f957d5191d68d48fbd98d47a2d4fd4656aafd420707ad3d27004d3bd3711d3704e54d2d0d779d20da663d1d3a000d17ea950d0e54b73d0e44f14d0c7525fd04ddb3cd0398d30ceb18427cea9f7fcce48f141ce395e90ce05ebcacda4da44cd420c88cca35c41cc9f32d6cbd226b5cb2ea7c3caf98a7dcabb14db
  | 6, 0, 12 => 0xfd77ed07fd1acac1fc3fec1dfc352bf3fc3151a3fbd528effb17c69afb0a65a3fb0968c7fadcc85efa1013f4f9d7844cf99c810cf9961bb8f917e1daf8e6f8ccf8bf2800f83b3a89f699154bf5c1c493f56707a0f4fc46e7f4e9b74ff4b60b64f416fe16f31c5cb6f2f19397f096b812f03e5cddefb95673ef801d98ef3efeb5ef1fa63bee264621ee1c633aed80177ded3dcd9ced373f3eed1e0a0aec9314cfec3b0cbeec1d935fec092b18eba6066cea3fac35e9b8f589e923ef37e920f593e85f3fdde734f568e6c2431ee68eb7b9e49528b1e48aad8de24136bbe2330a7be2089658e1aa477fe180f9d5e122aa56e0d225ace003f3b4dfb97c94df5a2bcb
  | 6, 0, 13 => 0xff791909feafe2d3fe8d6457fe3ad6bdfd8c34e7
  | 7, 0, 0 => 0x52884430509a73a04ea8e5a04db94df04d3aee804d1de5104cfca9e04c1064f04bddf6d048f7a99040ff6fe040f3b99040dea5d040dc66b040a402d040051ae03de9f7f03c85ed203c2be5203ad29b803ab364c03a06bbe039ec3b4039b0c54039485710377344f0358b9a20342a7bd02edb46602d65d6f02ca3d8e02c9026b02a94f3e02a3172d029857270282bbf302816a49024fc71c024bb2ac022c4f8502296c9d021abf5d02095c8d01f49b4a01bdba2501945077016de174014b29ec0140a71d01316f2c01301f13010328cd00f823e200e5e2c300904291008a5ad90082c67d0078c822005827c400447609001f4f12001417aa00140756000c0591
  | 7, 0, 1 => 0xa85cc9d0a7dbac50a71b8050a6303ee0a6054f50a5b170d0a4a14480a3cb0100a3b36150a1175d90a0e687f09ff392c09e06c9c09db0a7109aeec0e09abf4d8099aaaf509974c9d0972c58d094acbd109436883092299890917e45508fa7e3508f627c408b8bf3808ac7632087357990841ac3c083f6f9b0809065d07fe478407e0ecb907b643d107a4704607940435078bbe6f077bccda0772f20a0736fc6007278fce070c104f0707491e0703fe7106cb2f4006bb687106b4d91e06a4c2a906900192068c57620631c954062d4d810627a3a1061a66bb0619c61906169ca605f2f4ae05e7211b05d7e21d05a997fe05a1b19e059828fa058642030583081e
  | 7, 0, 2 => 0xeabb76f0ea57e490e90533e0e8fad250e6c68cf0e2a95570e2203250e089db10e07672b0deff8c40de5d7f00dbdc08b0d9f98c70d9a4f840d96aada0d8e5faa0d77f2d70d5c6a1d0d2d9a5c0d29567e0d0ce1660d07a81e0cf104d90cef79700cebd49c0cdaa4450cd104870ccc2b7d0cc5bb950cc5a63c0cc254740cbb85ce0cb4b0f80cb42ddd0caf02f70ca614980c9c1c310c8150610c7215360c65590a0c470ee10c4538600c2276830c181de70bfefe140bfdf8cf0bd9d9af0b950c060b9232be0b8cb06c0b89b4690b5ddd470b5393c70b4e1b6e0b3ad66d0b34844e0b218d880b0eae520af94fda0af5dba20ada52e80acca4b40aac05870a87116a
  | 7, 0, 3 => 0x13e296bf13c1de22138e96dc138b94691384033813818770138002a4137b114a1377c7e013388f51132bc865131ebdf01309344a12fb7b1012f3caac12cda2dd12c7e013129c4394128e25af128b79ca127083c2126725881241e75b123cbfcf1237b9f812314b3312292312121a5c411216c17c120b69df120afde71203b1ae11ffdf7011d93bf211d1f2f211c2426e11aefc891194ff7611826d3611462933113fcaa4112f9602112ebbe91120986c1102142f10d0a82b10c85f3c10a2499910622212103fd7c01023d9e5101ed9e1101076df1002884f0fee6c8d0faf33fe0f8e5bf70f531bbc0f12e8410f038ea60f033df50ef9ad540eeaedc60ee52067
  | 7, 0, 4 => 0x1959e04d1952e761194c190419430de3193377a6191f796718fe4cb718fd156418e36d0a18d564fa18afed5718ae9eb1188be44218682276185761e51835b3c8180d16bf17ff905717fba07017ce190e17b94e8c17b14b7817a1af01178d6ae6177f295f17661d3f17573e491712575e16fd019716f3c56f16e65e5216d10b0116c1c15416bc065016a6683d16843dc516838388165890681657f5d2162a1d3e15f80d4e15d54ab015cec7be157d9245156ecd7c156c394d1564aacf154adb8c1523c5ae151f97cc1508cac114fed17814f302d514df38de14bc73f1149c73761498d8b11465527b145f1a6a143e4b371416a2cd140ed835140963b413f4c2d8
  | 7, 0, 5 => 0x1e6e1c421e65dde11e30e2e51e0f9e3c1dd1595b1db20edb1daa05401d8d83311d66956a1d57c0171d4722671d2cbde31d26eca31d15c31e1d12a4e01ccf46a41cc2ea5e1cb731c71c646c581c5ec04d1c37afb21c228a9b1c187def1c15eb001bf679b41bf3f7da1bcb9ff31bcb49391bc3d6e31bbf69e81ba8c2de1b60a2171b577c2f1b50f6821b49fed21b48f3571b343dc41b31316c1b275b031b1e0a0f1b1a8e271b199b431b12c8461b0dd1d91af873611af4ff291af031341af006271abcb1491a9188261a8153cd1a57543a1a3362ad1a2d9fcb1a292ff319fe5cb319fbd78519ecb91d19e8347419d9557e19cf8a9719946e931965add8196276b0
  | 7, 0, 6 => 0x22f6cb4822f3615522eb5b2722e68b1d22dcca8722c6d36f223ed08e2233d4132232638a222a7854221b2d63220a215921fde42121efd4ea21e29d4521dabcaa21be13e521ae11eb21aba6a12190800821863a8121790672216a9a5f215ad04c215a41c4215431f5212ea63a2126b96f2103751020e7f51620cd74f120c7df7020bc060820bbf59520b5182320a6ebbd20725e4a205bbb05201b7fb020190271200badb2200b7cc51ffa12cb1fed90141fdcbe0c1fd913b51fae57851fabdd881fa974051fa8268f1f8c1d041f65d2b11f4e71ff1f4501931f3bfcb01f3104561f120bc81efad4141eec2d211ee6838d1ee443ee1ed9175b1e9d9d3b1e8b396e
  | 7, 0, 7 => 0x28e9b69828b4c73928acd06828a2d097289c368928703ee0283fc95b282c2ab1282307be2817d40727f3feda2786775b27804dd12776d57b275711e12750b39a2733a1de272b72fc2716d68c27164de926fd600f26d83fd726d7123426a14116269d3526269963d52675da372644c8c326278e4025ece66625ecc24525e3015225d46e3725c27e842596bbc92575788a256e7d1d255c65542555c9582548eaa42530591524fff82624e1896324dd20f924ce9c6524b47abf24b34b9224a95bc72494bf57247d6312246b017c243d13db24174ca02413b35c23f3c30223e4253d23be680923931cd323858c452351d3d92349f6a52339fa9223349ecd23288062
  | 7, 0, 8 => 0x2e3dd9c82e3425c02e04c0132df88af12dea01f92de5560e2de0eda42dd68ff92d92d64f2d8f3bf32d8cacc02d85716c2d7f15852d64c9ec2d56e39e2d4e1daa2d4db63c2d16d80b2d0a2b0d2d07d8a92ce8953a2cdd42382cd92f732cc20de52cb582cb2cab943a2c847ec52c75db232c64d7ce2c5f5c652c3be1652c36c57b2bf6d8382becc6dc2bd8e6b22bb20e8b2b87dca62b869eb22b5339012b1a5cf32b0b581f2ae77f152ae669f02ae368502ae024422ad4cc692a67db922a55d0cc2a44bcee2a35654e2a336b962a24f8b72a0872ab29f3b20b29e63ee829dbec3e29baed2b29b5b91329a13f05297bc9e62974c103293f757e293016f5292c30c0
  | 7, 0, 9 => 0x341670273415ea3e3410f169340c13663401e44933f8617933f373b633db812633d84b9833d5da5e33bd011033aa2b98338d0af433689b69335ae4e93346d68333325c7532f77eb632eb1ba932cca0ea3286a08c3275f46d323e5d69321776673204bbc831f5762a3186d75e31851c4a31651dc6315d794c31432733311e2e3030c4bf4e30a8930e309e5d2a308e7d7f3075e73c3071c0d2305449df303da69a30303f5e301a1a94300c4751300154cb2feee1672fee46f32fcee8792faa70e12f947f492f8f60622f735ef52f1f88332f18b7e72f0ba7c62f0695fa2f05b6b72ee5216f2eb686772eaf675a2e9f11082e79b7582e75b4502e620f102e51c251
  | 7, 0, 10 => 0x39460d7e39258f9b39242b4e390856023907d051390521763900e4b638f234a338f0c26238ed183238cf856d38bccf4538af93b038a9d55738a98936388dcee5387b278b38775d76387457a8382443ba38169af23814f4213806d1c0380215fa37f11bb537b5285c3791846937888079377a5db737734cde376bfbf7373d24c537329f21371032f53709e35036ea477a36e8883936e4a2b236da5ca436d9059136b7f445368df428368bc974367de3c4362ab37536237f22360d84ef35ffb86335aec54e3596454f3587844a356a04223562ebc23553e39d354eb81f353241a03522e8793500600d34fffe7434d60da734d377c734be5e52348193f9344eabdc
  | 7, 0, 11 => 0x3f03850e3ef1f7b93ee790e53ee33cbc3e9bb2173e8756263e71ce6b3e5bc57c3e3ea9bc3e1312753e104ad63e03e9893dfa55983dbea9fd3db452313d922c4d3d8b98c63d88b7b93d7c235e3d463cf93d3c9fd03d1e28643d017e9a3cf5d2123cd25ab23cc3c4be3cc050f83cac70123c6c68143c6a7d823c25413d3bede85f3bd9ae473bd1c4f23bca48c23bb121de3ba49def3b959a0e3b94b1253b82fbeb3b563b9d3b519ca23b4e168b3b3cadf13b2fd7773b17030e3ab30e503aac182d3aac169a3a7bc4103a7ab7513a6e7a7d3a5d3c053a54f94c3a0d4d2539fc74ec39f2224439cec40a39ca56af39a48fc239a32a08398b6da93973e48a396bd12a
  | 7, 0, 12 => 0x45a3bb4f458b1edf4537aa4a4531f2a7452b245e4514195b450f0acd450e323044f41e3744f3639144e6772144ce156d44cac2004494c7eb444f6e434446170044442949443d340a43f811f243e49f06439e96364389a7f4438288f3437787884375f90643679ae54364c11f432d9d1743110d2f4304fbff42c2a32c42acbf7e429421264294069142920226428373b042835213427137af422c3993422522554210726141e66f4641daab3541ba295f41a7a1124189a96b416553f141350d0a4105e2a540bbf49340a49882405c13bb4051adb4403c7cf0403c039f3fe1b1d23fdc27df3fd1172b3fbd2aed3fb979043f9fb7e23f7590e43f576a7b3f0e167d
  | 7, 0, 13 => 0x4c94237d4c67ad024c48f5444c3a164e4c2297714c1f75374be241cc4bdf0a044bc6be854bb1594d4b8d82874b886a8e4af51b254ade77e04a9821174a91ea5049e9899149bbdc6549af528d496af4b14962349b494a9674490c7e8b490c5e3e490653594900083d48f3a55548cf1ac648cea8f448bd45af48adef09488315294878ae5548376d6747fa222c47eb5d9047de531547dbc44a47b409dc47b203c347ad406947968edb47757ac647750a7c475ff5bc4749527746f9998146ec131946d4471a46ac9c3d468a67564666b63b465d274b4649e526462aa168461235e7460d66e546039abb45f44cde45ea6d3445c986f145bf539e45a916d345a55f57
  | 7, 0, 14 => 0x53a4bc6a539bedc253932e46538f670a53426af0532d75ea532841d25317c12653051c2c52f6e28952b107a452a80c4652a38a42529125ad5263f742524e631f523a84925220c349520e3c70520a200451eaab0a51d1713c51c1f60551be36b851aba95551a1bad3517c7b0051751e4451652254513c00145138b18151220e3c50d5d986509f8016508e06de5063221150563954504176b4502f6f824fccbedf4fb4be584fa4d7464fa18b094f9943164f755acb4f1edb394edae1264ecd539c4eb3eec54eab298c4e828f7c4e7bd7a24e4c62974e3370824e2670344e1d68e14dc42bdd4db8cbe14d2d67c64d01a57f4cf10a6d4ce86bb14cc0b57a4cabc074
  | 7, 0, 15 => 0x599f93b5598c33cc5971e1a95963fdb6595f6f46593d07f65932bd1a591e9715590caacf58ffeb5258e9dedc58e8103458e2cbc058d6fd1d58d69b0758884f10586317af585ddba6585561e358450c35580eb68a57ff5da057d6395a57d2babe5797be5c576d9a155721358c570d551f57050e0656f0aed056eba65756b124f8569c7fe05660b48b564932e1561d191055fcad4955f097dc55ec2f4e55e64d1555c3b2fe55af8d1f5582f09a555b8b60552ab436552a237b54fc5c0854ede38354eb82e054e60e7754e1e5b754cbc93d54bb1ce454b9ee9f54a3eab5545376bb544bce525429c32654263a56541ed4b554085e9b53e1645753d1ce1653c240e4
  | 7, 1, 0 => 0x60424268602d9d5060280053601ba9fa600d4cf660075d825ff47b7b5ff392635fe5ec105fc524835f9890825f714ee15f6588835f58b2935f4b8c135f28450b5f1f88ee5ed717595ecc92185e61c4b75e5f580b5e5799085e1d42c05dfdaa5c5dfc55a75dca940e5dc3fbb15db3f0c95d9992c55d93dae85d7307625d6a50035d2dcf265d1b6e095cbf1c445cb95f425ca4dbb75c9a0e135c67a25b5c47e5da5c42b1c25c23b3f95c1a22375c1679e35b9f59e05b67c3ed5b128bf35b0fa8c05afa2abc5af63fc45ac5c2b05a9ef90b5a9591d15a91ef3f5a90cdbf5a8cec2a5a78eaef5a09f2b959d7fae959c09a8d59c08cf259b9e86e59a04b92599fb581
  | 7, 1, 1 => 0x6724b2de6722cdee670424d266a00e526680270d667126f066634322664d85d7662b2b836616333365ee1ba165d3cf3265b0b60d65a450376590891a6556af47650fb24b64fd019864f68b0864f1c70064ed0b3164d30a2c64bf528d64a5bede64500aee6428e6ad64230caf6404f1b263e3201e63d18a5c636c046c636a36e46351b7fd633b2e9e62e9c70962c7939362afb48562ae8dd862a72fcd628b97c9628b3762626ac3be625db67a62492c3b6241b99a622f580461eef91661c888d46171d4c161644e59615a7b6761589d3d614f7327614e147961300f8d611d2ee46112833560f9c1f160f00cc260c6807c6095a2bd6094e6906072c4c0606ab4ab
  | 7, 1, 2 => 0x6fbd27fb6fa4a3876f90ef0b6f6a98fa6f670fcd6f400e246f1b54346ec1c0c06ea3144d6e70a5786e481a5c6e3e51086e2083606de3bcbb6dc31f386dc1c0996daed75b6da8ff556d84e06f6d7e6ced6d4d79e96d44e0216d2c79486cea3a436ce881c56ce0ceb06cdf8cf86cbfe9fa6ca05ba16c8bdff66c7716276c4ed3fc6c4675636bb970776b8972c66b8512296b7f77d56b6854b66b3aa2f46b378a326b26b7c26afdf4f26aaa62136a6feac26a6484136a5e481269f86f3f69c1807c69bfbe1469861c9d695c238269359ae4691f98ff6917d45a69023e4268fc53f368df59b768cae1b168c3690168a47aca6825ad47680dda11675561d4674835f2
  | 7, 1, 3 => 0x7abcffd97ab635637aaf0c3b7a9276b27a6d2ad079c5a8b6798838eb7946e60a792b17e5792a308d791d917d79130ca978cd44a478c7770b78c3f9a478bf137778b7c91c789f07d8789c095278955b83788e7fce786bc663783ae8a47833aa6d7804b72477d60c3577d57ca077bff0d17791ad1f7774da2b76c4ced576bd833a76925d77767a9bc476317911758713a575703828755a8c9675381efd750f95ea74f3eddf745f1278743872d3736befb97350db84732f6e3672cd33f4729157337259eea57251cf2b723613a67226babc71e318bb71b41caa71b1f4f7718e2baf70e07c1b70da2e6470bc864c70723f6c702334a3701f3a886ff7d58c6fd205f6
  | 7, 1, 4 => 0x85a8ce8085a217dd858902a2857fa97d857f56ec8578528184b8e2d18499689e848f802a8486568f8463a79f845869a8841c607b840911db83e17e928378cd1a833729bc83061303830040e682fcc4fe81e7e3d181b8c0b5818725228131594580cc539b80ba3c0580b2667e809fbca5807f7a278077d712806ce9118028023a801d8bcb8006afff80065d137fcb23e97fbcf3c97f65cc9c7eed7bd97ec5d27a7ec37be97e9bb0d27e5612707de92b5e7de1910b7d99c62a7d8c0ed17d5b293c7ceaf2407ca8af037c9f72097c8b23137c20820e7c1c9d357b8d720e7b693d537b630abb7b5678097b39e0517b370b3f7b211f0d7b1893d07b0545307ac1d3a8
  | 7, 1, 5 => 0x8e866f948e4ba09b8e42474b8e24a7638de73d1a8d9519d98d686ea08d5a089c8d501efb8cfa80a48cf491108ccbedb78cc886788cad335c8c9e17228c5d9bde8c1ade868c04585f8c015ef38bdba03d8bd2f6188b88ca928b7b3bae8b7529be8b53d1e88b53722f8b37bded8b1135a08afd31068abf015e8a7279db8a422b398a40d0118a0369bf89bb687c89a6fc91897bcb7a891ba492890c1b4888caf7f688ca716988bf668788b5107f889b549f8871270088104def880b19d787fab27287b30ebb879060788764b21a87510d968746cf478741b416872e61b3872c80da86d9361686998d5d86619eb0864d7f10864a384186485a3486361d5385f364bc
  | 7, 1, 6 => 0x955104fe95460ff29537b2f49505716394e930c494e3106894d9c68494d355db94b9d3ce94b49cdf94b38a6e94ae9c8394a766af948b7a8d9478f669946a6341946567b594366ae394332dfe9432898793e28b3e93df8f2b93bebf6593a9a7d293a5ad429370853892bcb89f92b5dcea92a4508c92a25d9c9267198f925083f79237bc99922c14409221491f921ecdaa920611df91fcf12491e84c0c919c37479161b722914ba9589107170c90ed73e59086ea90907feb1d906ce2949033c5b58ff5d8158fc22b788fa9fd0b8f886c2b8f5f7c198f33354d8f287bb98f1a20128f02c53a8eedd3df8eec90df8ee75cc78edf9fed8ed5b06d8e9cf5bb8e8d07cb
  | 7, 1, 7 => 0xa2184895a1fedfc6a1cb59caa1a20e0fa19a3cb1a1942724a1327990a11d26aaa118d297a10a10b9a102f2eca0d7aa67a0c3bb499ffa53719fe5902b9fe2c6cb9f3be35e9f1729c29efa2fad9e67c40f9e5c35c29dfa9dfb9df9901f9daed4bc9d3656329c797efd9c5463399c3ecc4e9c1dfbbb9bcb17319bc88e989b6463009b62ff129b18873b9b152b8f9b006dfd9aaa3f1b9a80fcf49a2725b69a11088d9981a167997c77de993e985398bed38e98787a379862ade99849f75297faee3497dcbe0b97c40a6697be8efb97bbe4da972a8d8b9712300996f9580296ed069396d1015796b4a0bc964519659640d69a962e4b3496209df295d3feb19569123d
  | 7, 1, 8 => 0xac394e00ac1f6ae1abc66726ab8ffd36ab6ea337ab23638fab082c33aae7a1b5aabcd701aab6e895aaa9db5faa4ab264aa3d8f5eaa3120cbaa2cc4c4a9e6e838a966380fa92f88e7a92861caa8a0bbd7a88695f1a84e72efa8283eb1a7ec27cda7e5085ca7c89b2fa7a594c8a78bf2f4a7795a87a772bbe4a7713ca2a6a71703a69319c6a6636852a65c0f35a63d19b5a61d01b3a60de5e9a60d1c4fa56aaaeaa51d118da4a1ae19a483e964a46840dda442b41ba43b5c8ba431ad0ea3b490c5a384c99fa32eefc6a322f312a317306ea30f4196a2dd8898a2d0e5b7a2c4f81ca2c412d0a2bab6bda2a59835a28e4d71a2804489a269cc3aa22327c9a21f0661
  | 7, 1, 9 => 0xb5e8ea73b5c0f58bb59fe3e2b4f93834b4bc0357b49f60f6b4895807b4861a81b476e411b427303ab425ff2ab40bf8deb3dbcfd4b3d053deb37805a8b330916fb2c0aeb7b2bdcd22b2742127b2224b50b1e4d0ccb1d27016b1a3e7f5b1785872b17128ceb168641cb159b89fb14e6fadb1446b01b119b8d2b118fb4db109a3f4b0f2875ab0b4f755b055a850b043d1a3b0383473b036fd20b022f77fafa0341baf8ba154af7daca3af727d85af67a3b4af62b997af11b294af10e8faaf045f4caefab2f7aed85820aecec3cbae900beaae87c7bdae6e7795ae28a3daae1506d4adf2f218add3911bada57ac4ad81dfddaceb55d9acbfb1c9acaedbf9ac4cac96
  | 7, 1, 10 => 0xbf90ba2bbf8a4e43bf873c01bf2bff08befa9fbfbee93f78bea64f91bea5cdf0bea3b08dbe4c5ceabe27006dbe21be2dbe175759be01551cbdfd04dfbde4c76cbdcee89fbdb71c9ebd89e72cbd501b1cbce63a84bce213d9bcc8a94bbcb41dd1bc893c8bbc727a16bc680090bc292f4bbc23b6bbbc1e5017bbc199cdbba9f2a9bba4e938bb9fa6f8bb9b94c5bb2b3239bb22d5f3bb11cc1bbaf4d1dfbad1effebac1baeebabe4cb8ba9eb5b5ba5ffca4b9f062e1b9a06d8fb988fdfeb9479e4eb93f8298b93e86deb8957cbcb8764a30b8430cc0b821fb17b812560cb7b4dc3eb76c276fb7250bccb716a5c8b6ccee41b692dd21b6492cc9b617f629b5ef2284
  | 7, 1, 11 => 0xc91b416ec9064f96c8bd1c78c86c4e2fc7fd0715c7ed0c23c7dd7a5ac7dc4307c7b62d4bc78493fec752422fc736efc7c71b2404c71a949ec6e902aac6b62ee1c69ffb2cc67f09a6c67b89b6c6306847c5c01912c5ba4cbbc5af6d87c56feb80c56af4eec51d1509c4990ccfc44f6a28c413796cc40e4554c37a562dc3627abac356e603c34f32a7c2cc11edc2ac074ac2aa7874c2a85d1ac2933c58c212aefac20c6578c1d7ea96c1bdb756c18c2e1fc150289cc145f9aec0f08d0cc0ede409c0d4cecec0ce741fc0b40975c073c5afc05d9284c0403c6ec03a84f8c034796bc01774c3bff40da5bfdec40abfc03c54bfbe9a85bf9d6cebbf9a5897bf96eb7c
  | 7, 1, 12 => 0xd1c5b8c0d1a8c4f9d19997fdd157f347d14c68e8d13e02e4d0d7e168d0c80d37d0c7525fd0bf3a35d0b4de69d0165282cfe852a7cfb6470acfa89bbdcfa36cf0cf3729f4cf19a446ceca51b3cebbebafce94265dce6ec199cdafedf5cd9f62c4cd9cd97acd947d76cd59bcbacd268488ccc3908eccb27b58cc8187dbcc7e22d8cc74f778cc61145fcc58a41acc484cc9cc403097cc32067ccc2c7c97cc22da42cc007008cbf758bfcbc3ebf4cba40cbfcb9eca7fcb8866cbcb73ff9acb6f2174cb261c8dcb1d4b8fcac18401cab1817aca5f918fca5e5a3cca5423daca4e990aca3328f3ca311fb3ca129489c9ef8668c9976cc7c93e51a3c9384616c9318eee
  | 7, 1, 13 => 0xdcd589a6dcbf902ddcb1c007dcab7334dc944c3fdc8de567dc8ce88bdbf4073bdbd504f4dbd4f6a4db11730edadcd214daca88a7da9b619eda8eb412da12231dda04983ad9fd1191d9a736a9d97a6305d946185ad93fd6d8d9141555d905731dd885d4d0d86aedb7d7828105d76d6dc3d7692c91d6eab31fd6c3241fd6af67bcd69807f8d67fc6abd67ec7dcd64e6762d64b13d7d64398c8d62a5133d60fa055d6043a2cd5e9c18ad5e0eb6cd5b64803d5b54423d5b0744bd55e06e6d5534f7ed514aac3d5125184d4505064d447cff5d417bffdd40cb0d5d3db7230d3ad065cd3a230c2d38df753d36f9687d3479214d2ea7ffed2d14630d2925fdfd1d6c0ca
  | 7, 1, 14 => 0xe9d277cee94e0ae0e9018ae6e8bf8233e8a438bde8864721e8653f29e85f3fdde815a756e69c5494e686bffae642dd77e62bcdc8e5939021e57297a8e551c875e5418d12e504b5b5e4b24f2ee472b37fe44336f1e41a3d5fe3ffd576e3ee403ae3aeb04ae3573f1ce34778b4e338c8fbe3385419e32dacb2e3187bb1e2f67f38e29c1fb2e29999cbe291dfefe24393f8e221715ae1dd8a67e1ade5d8e14fc9e4e1105fc6e0fb98ebe0dcd069e0a93f2be067e6cbe06502e8e0436b29e039128de010e41be0063b94dfe6b1d1dfb5e436df5b7332df476573df0f9cc9deb959a5deb910cede8e4891de531e09ddda199dddce8547ddc36be1dd696df6dd0a100b
  | 7, 1, 15 => 0xfd0f0cd9fcd7fa4bfcbf1b0cfc1a404bfbe8bd16fa813a43fa7e76d4fa77cb34fa4dccf3f9a7684ef9982916f97be4d4f93a2e1cf86a14c9f8606992f7e21618f7b0125bf79de334f76a1c43f759be99f6df77f5f685e9fdf6740bdcf64a9e9af63b0be9f60a18e4f514785ef4c6ada1f4c326bbf3f615bef3c91b35f363953ef346b3dff333769bf3326bfff300a86af2e42d21f27b8a9ef227bbe2f19ce646f124127ef10c0750f0b30a81f0974756f02706c1efc07b0aefbe93c0ef798e6bef62dc3beed260d2ee975cccee225a9ded484568ed472d1ded064c39ec8639efec7a05a1ec3c9ddeebd02215ebc2e0f6eb9f47aeeac1536bea82bbe7ea502b78
  | 7, 2, 0 => 0xfffbffecffb628ffff919006ff8a96b7ff5a1180fec98b58feaf006ffe76c572fe31c7d1fde1dcf6fd8d8623fd596c3cfd11024b
  | 8, 0, 0 => 0x16922c55164b0f8c15d4d13215afc972152733bf14ab51a51427e1ed14127afd13f9a84d13f9743113de1f93139af62b137b114a13648438134de0f3130305d712299a8e11bc8be311afa1521130d3cf10efa51d10e4b9641040698b103736200fb933a80f7c4d780f5ab5a20f36b5ea0ef284ce0e0d73e50d11b7080d0e0cd80cf764eb0ccc2b7d0caf02f70c98521c0c6eae530c2367140b4ce0220ad7d84c0ad4374c0a4a14480a4473c80a3b3615090c591807ef96ea07b3bd9f061782ee06169ca605b3c0fe0496dbe2043f7f91043e3eaf03ab364c03426d6e02e2d945029bf5c1023162a20219e4d401bd685c0164f1b20157857000e76d76004abd89
  | 8, 0, 1 => 0x2cf3e57d2ca943b62ca153032c621a742bf72e002bcaa01a2bc5ceb72ba90f0f2b3630352ade908a2aa038e42a70a7012a57fea02a0741bb29cfcad029cbac1b29baed2b29a70b382834d10127a2732b2769aa8c265b8cc225c6b70925b2b9cc256839032525285424c2874624a2e448247cb4872462a1f624597d6123d9758d223f745721d931a521a7234d211a5f4c2069e9ea205b0af4201624091eb9949d1e923a2d1e8308a01dd0c6121dcb214a1d72480c1c87b5801bff47bb1b4dd6731b1e28ec1b0eca921a8b50151a42d8781a0e5079198ae0c11925604518f2393818b300a9188cb35d186822761816b4ec170d95ea16ce7f4416c18d3616a6683d
  | 8, 0, 2 => 0x44103a6a439fddda4362523343366c7d4303d42d42a6f6b3429a1e69426f9dd54204b16141ed0ccb41d3521840d1d2ba407e2a6240707b723fee14253f8f961f3ee1d8e53e1d10513d6bfcf03d0d7eea3bd06d953af947aa3add3f1c3ab8e56d3a79acde3a25696a3a0ec06a39dd612139c88bf938cd5dc538ba117d3888396b38772ba037e9aa4d37329f213694870935baa9d735884b7035300fdc3497f67c33ef39df33d8991433706c5c3337384132c8c06432788dae31bbe605317e31e931321d5b30e1938c30a25afd30376e8930060f402ecd29bc2eb0e78a2eab415a2e2951d02dd269102dad28722d988c022d8c78af2d1b194b2d0960732cf78fad
  | 8, 0, 3 => 0x5f6eed425f6481365e19c58c5def4f8b5de5b2625d2d8fd15c96faf15c8f86585c6a75da5c2c0e7d5bfaaf345babd8f15aa5877e5a9591d15a9565aa5a14e3bc59a9f748597897ff591c923e590020f858bc4d925823704957a9ab7457559475553266d654b525f850ead9e7503d91db503963444f8e34014f7e3cc74f45405d4f2c7f194e35bf524df7303c4ddacf224db2cccf4d6f8b624d33ff4c4c8f1c5b4c3e6b924b95ced14b7f78f54b04ffd44af5b04b4ade77e04ab6b4754a72fb9a4a1b3df349f42e17487205f7484fcdfb483fa7c047e7096747b5df1647500b9f474276674698c1b84695f8f846866ce04627eeda461c7a214592b17744c05f32
  | 8, 0, 4 => 0x8e5b70048d934cd58d49e6ea8d06484e8c3eaf778c2d5b238972b6df8909a66187f148848632e5aa840fb80b8321339a81bb95c781a2d483816f930e813eb54f7fc89b807f3254807ee9dce37eae1e5f7e1362957d99c62a7d1368767cd52a5e7c20820e7bcbcc597b39e0517afbe61f7ae2bc7479a3373778e0b0d978b7c91c78a870327825e5a277806739763e9abf75ec4e7075dea9df740b46e573ae2ebe724ed4f57093ffd16ff5f9696fdbd98f6faf23ef6c6fd1176c5584a86c4ed3fc6aae6cd7693169fb68c533da676e9ba2669d5f7065bd2bed654b6e03636e8c3b633b14b8632f53ac62c46738629307ef61128335600b38ff5fcccb155fa04c8b
  | 8, 0, 5 => 0xb57c686db5507941b525b086b4e3dc56b35a408eb2e1ab1cb2c0aeb7b29995deb266917fb242bce7b18ad153b137544eb126ecb4b0cc67dab0c90fbbb09d240ab09b0891b04363e0af96e671af80dd82af1a0005ae520072ad9aa121acf77f5eace6ac2bab122f3daa36463ba97fe094a8ef019ea8b73ed5a86ba28ea71af803a5cfbe10a4fdd5f1a44c245aa3bbe5ba9e69ba489d3656329cc28c109c98120d9be2cfc49b6ae63a9b3b89449b2f39ce9aec18b7993e6e159937926098adc9b6981decbd97e36c989698bd4e95e1318f9508250a948e6d829415024b937646869358ec199135be7a8fee6fe88f9d5a088f266ee98f01f9ad8ef7bbc18e8ccf4d
  | 8, 0, 6 => 0xdd1b8ca8dcccc94ddc605d60dac9856bda997573da2d3277d8ec1f52d8dd3e5dd7ce1e5ed66a081dd6517cbfd4b240f2d421183ad40a9f14d20a1c41d0e14705d0e00fb2d055e096cfda39aecfb9fb8ccebe1966ce7f9647cb64296acafae73eca8ffacaca5e9b81ca142b4ac9d89b79c88e1aeec801d42fc7bb1609c7502995c71eca4cc70521c7c6b62ee1c5e683dac597e86ac52cfbf6c5278366c4fb9cadc40af257c363c94fc2f42f8cc2434f43c2107ec9c08f7080c03cd969bfc03c54bf5551e0befd0267bec4c236bd31926fbcb2c4ecbbc199cdbafe3e95ba7475ebba5d854ab9ec56dbb8a400c6b8668642b7d7af53b6d75dc6b6ced13fb5a662b4
  | 8, 0, 7 => 0xfeebca3ffc4a808afc40310dfbaaf2baf9c86955f6943a4eef42d4a9ee975ccced1e0a0aec883036ec31795deb9f47aeea708087e9af6228e99dcc9ee920ec26e85f3fdde8228168e792153ce65dfb69e43acdcae41bd6ebe2c31e90e2b5c837e08fcab6e0864db0df509361df4ee082
  | 9, 0, 0 => 0xf2b32ed3e85f3fdde5d095f8e39d421edf6dd4c881bb95c76c3ee1636318b06762adc3f3627c64aa61273cf44dc42bdd466fc99b46114b952eb686772cdd423821908008134de0f30ac1350702cc3600
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7448443085400000005250c202000005050c20200000414c8213
  | 5, 0, 0 => 0x1894310d303000000000000a0000000000008000005150c202000000000000a000005050c2020000000105106000005150c2020000000000005001855250c303000005250c2030000000000008000000010510600181540c9302000000000000c0000000000008001854310d303000000000000b001414350c300000005250c203000005250c20300000000000050000000000008000000000000800000000000087250441501400000000000000d0000000000005000000010c102000000000000a0018542109301000005150c203
  | 5, 0, 1 => 0x1454350c300000000000000a000000000000b000000000000b0000000000008000000000000a001854310d30200000540c9202000000000000a000000000000b001814310d301001814310d301000005050c203744845050c400000005250c202000000000000b001854310d303000000000000b0018943041303001894310d3020010d430023007150842402400000005150c202000000000000b001903050d30000000000000057448443085400000000000000a000000000000b000005150c20200189540c13020000000000006
  | 5, 0, 2 => 0x5000005150c20200000410c92120018941105301001814310d301744845150c4007448443485400000000000000b001854310d302001414350c300000000010c102000000000000d000000010c102001804350c300001903250d3000000000000008000005250c202001414350c3007448421402400000005050c203000000000000a0000000105106715084240e400001854310d3020000000105106000004350c200000005250c20200000000000057150805909400000000000000a0010d43006300000005150c202
  | 5, 0, 3 => 0x185540c9302001814310d301001814310d302744844048540000000001051060000000000005000000000000b000000000000d0000000105106000005050c20200185540c1302000000000000b000000000000a000000000000b0000000000008000005250c20200000000000050000000000008001912110c300744842140e4000000000000005000000000000800189540c1302000000000000d000000000000b00000000000080000000000007000000000000f000005050c202000000000000f7448405885400000000000000b
  | 6, 0, 0 => 0x40000000000004001894110130000000414c520100181540c5300000000000e1010000053109203000005250c202000004350c20300181540c5300000004350c20000185540c93020000000000006000000010d10300000424c9201000000000e102000000001210100185540c9300000000000000600000544c9202000000000e103000000000000900000000000040000000109101000000000000800190215093000000000000008001855250c30000000028122030000000000004000005150c2030000000000005
  | 6, 0, 1 => 0x70001a5010d3000000050508201000000010c1030010d430023000000000000006000000280e2030000000000004000005250c2030000054481203000000010d10300181540c9303001814310d30100189540c1303000000280e200000000081220300000000121020000000000004000000000a102000000000000900000000000080000000000002000005050c203000005150c2010000000000009000004350c2020000000000008000000000000800185540c930100000000000040000002812200000020180a300
  | 6, 0, 2 => 0xa103000000180e2010000053101200001810590d300000000000000f0019130041300000000000a10300000414852010000000101106000000010910300000000000040000041485200000000000000400191300c13000000000000004000000000e102001804340a300000000000000d00000000061010000000006101000000000e10200000531012020000003812202000000000000b000005150c202000000001210200000000021000000000002103000000000000c000000000210300002038123000000000000009
  | 6, 0, 3 => 0x2028123000000000000004000000000e1020000003806201000005250c20200000405002020000000000004000000010c1030000042508201000005050c202000000180e201000000000000b0010941485300001903250d300000000001210200109414853000000001812201000000000000800109414853000000000000002000000010910200000000000040000000000004000004148520100189430063000001a415043000000052500202000005440e20000189540c1302000005400620100000000000040000000000006
  | 6, 0, 4 => 0x20180e300001903250d3000000000000004001454350c3000010941485300000000080e203000005250c202001854310d30300185430023000000000000009000000180a201000000010010300190325093000018943006300001854310d300000000000000400181540853000019153041300000020181230000000000000040000000000007000000000a102000005150c202000005150c202001854300e300000005050c2010000000105106000020280e30000000505042010000051508201000000000000f0000000000008
  | 6, 0, 5 => 0x10d430063000000000000004000000180e2010000040441200000005150c2030000053109203000000180a2010000000000004000005250c203000005250c20100000000121020000000000004001894310d3030000000000003000000000000400000000000090000001812201000005150c20200000000061010000053109202000000000000700000000000050000000000008000000010c1030000000000002001912110c300001894000630000000001091030000000000004001913110130000000424852000000000000008
  | 6, 0, 6 => 0x50018d54081300000020180a3000000000000008000005250c2030000002812203001854300e3000000000000008000000000e103000005150c2020000000000004000005150c20200000000000050000000000007001854310d3030001a4310d3000000000000004000000000000400006038123000000000000007000005250c20200185430123000001a5150c30000181540c930100000000000090000000109102000004350c203001454350c300000005250c203000000010c103000000000e1010019032509300
  | 6, 0, 7 => 0x9000000010910200185430123000001a5150c300000000000000800000000000040000041441200000004248120300000000000040018d540853000010d4300230000000415042010018554081300000005150c203000000000210300000000000050000000000009000000000000100000414852000019030501300000000000000500000000000070010d43006300000000590d2000000003812201000000000000b0000000000005000004350c20300000000000040001a5250c3000000000000004000004350c201
  | 6, 0, 8 => 0x424c920300185540813000000000000004001894000e300000060280e300001814310d30100000424c9202000005250c202000000000a10200189540c5301000000010d106000005250c2020000602812300000005440e2020000000000007000004350c2020000000000004000000000000100000000000070018d540813000000000000007000020381230000000000000040000000000008001854300e300000000010d10100000000000040001a4310d3000000000105106000000000000500000000000040000603812300
  | 6, 0, 9 => 0x6100000000000e103001903050d300000000000000400000000000040000000000009000005210d20200181540c53010000000000004000000010510600006028123000000000101102000000010510900181540c9301000000000000400000001011020000000104101001854310d3000000000101106000004350c202000000010c102000000000000600181540c93000000003812201000000000e10300000540c9202001915304130000181430853000018d54085300000005250c20200000000000050000000000008
  | 6, 0, 10 => 0x1814310d3000000000000004001903050d3000000000109109000000000000a000000380a20300189540c5300000000000000500000001011020019010505300000004300e20000000424c9202000000010d102000000000000400000000000040018d52105300000000280e2030000000000007000005250c203000005250c2020000000000004000000000000a0000000000004000000000000b001854308530000181430063000000000105106000000000000a00000000000050000000000005001810590d300000060280e300
  | 6, 0, 11 => 0x5050c2020000000000008000005050c203000000004110700000000000110000000000005000000000000500000000000040000000105101001854310d303000000480620100000001051010000042508202000000000000f0018043485300001804350c300001814310d301000000381220200000525002020000000109102000005250c203001901050530000000001091020000000000005001814310d300000000000000400000000000080000000000005001855250c300000000000000400000000000080000000000004
  | 6, 0, 12 => 0x5250c2020000051508202000000000000d000004350c200001903150d3000018143012300000004350c2010000000000008000000000000400109414853000000000105101000000000000e000005250c2020000000000006001854210930000000540c9201000005250c201000000010d10600000000000040000000000004001815408530000000000000040000000000007000000000000a000005050c202000000000000500181540c93000000000000008000000010c103001814310d30100000000000070000000000005
  | 6, 0, 13 => 0x80000000109102000000000000a0000000000008000000000000900000531012030000000000007000000000000a000005050c200001854310d3020000000000005000005210120200185540c93010000000006100000005250c202001814310d300000000000000800191310c53000019021505300000005250c202000000000000400000000000060001a5050c30000000000000090000000000004000000010910200000424812000000000000005000000000000800000000000040000052504201000004350c200
  | 6, 0, 14 => 0x2000000000000500000000000060000000002103000005050c2020001a5050c300001912100230000185430023000000000000008000005050c201000005250c202000005050c203000005150c20200000505042010000000000008000005150820100000000000090001a4310d300001804350c300000005050c200000000000000d001854310d302000000000000800000000000040000000000008000000000000500000540c1202001854310d3020000000000009001414350c30000000535082010000000000008
  | 6, 0, 15 => 0x7001814200630000189540c1300000000000000800000531012020018d21002300000000000000800185421093000000000105106000000000000d0000000006100000000000000500000000000050000040481202000000000000500000000000080000050508202000000000000400000000000060000000000004000000000000400000424c92020000000806200000000000000a00181540c93020018d41002300001414350c300001855250c300000005150c20200189540c130000000001051010000000000005
  | 6, 1, 0 => 0x500000000000080000000105101000000010d103000000180e201001912110d300000000010c1020000000000008001854310d30200000000000090000000000003000000010c101000000000210300000001081030000000000004001913110930000000000000080000000000007000000000000b001903150d30000191524c03000018543085300000005250c20200000000000020019110109300000000010c10200181540c53000019152440300000004350c2000000000000007000004350c201000005250c202
  | 6, 1, 1 => 0xb000000000000a000000000000b000000000000600000000000110000000000008000000180a2010000000101106000000080a2020000000000005000000000000f00189540c530100000001091060000000000004000000080e20000000001051060000000000005000005310120300000008122000000000000007000005050c202000000480a2020000000000005000000000000a00000000000050001a4350c300000000000000a000000000000700000000000040018941002300001814100e3000000000109101
  | 6, 1, 2 => 0x540c9202001912108530000189540c43000019032509300000000000000b00000000000040000000000004001854310d3000000000000007001814310d301000000000000d00000544c420100000000000070000000000005000005310920200000535002020018542109300000005050c202000000000000d000004350c200000005250c202001894300630000000000000040000000000008000000010910300000000000080010d43002300000005350820200000000000080000000806200001854310d3000000051500202
  | 6, 1, 3 => 0x812200000005150c203000000000000400000544412000000041485201000000010d106000000000000700000000000060000053109202000005250c2020000000000004000000000000b00000000061010000000000007000005050c202000005050c20200000000000040000000000009000000000000a00189540c53000000000000005000000080a202000005050c203000000000000600000544c42010000053109203000000000000a000000000000a00000000000040000000105106001854310d3030010d43002300
  | 6, 1, 4 => 0x181220000000000000040000000000008000000000000a00191500c5300000000000000200000000000080018143085300000000080e2020000000000004001903050d300000005310920300000000000020018c414c5300001912100e300000000000000600000404c1202001814310d301000000000000a00000008122020000000109101000000010c101000000080e20000000000000070000000000005000000000000b000000000000500000000000060000000000004001854301230000000000000040000000000004
  | 6, 1, 5 => 0xb0010d430063000000000000004000000080a203000000000000c00000000061010000000105106000005050c201001810590d300001810590d3000000000000004000000180e2010000000000004000000010110600000544812030018c414c530000000018122010019010501300001454350c3000010941485300000000010d1000000000000011000000010c102000000180e20000000018122010000000000007000005150c200000000000000a00000000000070000053508201001854310d300000000000000b
  | 6, 1, 6 => 0x10d430063000018143006300000000000000b001894100e3000001a4310d300000004350c200000000000000700000531092020000000000007000000180a201001814310d300001894101230000000000000060018143006300000000010c1020000000812202001814300e300001810590d300000005250c202000000180a2000000000000005001454350c300000000000000b00000000000080018d4100a30000189540c530000000000000090018d40006300000005150c20200000000000050019121085300000000000000a
  | 6, 1, 7 => 0x424c9201000000000000a0000000000006000000280e202001414350c300000000000000a000000281220200000000021020000000000005000000080e202000000381220100191500853000001a4310d300000000000000900185540c13020000000000008000005250c2030000000000004000004350c20200000000000090000003812200000005400e202001814310d301000004350c200000005250c202000000010510600000000000080000000105106000000000000700000434c12020000000000007000004350c201
  | 6, 1, 8 => 0x4350c200000000000000d000004350c200000004350c200001814310d3020018143012300000005010d2000019121101300000000000000a0000000000004000005050c201001814300e300000000000000b00000000000080018143012300000000000000b000000000000000000001051060000053508201001903250d30000000000000080000000000005001414350c30000109414853000000000000004000005150c202000000000000400000001051060000000000009000000000000a0000000000005000005010d202
  | 6, 1, 9 => 0x10941485300000005050c2000000000000006000000000000c000000000000700181430853000018c404c1300000004350c201001804350c300000005050c20200000000000050018543002300000000000000a000005050c200000004350c202000000010c10200000434c9202000005250c202000000000000b000000000000a001812100e3000001a4350c3000000000105106001814310d30000000000000080000000000004001903050d300000000180a200000004350c200001814300e300001804350c300000000010c100
  | 6, 1, 10 => 0x7000000010d1090001a4350c30000000000000040000003812202
  | 7, 0, 0 => 0x54481203000000010d103000004350c200000000010c1010000000006101000000000000500000000000000000000012102000000000210200000000c51000000000000004000000010d10300000000000070000000000007000000480e2000000041481200000000001210000000000000090000000806200000000000000200000434c52000000000000004000000010810300000000000070000000000003000000080e2000000000000007000000000000800000000021030000000812202000005250c2020000000012102
  | 7, 0, 1 => 0x424022000000001812201000000000a102000000010c102000000000000e00000000000060000000000008000000000a10200000000c1102000000010910100000000000000000000000006000000001210200000001011020000000012102000005140e200000000000e1010000003812203000000000e100000004350120000000520122000000000000001000000010410100000000851010000000012103000000000000100000524022000000000000002000000010d102000000010c10200000000121030000000000002
  | 7, 0, 2 => 0x121000000000000003000000010c1010000053441200000000180e201000000010d102000000000e1020000000041100000005050c200000005310920000000000c0102000000008110300000001011030000000109102000005150c2010000031481200000000000e102000000000e102000005250c202000000000e103000000000a10100000000000070000020441200000005200e200000000000a1010000002812200000004340220000000000000060000003812200000000000000800000531012000000000000000
  | 7, 0, 3 => 0x8110200000524122000000000000002000000000e100000000000000100000001051000000002812200000005150c2000000052501200000000000000300000058c12000000000012101000000000000500000505092000000000006101000005150c2020000053441200000000000a10100000000c01030000000101103000005250c200000000180a20000000000021020000000000005000005440e201000000281220000000404812020000040441200000000000000a0000000000007000005250c2000000000012101
  | 7, 0, 4 => 0x540c92010000000000007000005201220000000000000000000000000009000000000e101000000000e10100000404c5200000000000000400000000000070000000000008000000000000900000424c9201000000000000600000001051010000000000005000003140a2000000000000009000000000000700000544c920300000544c12000000032406200000000280e2000000000000002000000000a1030000000012102000000000000800000000121010000042412200000000010110300000000021030000000105109
  | 7, 0, 5 => 0x5000000000e100000005440e2000000000006101000000000000900000000000050000000000006000000010d109000000010c10300000000121030000000000009000000081220000000000000080000053412200000004350c2030000043412200000000000e101000004240e2000000000000005000000000a103000000000e10200000001051010000000000001000000000a1030000000000006000000010c1010000000012102000000280e20000000001011020000000109103000000010d102000000000000a
  | 7, 0, 6 => 0x5050c203000005400e201000000000000700000000811030000000105109000000080e20000000404852000000000002102000000000a10000000000000050000000006100000000000000900000000121010000042441200000000000000700000404812000000000000004000000080e20000000515002000000000101103000004340e200000000000e102000000081220200000008122000000043406200000000000e10200000008122000000000000004000005010d2000000054481200000000480a2000000000000008
  | 7, 0, 7 => 0x6101000000000a1030000000000002000000000000200000000000060000052412200000000000210300000404062000000000109102000004250520000000534412000000002812200000000000000000000000121020000053002200000004250520000000000021020000042505200000000000a103000000000a101000000080e202000000000000600000000811020000042481203000005400e200000000080e200000005440e20000000028122010000000000005000000000000700000038122030000000108102
  | 7, 0, 8 => 0x5150c203000000000000a000005400e20000000000000020000051508200000005440e20000000544812000000000006101000000000e1020000000000004000005440e200000000000e1020000030485200000000000a1020000000000007000000000000600000434852000000000000005000000180a2010000000002103000000010c10100000324062000000000000008000000280e201000005440e20000000000000090000000000008000000010110000000000000090000052412200000000000a1020000042505200
  | 7, 0, 9 => 0x3000005350820000000000000090000000000009000000000000b000004340620000000404c12000000000000001000004350c202000000081220000000000000060000043085200000005440e200000004340e200000000000000500000000c9101000000000000a0000000081102000000000e1010000000006101000000000000800000514122000000000000005000000010110300000324022000000000012103000000001210000000000121020000000000008000000000000300000000000090000041501200
  | 7, 0, 10 => 0x80e200000005010d200000000001210200000000000090000000000001000000000000500000000061010000000000008000005440e20000000504c82000000000000007000000000a1020000000081103000000000a10100000000000060000031481200000004350c20100000001051010000000000000000005440e2020000000000005000005150c2030000000000006000000000a10100000000000070000000000001000000000e103000000000e1000000000000001000000000e10200000018122000000000000003
  | 7, 0, 11 => 0x5150c20000000000121010000000000004000005150c201000000000000800000424852000000000109103000004340a200000000010910100000038122020000042485200000000010d103000000000000600000424852000000052412200000000000000900000018122000000000000002000000181220100000425052000000043002200000000000a1000000000000003000000000000200000058c520000000000000020000000000008000000000000200000524412000000043402200000005400e2000000000012102
  | 7, 0, 12 => 0x7000000000a1020000051412200000000000000700000525052000000054485200000000000e10300000000000070000000101102000000000000300000544c5200000000080a20200000000000040000040441200000000080a2000000000000000000000000001000000531012000000000000007000005250c2010000053101203000000180e20000000000000040000003812201000000080a20000000425012000000000000006000000180e201000000008110300000540c920000000524062000000000000007
  | 7, 0, 13 => 0x181220000000324122000000000000001000004044120000000000000070000000012103000000010d101000000000e1010000000012102000005400e2000000000000005000000080a200000000000610000000414022000000000012103000000000000700000000000070000000000010000000010c10100000000c81000000000000004000005310920200000000c5101000000000000600000000000050000000012101000000000000700000000c81020000000012101000000000e10100000001091010000002812200
  | 7, 0, 14 => 0x10c103000005150c2010000000812200000003240e200000005440e2000000000000006000000000a103000000000e1030000000000005000000000000a000000000000500000534122000000000012103000000000e10200000000000040000000012100000000001210300000404412000000000000008000005050c2010000001812201000000000e1010000000012102000000000000600000000000060000041441200000000000e10100000000c4101000000280e200000000010410100000001051010000000000002
  | 7, 0, 15 => 0x324412000000000000007000004044120000000414c52010000000000006000005150c203000005150c200000000000001000000404412000000000105101000005400e2000000000012102000000010510100000000000060000000109103000000000e1030000043412200000000000e100000000000e1030000000012101000005040e2000000042485200000005040a2000000000109102000005300a200000000180e201000000000e1020000000000002000000000e10200000000061010000043485200000004040e200
  | 7, 1, 0 => 0xe101000000000000900000434c120000000000000040000000000008000002140220000000000000040000000000002000000000000100000001051010000000000003000000000e10100000404412000000002812202000000010110300000000000010000005881200000000180e20000000000121030000000105101000000000000a0000000000004000000000a101000000000a103000000590d200000004340e200000005310520000000540c52010000000012101000000000000600000000000020000000000006
  | 7, 1, 1 => 0x5050c203000000000000700000000000030000000000006000005040e2000000000000005000005341220000000000121030000053101200000000000000700000008062000000000101102000005040e2000000000000008000000280e2020000000006100000005040e200000000010d1010000042481202000000010910300000000000090000000104100000000000e100000000180a200000000000e10300000001011020000032412200000000010c10100000414c52010000000000005000005440a200000005440e200
  | 7, 1, 2 => 0x43412200000005444120000000434c9202000005040e20000000404c520000000404c1202000005050520000000544412000000000000009000000000000100000544412000000000012101000005250c2000000000000005000000000000400000535042000000043406200000000000000b00000000121010000000000007000004350c200000005250c203000003240e20000000424c9203000004240620000000000c0100000000010910100000000c81010000000000006000005400e200000000010c102000000000e101
  | 7, 1, 3 => 0x180a201000000010910200000000000090000000006101000000000000100000544c52000000000000001000000000000900000000000060000005881200000005150c202000000010c102000000381220000000530122000000000000000000004340e20000000531052000000000000006000000000000a0000000012101000005140e200000004350c2000000000000000000004350c201000000000e101000000000e1010000000109102000005400e20000000000000010000000081103000000010c1020000000000005
  | 7, 1, 4 => 0x53501200000005040e200000000080e20000000038122000000000000002000000000000700000000000030000000002100000000000000300000540412000000003812201000000008510000000000000010000000101100000000000000100000000121030000000000006000005050c201000005440e20200000434c120000000000021030000000000001000000000e101000000010c1030000000000007000005250c20200000424812000000000000007000000000e10100000059012000000000109103000000000a101
  | 7, 1, 5 => 0x540c9202000005150c20000000324c5200000005140e20000000000000060000000000001000000181220000000544c520000000001011020000000101102000000181220000000000000080000000081102000004350c20000000000000070000000105101000000000000900000001011030000000109109000000000000a00000434c9200000005050c200000005400e20000000000000050000053485200000000000a103000000000000500000540c12000000001812200000000000210300000000121010000000002100
  | 7, 1, 6 => 0x5000000000000500000000121020000000000002000000000000700000000000070000031402200000000180e200000000010c102000000180e200000000000000700000000851010000000012102000005150c20000000000000040000053109202000005150c200000005250c200000005150c2000000000000003000005310120000000001041010000000000006000000180e20000000000000020000054441200000004350c201000000010910100000000121000000000109102000000000a1010000001812200
  | 7, 1, 7 => 0x5400a20000000058c920000000530122000000000012101000005150c200000005010d200000000000e101000000000e10100000038122010000000000007000000000000a00000324022000000000002102000000000000900000534852000000000012101000000380220000000059092000000000000005000000080a203000000000a10300000038122000000000108101000000000e10300000001011030000000101100000000000000c000005250c20200000530122000000000000009000000000e100000000180e200
  | 7, 1, 8 => 0x800000000000050000001812200000000000000000000544c5200000004350120000000000000070000000000006000000000000500000000c8102000000381220000000000c910200000000000040000040481200000000000e10100000540c520000000000000070000000000005000000000610100000414c5200000000000e101000000000000c0000041441200000000000000800000000851010000041441200000004250120000000534122000000041441200000000010910300000000000070000000000009
  | 7, 1, 9 => 0x60000050509200000000000210200000008122000000000000009000000180e20000000434c520000000001091020000000000005000000001210000000000c51010000000000002000000010910600000000000090000000012102000000000000700000404c1200000005150c200000000381220200000000000040000000000008000005340a20000000000000030000000000003000004348520000000524c42000000000000001000000080e20000000514c020000000000000090000000000007000000010c102
  | 7, 1, 10 => 0x530122000000000000006000005400e200000005301220000000001011020000000101102000000080e200000004350c20200000000000040000000012101000000000e100000005250c20200000001051010000000000001000000000000a0000000000008000000000000500000001051010000042412200000000000000a0000000000008000005440e20200000000000020000040481202000000000e1020000000000006000004300620000000001091010000000000008000000000000700000000000040000000000009
  | 7, 1, 11 => 0x4000000000000600000001011030000000101100000000000000c0000050505200000000000000500000434c1200000000180a20000000000121010000000000000000000000000a000004140e200000000000e10000000000000050000000000001000000000000c000004340e2000000000002100000000180a20000000414412000000053412200000004240e20000000525002000000000000008000000180a200000000000e1020000000000004000000180a2000000053412200000000000000700000058c9200
  | 7, 1, 12 => 0x21030000000000007000000000e1020000000000009000000590c200000000010c100000005240e200000000010c10300000000000050000042505200000000180a20100000000000070000000000002000004350c20000000000c91020000000000008000004350c2000000000109103000004350c200000005400e2000000041402200000000000e10100000000c9103000000000000400000001001000000000000004000004350c20000000000c1100000005050c20100000540c120000000000000060000000000005
  | 7, 1, 13 => 0xa0000000000007000000381220000000000c4101000000000000600000000000050000003812200000000010c10300000008062000000003812200000000000e1020000000012102000004350c200000000180a20000000504122000000053412200000000000000800000000000080000054041200000005050c2000000000000001000000010c10100000000000050000000000007000005440e2000000003812200000005301220000000028122020000005905200000000010d10200000001091020000000109102
  | 7, 1, 14 => 0x1041220000000000121030000053500200000004148520000000000121010000000000008000000000000600000000000010000000000006000000000000600000000000020000000012101000000010c103000000000e102000005010d200000005010d200000000081220300000000000050000000012103000000010510100000000000000000000000000000005050c201000000010c100000005440e203000000001210200000000c910200000000000040000000000004000000000000a0000042501200000004350c200
  | 7, 1, 15 => 0x1091010000000101100000005310120000000424812000000000000005000005150c2000000000000002000001040e2000000000000009000005050c203000000000000a0000000000007000000000e10300000000000070000000101102000000010110200000000851000000020406200000000000e100000004350c2000000001812201000000000610100000404c920000000000000060000000000007000000080e203000000010c100000000010c103000000000000000000000121020000000000001000005240e200
  | 7, 2, 0 => 0x424c9201000000000000c00000000000030000003812200000000000000100000414c520000000000000090000000000005000004140e200000000010c101000000000000900000435012000000054041200000005041220000000000000050000000085101000000010c10100000059052000000000000005000000000000a00000404c0200000005150c200000000180e2010000042505200000000000a102000005050c20000000000000020000041412200000005240e200000005150c20100000000000090000000000000
  | 7, 2, 1 => 0x5240e20000000104122000000000109101000004300e200000000010c10200000414022000000000000002000000000000c000005050c2000000000000004000005440e202000005310520000000000000010000053101200000004350c2000000000000010000000000a10300000000000000000000000004000000000000300000540022000000000000001000005050c200000000010910300000001091030000000105100000000001210300000000000000000043012200000000000000300000540c52000000030406200
  | 7, 2, 2 => 0x41412200000000000a10100000000121020000000101102000001040e2000000000000009000000000a102000005150c202000000000000e00000540c92000000000012101000000000e1010000042481200000000000000800000204062000000000109103000005440e2010000000105101000000000000400000000000030000002812202000000010910100000001091010000000000004000000080620000000000061000000000000006000000180e2000000000006100000000000000400000544852000000000006101
  | 7, 2, 3 => 0x10d101000000000000900000540c52000000040481203000000000000500000424812000000000000004000000010110300000414c5200000005440e200000000280e200000004140e20000000001091030000005881200000000000a101000005050c2000000000000001000000000000b00000001051010000000000004000000000000a000000000e10200000000121030000000109102000000010d103000000000a102000005150c20000000000000000000000000002000000280e20200000028122000000000000007
  | 7, 2, 4 => 0x6000005050c2000000000105101000000000000c0000000109102000005250c20200000000000090000042441200000000010510100000000000070000000812200000004248120200000000000080000000000004000000010c1000000000000008000004140a200000005050c200000000010c100000000000000300000434c520000000424c92000000000000006000005050c2000000000000009000000000e101000005341220000000424812000000000109101000000180a20100000540c12020000003806200
  | 7, 2, 5 => 0x424812000000000012101000000000e102000002140e200000000000000900000425052000000000000007000000080a20000000000c110200000000c5101000005050c2000000000002103000000000000200000404062000000000012103000004350c201000000000000a000004350c200000005050c2020000000000009000000590d200000004350c200000000080e200000000180e20000000214122000000000000003000000000e10100000000000090000054085200000000000a101000005050c2020000005901200
  | 7, 2, 6 => 0x8510100000000c910300000540852000000042481200000000010c101000000081220000000000061010000030412200000000010c102000000080620000000000000050000000006100000004140a20000000000000020000000006100000000000e103000000010910100000001091030000003812201000000000e101000000008510100000000c11020000000000005000005150c202000000000e1030000040481203000000000e101000000000000e00000404c1200000000000000c00000214022000000000000001
  | 7, 2, 7 => 0xe10000000000811020000050504200000000000a10300000000000040000053101202000000010d102000000000e103000005440e2000000000000003000004148120000000000000030000000109100000000010c1010000000012103000000010510100000008122000000000012100000005050c20000000000061010000000806200000000381220000000000121000000000000004000000080620000000001091020000000000009000000010d102000003040e20000000404062000000000012103000004040e200
  | 7, 2, 8 => 0x5050c20200000001011030000000000007000000000000800000000000070000032412200000000381220000000000c9101000000000001000000000121010000043485200000000010c1010000000000005000005440e2000000000109101000000000000400000000000070000000000009000004340220000000540c9201000004050c20000000435012000000000101102000000000000700000000000050000000000000000000080e2000000000000007000000000e100000005241220000000000000080000000806200
  | 7, 2, 9 => 0x300000544c12000000040412200000005040e20000000000000090000042481203000000000e102000000010c102000000381220000000000000090000000000008000000080e20000000524122000000000000008000000010c1020000000000008000000000000a000000010d10100000000000040000000000007000003240e20000000000000070000000000003000000080e2020000000000001000000000000700000000000030000000000009000005440e201000000000000800000544c8200000000000a102
  | 7, 2, 10 => 0x1011030000000000006000004300220000000000000050000000002100000000000e102000000010c103000000000210200000000000060000005885200000005050c202000005050c20100000414412000000000000005000004040e200000000000000800000000021020000041441200000000010510100000000000070000000012101000004350c20300000000000040000000806200000000010c1010000000012102000005010d2000000000100102000000000e101000000000000500000544022000000000000009
  | 7, 2, 11 => 0x80e200000005244120000000000000050000000000000000000000000500000424812000000043402200000000010410100000000000080000000000009000000000e1000000000000001000000000000400000404c92000000000109102000000010010300000000000050000000812200000005040e200000000000000300000534852000000000012102000000000000a00000000000040000000000004000004048120200000531012000000000012100000000000000500000000000070000000012100000000000000a
  | 7, 2, 12 => 0x12103000000080e200000000010d10300000000000040000020441200000000000000a0000000012101000004040e200000000000e10100000000c1102000000000000a0000043501200000000000e10100000434c9200000000000000900000008122000000000000002000000010110200000008122000000000000007000000000e10100000544c1200000000000e1020000040412200000000000000700000000061010000000000006000005440e2000000000012101000005150c20100000000000050000000085101
  | 7, 2, 13 => 0x80000000101102000005440e2000000000000004000000080e2000000000000003000000010c1020000000006101000000000e1030000000085101000000000000600000000121000000000006101000000010c1020000000000009000000000e101000005304120000000000c9102000000010d1020000000812202000005440e20000000000000020000000012102000000000610100000000000090000000000001000000000e101000000080e2000000000000007000002044120000000008122000000005885200
  | 7, 2, 14 => 0x5000000180e2010000054485200000005308520000000544852000000000000004000000000000900000434c92000000000000000000000001210200000000000040000000000008000005440e200000000010c1010000000006101000000000a10300000524412000000000000000000000000000400000001091020000000012103000000010910100000000c910200000505042000000000109109000000080e2020000000109103000000000e10200000000061010000031402200000005440e200000005440e200
  | 7, 2, 15 => 0xc8103000005304120000000404852000000000000004000000000610100000000000030000000012102000004048120000000544842000000000000005000000000a10300000000000010000000000003000005010d2030000000000007000000000000300000544c12000000001812200000005440e20000000000000090000043485200000000010d10200000000021000000000000006000000080620000000544c92000000021402200000000000000600000000000000000000000006000002044120000000058c9200
  | 7, 3, 0 => 0x1210100000000000050000043406200000000000000c000000000000700000000121010000001812201000000001210100000001091010000000000005000000180e200000000000000900000414c52000000054485200000000080a202000000000e10200000000000090000042481200000000000000000000000000090000000109102000004350c201000000000e1010000000000009000005310120300000404062000000000000004000005150c200000000000000200000530412000000000000005000000000e100
  | 7, 3, 1 => 0x109102000005150c200000000000000400000530412000000000012102000000000000400000000121000000000000001000000588520000000000000040000000000006000002140e2000000000109101000000000000900000000000080000043006200000000000000600000000061010000000000007000000000000000000000000050000000000009000004044120000000000000080000000006101000002141220000000001011030000040441200000005050c203000000000e101000000000e1010000030406200
  | 7, 3, 2 => 0x7000000080e200000000000e1010000050412200000003040620000000000061010000000000009000000001210300000404c1202000000010c10100000000000050000000000006000000081220200000000000010000000006101000000590c200000000000e1010000000000004000000000e1010000000000004000000000000600000000000010000000000007000000180e20000000000000010000000012101000005400e200000000010110000000000000080000000000006000005040e2000000000012101
  | 7, 3, 3 => 0x10d1000000001812200000000000000500000000121010000043085200000000010c10100000000000070000000812200000005440e201000005400e20000000000000060000000000000000002140e200000004040e2000000043006200000005040e200000004300e2000000003812201000000010c101000000000e103000000080e2020000000000009000000000000500000000000040000000000004000004140a20000000214122000000040441200000005150c201000000000000800000544c12000000005905200
  | 7, 3, 4 => 0x121020000000000005000005150c20000000000c51010000000000004000005150c2000000000000008000000010d1010000000000007000000590120000000000000070000040412200000000181220000000000000070000000000005000005041220000000000121010000003812200000000590c2000000000000009000000180e20000000000000060000000000001000004350c200000005150c20000000434062000000000100102000000000e1030000000000008000000010d10100000430022000000054441200
  | 7, 3, 5 => 0x10d1010000000012101000005440e20100000058c120000000058c120000000000000050000000000008000000180e20000000544c52000000030412200000000000e102000000000e1030000000000005000004341220000000000121010000000000001000005150c200000005050c20100000048022000000000000008000004350c201000004040e200000000000000500000001091020000053085200000000180e200000005250c200000000381220000000018122000000053085200000005000e2000000000000004
  | 7, 3, 6 => 0xe1010000000000007000000010110200000000021020000000109102000000000210200000038122020000000012101000000000e1010000000000007000000081220000000430122000000000000009000004350c200000005250c202000000010d1010000000012101000003040e200000005448420000000324c5200000005150c200000000000000600000000000050000003812201000000001210000000001011000000000002100000000001210000000001011020000040481200000000010c10200000058c1200
  | 7, 3, 7 => 0x181220000000058c1200000005050c200000000010110000000000000060000030412200000000001210100000000061000000000000002000000000e10200000540c1200000000000000700000001011030000000806200000005001220000000000000040000000002100000000010910100000404c1200000000180a2000000003812200000005308520000000000121010000053412200000000000e103000005301220000000059012000000000000006000004300e20000000000000040000000000006
  | 7, 3, 8 => 0x61010000000000009000005050c2000000000105101000002040620000000304852000000043402200000000180a200000000010d10100000434c1202000005010d200000000000a102000000000e103000000180e200000004350c2000000000002102000004350c20000000430122000000000002100000005150c200000003040e200000000000e10100000000000010000000000000000000000000a00000000000040000000109101000000180a2000000000085101000000000000a000000000e1010000054480200
  | 7, 3, 9 => 0x10412200000000010810200000000021020000000000008000004340e2000000000000005000000000000700000540c12000000000000007000000010d101000000000000a000000000e101000000381220000000000000090000000000007000004350c200000004350c202000004350c20000000434122000000000000004000005400e20200000534122000000053484200000004300e2000000053012200000005348520000000000000060000000000004000005050c200000005041220000000000000010000000000007
  | 7, 3, 10 => 0x1000000590d2000000000000009000000590d20000000038122000000050412200000005050c20000000000000090000000002103000005050c200000005240e2000000050412200000005301220000000000021020000000000009000005440e200000005010d20200000000000000000000000001000001040e200000000381220000000000000060000000000006000000010c101000004350c202000000381220000000434c1200000000000000500000000000090000000000004000000280e202000004350c200
  | 7, 3, 11 => 0xe102000000010110300000324c520000000404852000000040441200000000010d101000005010d2000000032406200000005440e20000000000000090000052504200000000000a100000000010c102000000010d10200000304852000000053101200000003140e200000005050c2000000053101200000000010910100000000000010000000000006000000000a102000000180a200000004044120000000000c0102000003141220000000000000090000000000009000000590d200000000010d101000004350c200
  | 7, 3, 12 => 0x434c12000000000000008000000000210200000000021020000000000000000000000e1000000000012101000000590d200000000080e200000000010c1010000000000008000000000000400000000121010000000000002000005150c2000000000000007000000590d20000000000000040000000012101000000000000200000000121000000050412200000000000e101000004350c2000000053012200000000081220000000000c9103000000000000a00000430852000000000000006000000010d1010000000000007
  | 7, 3, 13 => 0x534852000000000000004000005050c200000000000000100000000000070000000000009000005050c2000000000000000000000280e202000000000e101000000010d10100000324c520000000424812020000002812202000000000000800000000411000000000000007000000000a102000000000000c000000001210200000000000020000000012101000000008510100000000000010000000000006000000000e1020000000002100000000010c1000000053101200000000381220000000000000060000000000009
  | 7, 3, 14 => 0x3812202000000000e1010000042505200000000000000a00000435012000000000000005000005050c20000000000000090000000000004000004040e2000000000000001000005050c202000000000000500000000000080000000000000000000590c2000000043402200000004350c202000000180a2000000000000001000005350020000000001051010000000012101000005050c200000004340e2000000000000008000000000000500000000121000000040412200000004350c2000000000000005000000000000a
  | 7, 3, 15 => 0x80000000000001000000000e1010000050484200000000010d102000005400e201000000000e101000000000000400000000000050000000012101000000000000a00000008122000000003812200000000000e1010000000000004000000000e1000000000101106000000000000a00000000000060000031481200000000590d2000000000000000000004350c200000005050c200000000001210100000434122000000000000000000000000a102000000000e10100000531012000000053485200
  | 7, 4, 0 => 0x7000005340220000000000000000000054085200000000000000a0000000000009000000000000900000544c020000000000000000000000012101000000000000600000000000010000053485200
  | 8, 0, 0 => 0xc1103000000000e1030000000000003000000000000300000000c5100000000001210000000001011000000000105100000000000e1030000000012103000000000000000000000000090000000081100000000001210000000000411000000000012101000000000e103000000000000300000000c5100000000000e1000000000012102000000001210300000000811000000000000002000000000000100000000000020000000000001000000001210000000000c11020000000000002000000000a1030000000085100
  | 8, 0, 1 => 0x10d1000000000000006000000000000200000000000070000000000000000000000e100000000000000600000000000020000000000001000000010d1000000000109100000000010d10100000001011020000000109103000000000a10000000000000010000000109101000000000a10000000001011000000000000001000000000000900000000000000000000081103000000010c10300000000c9100000000010110000000000c910100000000000060000000101100000000000610100000000000020000000000002
  | 8, 0, 2 => 0x5000000000210000000001091030000000081100000000000000300000000000000000000000002000000010c1010000000101100000000008110300000000121000000000000005000000001210100000000000020000000000002000000010d101000000000a101000000000e10300000000000060000000000009000000010c100000000000000500000000811020000000002102000000000210000000000121030000000000006000000000210000000000c910100000000c110000000000021000000000000006
  | 8, 0, 3 => 0x2000000000000200000000c910200000000c910000000000c9100000000000000300000000c910000000000000010000000000002000000001210200000000c510000000000c9100000000000000100000000000010000000000002000000000a10000000000000060000000000003000000000e10100000000000040000000000001000000000e1020000000006100000000001210100000000061010000000012101000000000e101000000000000e00000000c5100000000000000500000000851010000000012102
  | 8, 0, 4 => 0x1000000000000300000000000090000000000002000000000000200000000c91000000000109103000000000e1020000000085100000000000a1020000000000002000000000000300000000000040000000000001000000008510000000000000090000000085100000000010d102000000010d100000000010d100000000010d1000000000105101000000010d100000000010110200000000c91010000000000003000000000000000000000000030000000085100000000000610100000000c91030000000000002
  | 8, 0, 5 => 0xc110000000000121000000000041100000000008110200000000000010000000000000000000010910000000000061000000000006100000000000e100000000000610000000000851000000000006100000000000000c000000000e100000000000e1010000000000007000000010c101000000001210000000000121010000000000001000000010c10300000000000010000000012102000000001210000000000c910300000000121000000000012100000000010d1000000000000006000000000e1010000000012100
  | 8, 0, 6 => 0x10d100000000000210000000000000000000000105101000000010c10000000001011030000000000008000000000000200000000c11020000000006100000000010c10000000000c9101000000010c100000000000e100000000000000100000000c1100000000000e102000000000000100000000c5101000000000e10000000000c1100000000000000100000000c1100000000010c100000000000e1010000000000002000000000000100000001051000000000105101000000000e100000000000e1000000000012101
  | 8, 0, 7 => 0x4110000000000000030000000041100000000000210300000000000030000000000002000000000e100000000000000c0000000000001000000000e100000000000e1000000000000002000000000e1000000000000001000000010c1000000000012100000000001210000000000121000000000012101000000008110000000001011020000000012100000000010110300000000c1100000000000e10000000000000010000000000002000000010d10000000000000020000000109100000000010c102000000010d101
  | 8, 0, 8 => 0x10000000085101000000008110000000001091000000000085100000000010d1030000000109100000000000210000000001011000000000000004000000000000900000001091000000000000003000000000a10000000001051000000000000009000000010c1020000000041100000000010d10300000000c1102000000010c100000000000e100000000000e102000000000000200000000121000000000105100000000010510000000001051000000000006101000000004110000000000c51010000000041100
  | 8, 0, 9 => 0x101100000000000e1000000000000005000000010110000000000000090000000000006000000010c1030000000000005000000000e10000000000c1103000000000e103000000010910000000000021000000000000000000000000e1000000000000000000000000000300000000000060000000000006000000000000100000000c110000000000000070000000000002000000008510100000000000080000000085100000000000e101000000000000200000000c5100000000000000100000000000010000000012101
  | 8, 0, 10 => 0x4000000000000500000001091000000000000003000000010d1010000000002102000000000000200000000000070000000085101000000000210000000000000030000000109100000000000000100000000000010000000002100000000000210000000001011000000000000001000000010c101000000000000100000000021000000000085100000000000000000000000000000000000000001000000000e101000000000000c00000000000020000000000003000000000000600000001011000000000101100
  | 8, 0, 11 => 0x10000000000001000000010d102000000000000a000000010d1000000000000009000000000000700000000c110000000000000010000000105100000000000000a0000000085100000000010d10000000000851000000000109100000000010d1000000000085100000000000e1010000000000001000000000000600000000c9100000000010c1000000000000001000000010d10000000000c910000000000c110000000000000020000000000009000000000e10000000000c910000000001091030000000012101
  | 8, 0, 12 => 0xc1100000000010d100000000001210100000000c9100000000000e100000000000e1000000000006100000000000e100000000008510000000001011000000000006100000000000000100000000c91030000000081102000000010d100000000001210000000001011000000000012102000000000610000000000121000000000000008000000000e101000000001210000000000121000000000085100000000000000a00000000000030000000002102000000010910100000000000010000000012100000000010c101
  | 8, 0, 13 => 0xe10000000000121000000000041100000000004110000000000121000000000012102000000000e1000000000000006000000010d10000000000121000000000105101000000000000e000000010c10000000000c9100000000000610000000000c11000000000000001000000010d10200000000851010000000000001000000000e100000000010c1000000000000006000000010c100000000010c100000000010c100000000001210000000000000010000000000001000000000000300000000c110000000000c1100
  | 8, 0, 14 => 0x12100000000000e102000000010d10100000000000010000000012102000000000e1000000000101100000000000a10200000000000010000000012100000000000e1000000000000008000000000e1000000000012100000000010c101000000010c1000000000000000000000000000500000000021000000000000001000000000e101000000010d100000000004110000000000c1100000000004110000000000c51000000000012100000000000e100
  | 9, 0, 0 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000100000000000020000000000003000000000000300000000000000000000000002
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_855 roots_855 9 s ws hint
  | 1 => checkCutEntry dom_863 roots_863 8 s ws hint
  | 2 => checkCutEntry dom_847 roots_847 8 s ws hint
  | 3 => checkCutEntry dom_835 roots_835 8 s ws hint
  | 4 => checkCutEntry dom_803 roots_803 6 s ws hint
  | 5 => checkCutEntry dom_592 roots_592 5 s ws hint
  | 6 => checkCutEntry dom_818 roots_818 6 s ws hint
  | 7 => checkCutEntry dom_820 roots_820 6 s ws hint
  | 8 => checkCutEntry dom_651 roots_651 5 s ws hint
  | 9 => checkCutEntry dom_862 roots_862 6 s ws hint
  | 10 => checkCutEntry dom_713 roots_713 5 s ws hint
  | 11 => checkCutEntry dom_701 roots_701 5 s ws hint
  | 12 => checkCutEntry dom_725 roots_725 5 s ws hint
  | 13 => checkCutEntry dom_641 roots_641 5 s ws hint
  | 14 => checkCutEntry dom_779 roots_779 5 s ws hint
  | 15 => checkCutEntry dom_697 roots_697 5 s ws hint
  | 16 => checkCutEntry dom_755 roots_755 5 s ws hint
  | 17 => checkCutEntry dom_786 roots_786 5 s ws hint
  | 18 => checkCutEntry dom_763 roots_763 6 s ws hint
  | 19 => checkCutEntry dom_739 roots_739 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_875 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_855 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_863 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_847 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_835 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_803 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_592 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_818 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_820 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_651 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_862 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_713 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_701 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_725 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_641 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_779 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_697 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_755 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_786 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_763 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_739 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_875 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_875 == dom_875) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_875 goalM u ys) : RunD dom_875 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_875 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 52 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 52 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 174 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 174 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 329 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 329 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 133 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 128 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 133 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 14 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_875 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_875 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_875 roots_875 goal_875 11 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_875 goal_875 := by
    have h0 : isConstB dom_875 goal_875 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_875
theorem low_875 : Lower dom_875 roots_875 goal_875 11 := S_875.noCircuit

def dom_878 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_878 : Nat := 0xfffffffffffffffafffefefcff000000
def roots_878 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_878 : Lower dom_878 roots_878 goal_878 12 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccccccccccccccccccc, 32, 34)] (by decide +kernel) (by decide +kernel) low_875

def top_dom : Nat := dom_878
def top_roots : List Nat := roots_878
def top_goal : Nat := goal_878
theorem top_low : Lower top_dom top_roots top_goal 12 := low_878

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem top_roots_bits : ∀ r : Fin 128, top_roots.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem top_dom_lt : ∀ r : Fin 128, top_dom.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst top_dom T)
    (hlow : Lower top_dom top_roots T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ top_roots, Avail mask256 top_roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates top_roots hfan 0 top_roots top_roots rfl hsup0
  set out := (execN C.gates top_roots).getD C.output 0
  have hout : out &&& top_dom = T &&& top_dom := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [top_dom_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates top_roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [top_roots_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates top_roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates top_roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : top_dom.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h128 : top_dom < 2 ^ 128 := by decide
        exact lt_of_lt_of_le h128 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates top_roots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd127 : top_dom &&& mask256 = top_dom := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& top_dom = T &&& top_dom := by
    rw [Nat.and_assoc, Nat.and_comm mask256 top_dom, hd127, hout]
  have hnc_m : ¬ IsConst top_dom (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd127]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws127 : ∀ w ∈ ws, Avail top_dom top_roots w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 top_dom, hd127]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd127 hd127 hnc_m hrun (show NatReach top_dom top_roots 0 top_roots from rfl) hws127
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463371140604475830435840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT7 : ∀ r : Fin 128, top_goal.testBit r.val = (340282366920938463371140604475830435840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463371140604475830435840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (340282366920938463371140604475830435840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) top_goal 12 hT7 (by unfold IsConst; decide) top_low

end PEqualNP.Outside.V_meta_112313__k12_aux

theorem PEqualNP.Outside.V_meta_112313__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463371140604475830435840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463371140604475830435840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112313__k12_aux.upper, PEqualNP.Outside.V_meta_112313__k12_aux.lower⟩
