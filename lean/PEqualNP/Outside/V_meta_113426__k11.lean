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
namespace PEqualNP.Outside.V_meta_113426__k11_aux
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

def dom_403 : Nat := 0x50500000505000000000000000000000
def goal_403 : Nat := 0x50400000400000000000000000000000
def roots_403 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_403
def pairsG : List (Nat × Nat) := [(86, 94), (86, 118), (92, 94), (92, 124), (116, 118), (116, 124), (84, 94), (84, 118), (84, 124), (86, 126), (92, 126), (116, 126)]
def r1sG : List Nat := [86, 86, 92, 92, 116, 116, 84, 84, 84, 86, 92, 116]
def r2sG : List Nat := [94, 118, 94, 124, 118, 124, 94, 118, 124, 126, 126, 126]
def mpG : Nat := 0xfff
def pool6G : List Nat := [127939936810590, 127939934846070, 127939936411260]
def xsM : List Nat := roots_403.map (· &&& dom_403)
def goalM : Nat := goal_403 &&& dom_403
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x59b4f30d
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505000000000000000000000000000005000000050000000000000000000000040400000404000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_403 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_403 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff00, 24)], [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff00ff0000000000ff00ff00, 24)], [(0xcccccccc00000000cccccccc, 30), (0xff00ff0000000000ff00ff00, 24)], [(0xcccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_403 == dom_403) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_403 goalM u ys) : RunD dom_403 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_403 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_403 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_403 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_403 roots_403 goal_403 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_403 goal_403 := by
    have h0 : isConstB dom_403 goal_403 = false := by decide +kernel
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
end S_403
theorem low_403 : Lower dom_403 roots_403 goal_403 4 := S_403.noCircuit

def dom_456 : Nat := 0x40404040404040400000000000000000
def goal_456 : Nat := 0x40404000400000000000000000000000
def roots_456 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_456 : Lower dom_456 roots_456 goal_456 4 :=
  lower_iso [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_403

def dom_559 : Nat := 0x80808080000000008080808000000000
def goal_559 : Nat := 0x80808000000000008000000000000000
def roots_559 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_559 : Lower dom_559 roots_559 goal_559 4 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_403

def dom_560 : Nat := 0x40404040000000004040404000000000
def goal_560 : Nat := 0x40404000000000004000000000000000
def roots_560 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_560 : Lower dom_560 roots_560 goal_560 4 :=
  lower_iso [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_403

def dom_561 : Nat := 0x20202020000000002020202000000000
def goal_561 : Nat := 0x20202000000000002000000000000000
def roots_561 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_561 : Lower dom_561 roots_561 goal_561 4 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0x33333333333333333333333333333333, 2), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_403

def dom_595 : Nat := 0x22000000220000002200000022000000
def goal_595 : Nat := 0x22000000200000002000000000000000
def roots_595 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_595 : Lower dom_595 roots_595 goal_595 4 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0x33333333333333333333333333333333, 2), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff00, 8), (0xff00ff00ff00ff00, 56), (0xff00ff0000000000ff00ff00, 24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_403

def dom_665 : Nat := 0xff000000ff00000000000000000000
def goal_665 : Nat := 0xee000000a000000000000000000000
def roots_665 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
namespace S_665
def pairsG : List (Nat × Nat) := [(81, 85), (81, 113), (82, 114), (83, 87), (83, 115), (84, 85), (86, 87), (86, 118), (112, 113), (112, 114), (116, 117), (116, 118)]
def r1sG : List Nat := [81, 81, 82, 83, 83, 84, 86, 86, 112, 112, 116, 116]
def r2sG : List Nat := [85, 113, 114, 87, 115, 85, 87, 118, 113, 114, 117, 118]
def mpG : Nat := 0xfff
def pool6G : List Nat := [91613018806101, 91613018878295, 91613018944113, 91613019075442, 91613019141491, 91613016979061, 91613017101686]
def xsM : List Nat := roots_665.map (· &&& dom_665)
def goalM : Nat := goal_665 &&& dom_665
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x55e59e7c
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000000000000000000000000000f0000000f00000000000000000000000cc000000cc0000000000000000000000aa000000aa00000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000ce000000000000000dc000000000000001b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf960000000000000ce90000000000000adc000000000000057b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 4 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 4 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_665 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_665 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa, 31), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_665 == dom_665) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_665 goalM u ys) : RunD dom_665 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_665 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_665 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_665 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_665 roots_665 goal_665 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_665 goal_665 := by
    have h0 : isConstB dom_665 goal_665 = false := by decide +kernel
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
end S_665
theorem low_665 : Lower dom_665 roots_665 goal_665 4 := S_665.noCircuit

def dom_668 : Nat := 0xf0f00000f0f000000000000000000000
def goal_668 : Nat := 0xf0e00000e0a000000000000000000000
def roots_668 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_668 : Lower dom_668 roots_668 goal_668 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a000000000000000000000, 84, 85)] (by decide +kernel) (by decide +kernel) low_403

def dom_680 : Nat := 0x55550000555500000000000000000000
def goal_680 : Nat := 0x55440000400000000000000000000000
def roots_680 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_680 : Lower dom_680 roots_680 goal_680 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50500000505000000000000000000000, 90, 94)] (by decide +kernel) (by decide +kernel) low_403

def dom_702 : Nat := 0xc0c0c0c0c0c0c0c00000000000000000
def goal_702 : Nat := 0xc0c0c000c08000000000000000000000
def roots_702 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_702 : Lower dom_702 roots_702 goal_702 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80808080808080800000000000000000, 86, 87)] (by decide +kernel) (by decide +kernel) low_456

def dom_709 : Nat := 0x50505050505050500000000000000000
def goal_709 : Nat := 0x50405000400000000000000000000000
def roots_709 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_709 : Lower dom_709 roots_709 goal_709 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50500000505000000000000000000000, 78, 94)] (by decide +kernel) (by decide +kernel) low_403

def dom_765 : Nat := 0xc0c0c0c000000000c0c0c0c000000000
def goal_765 : Nat := 0xc0c0c00000000000c000000000000000
def roots_765 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_765 : Lower dom_765 roots_765 goal_765 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_559

def dom_766 : Nat := 0x30303030000000003030303000000000
def goal_766 : Nat := 0x30203000000000003000000000000000
def roots_766 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_766 : Lower dom_766 roots_766 goal_766 5 :=
  lower_iso [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x22222222222222222222222222222222, 1), (0xcccc0000cccc0000cccc0000cccc, 14), (0xff00ff0000000000ff00ff00, 24), (0xff00ff00ff00ff00, 56)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_680

def dom_772 : Nat := 0x50505050000000005050505000000000
def goal_772 : Nat := 0x50405000000000005000000000000000
def roots_772 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_772 : Lower dom_772 roots_772 goal_772 5 :=
  lower_iso [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc, 14), (0xff00ff0000000000ff00ff00, 24), (0xff00ff00ff00ff00, 56)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_680

def dom_811 : Nat := 0x50500000505000005050000050500000
def goal_811 : Nat := 0x50400000400000005000000040000000
def roots_811 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_811 : Lower dom_811 roots_811 goal_811 5 :=
  lower_iso [(0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff0000000000ff00ff00, 24), (0xf0f0f0f0f0f0f0f0, 60)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_680

def dom_827 : Nat := 0x30003000300030003000300030003000
def goal_827 : Nat := 0x30003000200000003000000000000000
def roots_827 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_827 : Lower dom_827 roots_827 goal_827 5 :=
  lower_iso [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x22222222222222222222222222222222, 1), (0xcccc0000cccc0000cccc0000cccc, 14), (0xff00ff00ff00ff00, 56)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_680

def dom_834 : Nat := 0xa000a000a000a000a000a000a000a000
def goal_834 : Nat := 0xa000a000a0000000a000000080000000
def roots_834 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_834 : Lower dom_834 roots_834 goal_834 5 :=
  lower_iso [(0x22222222222222222222222222222222, 1), (0xff00ff00ff00ff00, 56), (0xff00ff0000000000ff00ff00, 24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_702

def dom_835 : Nat := 0x50005000500050005000500050005000
def goal_835 : Nat := 0x50005000400000005000000040000000
def roots_835 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_835 : Lower dom_835 roots_835 goal_835 4 :=
  lower_iso [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xaaaaaaaaaaaaaaaa, 63), (0xf0f0f0f000000000f0f0f0f0, 28), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_665

def dom_849 : Nat := 0x80808080808080808080808080808080
def goal_849 : Nat := 0x80808000808000008000000080000000
def roots_849 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_849 : Lower dom_849 roots_849 goal_849 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf0f0f0f0f0f0f0f0, 60), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f0, 4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_680

def dom_850 : Nat := 0x40404040404040404040404040404040
def goal_850 : Nat := 0x40404000400000004000000040000000
def roots_850 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_850 : Lower dom_850 roots_850 goal_850 5 :=
  lower_iso [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccccccccccccccc, 62), (0xffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc, 14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_709

def dom_851 : Nat := 0x20202020202020202020202020202020
def goal_851 : Nat := 0x20202000202000002000000000000000
def roots_851 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_851 : Lower dom_851 roots_851 goal_851 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0x33333333333333333333333333333333, 2), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccccccccccccccc, 62), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_709

def dom_867 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal_867 : Nat := 0xf0e0f000e0a000000000000000000000
def roots_867 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_867 : Lower dom_867 roots_867 goal_867 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a00000000000000000, 84, 85), (0xf0f00000f0f000000000000000000000, 69, 85)] (by decide +kernel) (by decide +kernel) low_403

def dom_885 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def goal_885 : Nat := 0xf0e0f00000000000f000000000000000
def roots_885 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_885 : Lower dom_885 roots_885 goal_885 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000a0a0a0a000000000, 116, 117), (0xc0c0c0c000000000c0c0c0c000000000, 116, 118)] (by decide +kernel) (by decide +kernel) low_559

def dom_896 : Nat := 0xff000000ff000000ff000000ff000000
def goal_896 : Nat := 0xff000000e0000000f0000000c0000000
def roots_896 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_896 : Lower dom_896 roots_896 goal_896 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000aa000000aa000000, 92, 93), (0xcc000000cc000000cc000000cc000000, 28, 30)] (by decide +kernel) (by decide +kernel) low_595

def dom_899 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def goal_899 : Nat := 0xf0e00000e0a00000f0000000c0000000
def roots_899 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_899 : Lower dom_899 roots_899 goal_899 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000a0a00000a0a00000, 84, 85), (0xf0f00000f0f000000000000000000000, 21, 85)] (by decide +kernel) (by decide +kernel) low_403

def dom_911 : Nat := 0xf000f000f000f000f000f000f000f000
def goal_911 : Nat := 0xf000f000e0000000f0000000c0000000
def roots_911 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_911 : Lower dom_911 roots_911 goal_911 6 :=
  lower_iso [(0xf000f000f000f000f000f000f000f0, 4), (0xf0f00000f0f00000f0f00000f0f0, 12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_896

def dom_923 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def goal_923 : Nat := 0xc0c0c000c0800000c0000000c0000000
def roots_923 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_923
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (22, 30), (23, 31), (23, 87), (46, 62), (46, 110), (47, 63), (47, 111), (54, 62), (54, 118), (55, 63), (55, 119), (71, 87), (78, 94), (78, 110), (79, 95), (79, 111), (86, 87), (86, 94), (86, 118), (102, 110), (102, 118), (103, 111), (103, 119)]
def r1sG : List Nat := [14, 15, 22, 23, 23, 46, 46, 47, 47, 54, 54, 55, 55, 71, 78, 78, 79, 79, 86, 86, 86, 102, 102, 103, 103]
def r2sG : List Nat := [30, 31, 30, 31, 87, 62, 110, 63, 111, 62, 118, 63, 119, 87, 94, 110, 95, 111, 87, 94, 118, 110, 118, 111, 119]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [24253919272734, 24253920919358, 24253921451607, 24253922504287, 24253923030639, 24253917240951]
def xsM : List Nat := roots_923.map (· &&& dom_923)
def goalM : Nat := goal_923 &&& dom_923
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xaba62c4a
  | 4, 0, 0 => 0xe78e30e8dccc73823dfa61cb
  | 5, 0, 0 => 0xf1e7eb26d2cd13436f20a9036769d6cf4a084b8b44ccaa40
  | 6, 0, 0 => 0x8935cd87
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000c0c0c0c0c0c0c0c00000000000000000c0c0c000c0c0c000c0c0c000c0c0c000c0c0c0c000000000c0c0c0c000000000c0c0c000c0c0c0000000000000000000c0000000c0000000c0000000c000000080808080808080808080808080808080
  | 0, 1 => 0xc000c000c000c000c000c000c000c00000c0c00000c0c00000c0c00000c0c0c0c0c00000000000c0c0c00000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x587605327605534105
  | 5, 0, 0 => 0x5370a553761065347606537609653760a60536095
  | 6, 0, 0 => 0x537605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c1e1c000000000003c1e30000000001ffe00000000000001fdfff0000000001e01fe000000000001fc0000000000000000000000000000183399a
  | 0, 1 => 0x1fc3e1c0000000001e3e1e30000000000001fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15d7ebf0000000000abcbef0000000001fff5500000000001ffffff0000000001f29fe00000000001fff5500000000000094aaf000000000187399a
  | 0, 1 => 0x15434100000000000a281400000000001f29fe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 11 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 11 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe8cc95008935cd8777504ff8751dd5f74986010d38c44a1f1bfb33c1
  | 5, 0, 0 => 0xff430851f8b65a9ae7d024f1e301057dcffa63c7cec79ef6b918faecad875048aa750d88a9f4742aa9874a7d9230e98c8fd988fa8e2839af8935cd87869f8b1c76d4ad056447eab3436f803b41af32743e191a3e3cdc887c3ca525c83b7260f7391372d51d40afc6169f362b0a36ada70a29eb0401cc3fc4
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30000000000002000000000000100000000000000000000000002
  | 5, 0, 0 => 0x100000000000010000000000001000000000000100000000000000000000000000000000000000400000000000000000000000001000000000000000000000000020000000000001000000000000300000000000000000000000000000000000000400000000000000000000000001000000000000400000000000010000000000001000000000000000000000000000000000000000000000000000300000000000030000000000002000000000000000000000000000000000000000
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_850 roots_850 5 s ws hint
  | 1 => checkCutEntry dom_702 roots_702 5 s ws hint
  | 2 => checkCutEntry dom_849 roots_849 5 s ws hint
  | 3 => checkCutEntry dom_765 roots_765 4 s ws hint
  | 4 => checkCutEntry dom_560 roots_560 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_923 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_850 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_702 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_849 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_765 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_560 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_923 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_923 goalM u ys) : RunD dom_923 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_923 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_923 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_923 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_923 roots_923 goal_923 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_923 goal_923 := by
    have h0 : isConstB dom_923 goal_923 = false := by decide +kernel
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
end S_923
theorem low_923 : Lower dom_923 roots_923 goal_923 7 := S_923.noCircuit

def dom_924 : Nat := 0x30303030303030303030303030303030
def goal_924 : Nat := 0x30203000202000003000000000000000
def roots_924 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_924 : Lower dom_924 roots_924 goal_924 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x20202020202020202020202020202020, 84, 85), (0x30303030000000003030303000000000, 28, 60)] (by decide +kernel) (by decide +kernel) low_561

def dom_927 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def goal_927 : Nat := 0xa0a0a000a0a00000a000000080000000
def roots_927 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_927 : Lower dom_927 roots_927 goal_927 7 :=
  lower_iso [(0x22222222222222222222222222222222, 1), (0xff00ff00ff00ff00, 56)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_923

def dom_928 : Nat := 0x50505050505050505050505050505050
def goal_928 : Nat := 0x50405000400000005000000040000000
def roots_928 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_928
def pairsG : List (Nat × Nat) := [(14, 30), (22, 30), (28, 30), (28, 60), (44, 60), (44, 108), (46, 62), (46, 110), (52, 60), (54, 62), (54, 118), (76, 108), (78, 94), (78, 110), (86, 94), (86, 118), (92, 94), (92, 124), (100, 108), (102, 110), (102, 118), (116, 118), (116, 124)]
def r1sG : List Nat := [14, 22, 28, 28, 44, 44, 46, 46, 52, 54, 54, 76, 78, 78, 86, 86, 92, 92, 100, 102, 102, 116, 116]
def r2sG : List Nat := [30, 30, 30, 60, 60, 108, 62, 110, 60, 62, 118, 108, 94, 110, 94, 118, 94, 124, 108, 110, 118, 118, 124]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [30881053817886, 30881056841278, 30881057500780, 30881051737206]
def xsM : List Nat := roots_928.map (· &&& dom_928)
def goalM : Nat := goal_928 &&& dom_928
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xe7ae4436
  | 6, 0, 0 => 0xb67692f6
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500050005000500050005000500050005050505050505050000000000000000050505050000000005050505000000000505000005050000050500000505000004040404040404040404040404040404000500050005000500050005000500050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x46a95
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 4
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x338fd00000000007ff80000000000007c07f0000000000063c70e000000000018f6c300000000007cc702
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4f7bff00000000007ffca000000000007eaff8000000000073d75f000000000039f6c70000000000308400
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 6 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 6 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
  | 4 => 1
  | 5 => 19
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb67692f6
  | 5, 0, 0 => 0xf07ff33cc344fa33b67692f6a43571228c2b319585ae473781694d5d7265d04166d0684053cdbe6a528e3f964e4b01a144b7902e36ff0a4c2a0c767b21e3ec111eeb7fef1bebf1b30c80999f
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x0
  | 5, 0, 0 => 0x100000000000000000000000003000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000200000000000010000000000002000000000000400000000000030000000000002000000000000100000000000000000000000000
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_850 roots_850 5 s ws hint
  | 1 => checkCutEntry dom_811 roots_811 5 s ws hint
  | 2 => checkCutEntry dom_709 roots_709 5 s ws hint
  | 3 => checkCutEntry dom_772 roots_772 5 s ws hint
  | 4 => checkCutEntry dom_835 roots_835 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_928 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_850 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_811 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_709 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_772 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_835 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_928 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc, 62), (0xffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_928 == dom_928) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_928 goalM u ys) : RunD dom_928 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_928 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_928 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_928 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_928 roots_928 goal_928 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_928 goal_928 := by
    have h0 : isConstB dom_928 goal_928 = false := by decide +kernel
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
end S_928
theorem low_928 : Lower dom_928 roots_928 goal_928 7 := S_928.noCircuit

def dom_943 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal_943 : Nat := 0xf0e0f000e0a00000f0000000c0000000
def roots_943 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_943
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (21, 85), (22, 30), (23, 31), (23, 87), (28, 30), (28, 60), (29, 31), (29, 61), (29, 93), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (52, 60), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (69, 85), (71, 87), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (84, 85), (86, 87), (86, 94), (86, 118), (92, 93), (92, 94), (92, 124), (100, 108), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (116, 117), (116, 118), (116, 124)]
def r1sG : List Nat := [14, 15, 21, 22, 23, 23, 28, 28, 29, 29, 29, 44, 44, 45, 45, 46, 46, 47, 47, 52, 53, 53, 54, 54, 55, 55, 69, 71, 76, 77, 77, 78, 78, 79, 79, 84, 86, 86, 86, 92, 92, 92, 100, 101, 101, 102, 102, 103, 103, 116, 116, 116]
def r2sG : List Nat := [30, 31, 85, 30, 31, 87, 30, 60, 31, 61, 93, 60, 108, 61, 109, 62, 110, 63, 111, 60, 61, 117, 62, 118, 63, 119, 85, 87, 108, 93, 109, 94, 110, 95, 111, 85, 87, 94, 118, 93, 94, 124, 108, 109, 117, 110, 118, 111, 119, 117, 118, 124]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [127914263453302, 49603876248893, 60705459216158, 51875107118878, 87196817642782, 60705829907486, 32007427413278, 94618386767646, 49603876246845, 16553732429086, 51803151146527, 16554754128926, 113688041561886, 23154407513886, 23154409160510, 23154409823837, 23154410876525, 23154411730806]
def xsM : List Nat := roots_943.map (· &&& dom_943)
def goalM : Nat := goal_943 &&& dom_943
def NN : Nat → Nat
  | 3 => 2
  | 4 => 17
  | 5 => 65
  | 6 => 202
  | 7 => 222
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xeb6f55cf4bc60d08
  | 4, 0, 0 => 0xfb9d34f0fb1b7c12f4c32ec7ce249067ca3863afc758179db6282a25af32e9a4ace26af3ab3ad7fca2b1a16c790b0c4a527559ba4ae420c34a06d3d947c0d4f21bb398cc
  | 5, 0, 0 => 0xf85aa1adf725947af06bb1dfe51cdb99e30a7065e024444fd87fd73ed62f8770d2600204caaeab83c94373d9c8e224f2c7ab79d1c4298168c0a7306bbe5a2896bdc6e459bd86be24bc5272c9bc3f2508bb916704baf0ccf3b1ea24aeb0132d96ac7ac1b1a7359fe69ce4a8f69c38a7a89b202c089ad4286f96fe510f926b72e490cc360d9055c83f8debe9fb8dc6cb538d071fdf78d3926c715c990d67282cf366fb7ff65b11ffe450e2b8ac50c47c535017c73c4c195e724c0fba8748f8980e466ad0aa45f191d245dc86f63e7a98733bf897813642e8693044bd6c29ad2ea328d2e15628607b5426cce291249ed858216b3ad315aacbaf0bd12a66039d14ce
  | 5, 0, 1 => 0xfc476f94
  | 6, 0, 0 => 0x5595a6b55542c194542e815952de37b5525c957e4f4da1514e190e344c9172464c74fafc4a81f0384a3c2f244916ca2248a4d700488c39844705d9b540166da73e2b778f3cd99d663ac9e69a3a2b171c39ed6b1d36c5d7b13661d297360a2db3359f36de3499ab6433731d773267643d2d5a27962c5c32732ba82ffa2a7d53b1267daee7259d0e29239e4c5c224b7ec52211281a210050f4201bfb5f1e7b79fe1db0b1211d3baf4d1cd3e025180a85eb167b9524164e115515bfeb26147570f210db2b271033774c0a9a7ed80983f1e8095b0bb8058f64a7046043b903e0ebd70345157f0332d855028c69df024993b301de9cde0194cfe6012c85c501201731
  | 6, 0, 1 => 0x9ea1984f9d4036bd9b6d62759a18a35199d6f2fc995cf9539932eb349487363292e1292b924db5d4912ffc8790c54f4f90be97008fb988608eae9f498d3e1cfa8c20023f89caf957895adf90894165e985ddfe548571221884cdd01b845f24628413a34c80b486bc8048ae6a7f6aa0727e92a2497e097b957c65710078d6068a777be0417640cbc2741d5a6a73273e3872aa7e1f70b100846d19e2886d0d17b66cfc340e6ce272ab6c69659e6c5d5a536c49dd966bbf97b56a8671b169a4130a688422b86829cf21681918716733b777659c5f5361c5d293602473f85fde23ea5f91b4bd5cfdd7d85c157a715afdf37258a6f0c35750f11557319db4569a5f6e
  | 6, 0, 2 => 0xf2016ae9f019ac2befd6ba3aeddcdcd1eafc90bfe88d9f8de87a8607e675364ee5288551e423e11ce422e025e394ea3ce35076aae20aadf8e1ff5126e15b1f8ae148f987e116a62edff84ebddfeed727daceabe1dab4c72ad8485d60d7d47b18d756865ed6e6fbced509e296d3bf6862d19e57bcd0cb74b6d02051d7cc466f8dc86ae34ac58a9738c422f42dc32ae347c2ee912bc2e82afac0feb6fabfbda6b1bed9f1c4be91dd79bdd7238ebcc80995baa0ce1fba2a707bb7b040a6b2a86f54afd1781fad885f87ad03ec75acffe626abdc721fa93a2b48a6f46ebea6093ed2a5665cc6a4596241a33e4138a2da4260a0da7c88a047bd4d9ff0bf0a9f432464
  | 6, 0, 3 => 0xffff1c82fd2b09adfb4ce3e4fb042456f86c97d2f6d88fcaf5542523f52aff81f4e92e4ef3e3a2d4
  | 7, 0, 0 => 0x4af4bc774a98203c494d5abc4833505d48026a81473e8ef146f1bbe24409f87d43121f8e43004a4f421135df401170073f63a21b3e06a35f3dba73c03b3de1cd3a83139b3a6688153a2b171c36e176e4359f36de3407deba33be29b13252c94a321a25ad31a4a98430ca2ea8303236902e773d072e7527482dd87b0e2dbb3a7b2b591d2d2985150f28ef89622712702a26a0e987258eda7f239a8a43239617e122c14d33229a00c02228df6b2128a21620c2eb6d17ce95c5158cc0bc153370db1307448e11e0b6a1116310320fe7f4030e95db900e81d2a20e5ba5700c62e2d20c19662a0a97a43c0897522c07149a9e06c19dcf053b173e040aa75301de9cde
  | 7, 0, 1 => 0x91dc2f318c6f15a98bf5f8b18abe974387c4930c87a7c472868670c4867ceca486662386857bab0b855b6d4383e670fa83c8281e8382e86d81ab2be88101f2a580bb3b947e5e58347db0bd8e7bf3ea5d7b5ba72b7928290878863c7b78448c2678362dd9776138d1768d79dd74e1557772e04b0372342ae56fcc2c996d0d17b66c8fc9f16babb624698ee87168f8bcdc688422b86826a4f367c878ba672c70ee66fc79da669f09056359e7ac62737b8361f081976178f3fd6048ab146009a7e15f9d10a35f73c7165f359f905e10e5435b8c7f7c5afa2bd65ab0caa258356a2057ace550563ca78255e9796b53e72a7250078e1e4f81ea0c4c74fafc4b877bb2
  | 7, 0, 2 => 0xdc6c99b4da50967ed93f399cd8e78883d738c8e3d4985bf3d2513bfed19e57bcd1134ac2d09b2fddcd2bc741ccbe2744c6b3fc72c61175d3c5f9d076c59115bec31cde76c2b98e18c185f280c06cea50c02d35d5bf22701cbe65e7e7be039642bdb443b8bce7d91fbc2ca7cabc0ad3a4bc09a49abbd6ec57bb4f1b51b9d4a764b93c450bb743826db642f94ab4e0b5b5b3ce6027b3ac6471b22d018cb20069a3ae8deb01ae017c7fad8dadacab08d9d0aa44f101a93a2b48a4e6c549a27c08fea1bad29ca10c0def9f3faf719f121c479f04720f9e6cbb219c44bcb89ae6de3899b06cf2990e674995d69d8b94456929938502309338a223920c7c1291f5cffe
  | 7, 0, 3 => 0xfe598badfcb6dc41f9b16e93f9aad805f7aa5b53f5b069abf4e92e4ef4e29e80f3e2612bf2e30a1cf29c6034f1641d1def48c451ed5001b3ed22727eebc865c5e8da0227e8438eebe49d7857e41969dde2cddce3e1c2167fe13b91b7e0b72cdde04c3608dff42901dfc824d7dfb6ef88df46aa8edcc724d7
  | 8, 0, 0 => 0xff963b40f3fa59e6ecef6bcce04c3608dcc724d7d8857a38d3a696a5bdb443b8bb014a70a18a77a09ff38baa9d9009469a4485819219fd9b8c6f15a98a75240187a7c47270be74fd63e94435636b9dc661f0819754f1f02b53e72a7246f1bbe23254c39c2e75274826a0e987127577e40c25f32700967895
  | 9, 0, 0 => 0x3254c39c
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0a0f000a0a00000f0a0f000a0a00000f0000000f0000000f0000000f0000000f0e00000e0e00000f0c00000c0c00000f0a0f0a0a0a0a0a0f000f00000000000f0f0f0f0000000000000000000000000f0a00000a0a00000f000000000000000f000f000f000f000f000f000f000f000c0c00000c0c00000c0c00000c0c00000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f000f0f000000000000000000000f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f00000f0f00000f0f00000f0f00000f0e0f0e0e0e0e0e0f0c0f0c0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000f0f0f0f000000000f0f0f0f000000000
  | 0, 2 => 0xf0f0000000000000f0f0000000000000f0c0f000c0c00000f0c0f000c0c00000a0a00000a0a00000a0a00000a0a00000f0f0f0f0f0000000f0000000f0000000f000f00000000000f000f00000000000a0a0a0a0a0a0a0a00000000000000000f0c00000c0c00000f0c00000c0c00000f0a0a0a0a0a0a0a0f000000000000000
  | 0, 3 => 0xf000f000f000f000f0000000f0000000f0f0f000f0f00000f0f00000f0f00000f000000000000000f000000000000000f0f0f0f0f0f0f0f0f000f00000000000f0f00000f0f00000f0000000f0000000f000f000f000f000000000000000000000000000f0f0f0f000000000f0f0f0f0f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0
  | 0, 4 => 0xf0f0f000f0f0f000000000000000000000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f0f0f000000000000000f0a0a0a0a0a0a0a0f0a0a0a0a0a0a0a000000000f0f0f0f0f0f0f0f000000000f0f0f000f0f00000f0f0f000f0f0000000f000f000f000f0f000f000f000f000f0f00000f0f000000000000000000000
  | 0, 5 => 0xf0f0f0f000000000f0f0f0f0000000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f000f0f0f000f0f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f000000000f0f0000000000000c0c0c0c0c000c000c0c0c000c000c00000f000f0f000f00000f000f0f000f000c0c0c0c0c000c000c0c0c0c0c000c000
  | 0, 6 => 0xf0a0f0a0a0a0a0a00000000000000000f0a00000a0a00000f0a00000a0a00000c0c0c0c0c000c000c0c0c0c0c000000000f000f000f000f0f0f0f0f0f0f0f0f0f0c0f0c0c000c000f0c0f0c0c000c00000f0f00000f0f00000f0f00000f0f000e0a00000e0a00000c0000000c0000000f0f0f0f0f000f000f000f000f000f000
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0505050505050505050505050505050503030303030303030303030303030303000f000f000f000f000f000f000f000f0f0f0f000f0f0f000f0f0f000f0f0f000f000f0000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0
  | 0, 8 => 0xf000f00000000000f000000000000000f0f0f0f0f000f000f0f00000f000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f0f0f000f000f000f0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f000f000f000f0f0000000000000e0a0c000e0a0c000e0a0c000e0a0c000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 9 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f03030f0f03030f0f03030f0f03030f0f000000000f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f000f000f0f0f000f000f000f0f00000f0000000f0f00000f0000000f0f00000000000000000000000000000
  | 0, 10 => 0xf0000000f00000f0f00000f0f0000000f000f000f0f0f000f000f000f0f0f000f000f000000000f0f0f0f000000000f0c0c0c0c0c0c0c0f0c0c0c0c0c0c0c0f000f0f00000f0f0f000f0f00000f0f0f0f0f0f0f0f00000f0f0f0f0f0f000000000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f000
  | 0, 11 => 0xf0f0f00000000000f0f0f000000000e0a0e0a0e0a0e0a0c000c000c000c000f000f00000000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000000000000000000000000000f0f0f0f000f000f0f0f0f0f0000000f0f0f0f0f0000000f0f0f0f0f0f0f0f0f0f0000000f0f0f0f0f0000000f0f0f0f0f000f000f0f0f0f0f0000000
  | 0, 12 => 0xf000f000f000f000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f000000000f000f00000000000f0f0f00000000000f0f0f00000000000c0c0c0c000000000c0c0c0c000000000c0c0c0c0c0c0c0c0c000c000c000c000f0f0f000f000f000f0f0f000f000f000c0c0c0c0c0c0c0c00000000000000000
  | 0, 13 => 0xf0f00000f0f0f0f0f0f00000f0f0f0f0c000c000c000c000c000c000c000c000f0f0f0f0f0f0f0f000000000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0c0c0c000c0c0c000c0c0c000c0c0c000f000f0f0f000f0f0f000f0f0f000f0f0f0000000f00000000000000000000000f0f0f0f0f000f000f0f0f0f000000000
  | 0, 14 => 0xc0c0c0c0c0c0c0c0c0c00000c0c00000f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f000000000f0f0f0f0f0f0f0f0f000f000f000f000f000f00000000000f000f000f0000000f000f000f0000000c0c0c0c0c0c00000c0c0c0c0c0c00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x614201406080804
  | 4, 0, 0 => 0x125c38100a207180c3d440e2204628316342015062c20100a24b870c3d44882c18aa94164c7925122010100a244110e05418b04047a83164008f5122028402a2070d0c31418b14100a89101c3005
  | 4, 0, 1 => 0x316580925
  | 5, 0, 0 => 0x120c584023d818b027479261220f18023d848802740156000c584023d4488165830c6062c201263d84881634201612205963005848b2e1c08f6122058402018e03166008f612205960255848b2e5808c6125c9861e55801b343c6195
  | 5, 0, 1 => 0x122058d0e059288169008f6122058702018488446030f6002c08f188d418b26187926122098600558488444408c61038598023d84881658092628205811e498497024c0156002058f18854494164c78c60080f8f18654488161c30f6
  | 5, 0, 2 => 0x62c093004984ab160540c6002100f18b5440e163408c600249a818b15288166008f61220590023d840e261878c612ac5815431848816282016002458f18a54a08400478c61220f0d02318483165808c6122059f503180084e3c6265
  | 5, 0, 3 => 0x12208812655818b6e0498f61221b0126018488167da8c6122110d0c3180270c3c61951220582023d8008363c634500245b326314009103c63251220581623d9803164c7926002408f18bd41a0261878c6062c6812649800916a062e5
  | 5, 0, 4 => 0xb26a06385
  | 6, 0, 0 => 0x245810054cb00122058f18b5848316600931ee02003163c63b612c040b723c63bf12205815031c009023df2c32c0040b1ef5db86100c581723c9389062c0931e55c009102c3811ec0048b02f5e196002458f18eccb001221d0f189984883c0498f18e2440b1a05c8c7
  | 6, 0, 1 => 0x2440f2aed6300126c08f18658488404c30f18e2070b024c78c7010c5931e31c3001080d061e318488163409324e24442160478c712205b6024c7b89102c0930049c403160430f24e2418b261878c7002478c76b0cb001220581823d80081631e3b70c005811e48cb86
  | 6, 0, 2 => 0x210013e3c6309062c0931e49c4c6102c08f18e2440b027478c7002440b00f5db0012047bd5865818b400498f18e0040b02f5e386002058f18edc300160400c32e18009163cabb32c0018b024c792601005811e322b0911105811e31c009102c93c76c00008407c78c5
  | 6, 0, 3 => 0x1221049023c6389108858d0231c488160479568e004ab163c63b6009c5811e30cb0012e830f18658008062c08024c2018b90047927122cb81263c6380122c080246580081e31dac70c24422261878c7002408c78b0cb09102d2013a3dc03f108078c76c2440b031c78c7
  | 6, 0, 4 => 0x2408f18b0cb0806800861e31c4b0062c98f18e0040b1e55db8600245812af0cb00982058f18ed8009103c93b58c2418b1a0498c7002440150316309062c0930031c009032c62c32c004c3163498c600244012af1630994ac5811e31c00b1e31d9970c2440b6e0498f7
  | 6, 0, 5 => 0x2c08f7a65c325102c0931e31c488174c08f18e2440b3004e8f7122059f263c6380100c58f24ed8009163c93b32c2440b261878c700269011e328b30100c5811e49c050102c78c68c0040b1f3ddb86002440119396309102c09d1e55c008023deac70c0048b023c64d6
  | 6, 0, 6 => 0x122059f8e3c63a5102c09d1e31c00b0231e1970c004881604ace612205811e32bb89165cc01263dc009102c78cacc2018b023c93b7382440b30047b89102c08f1955c009100063b58c2440b220498c700269171e31db09165c0931e55c0080231e2c70c2440ba804e8c7
  | 6, 0, 7 => 0x12205930c3cab8012205802aed8009102c2011ec004811e556196014059a1e30cb00102c09578e184ab160498f18e0040b023c9456122cb930c3c6380122009278b184d8102cf8f18e004881ef9dac600244010c00ab09102c201263dc009102debc76c0048b0031d996
  | 6, 0, 8 => 0x1220b810c3cab80122c0807a658009160478cb6c0040b02327386122059802e47b80160478c32e18000122c9a818a2440b304c30f712205813a3c9380122c08f196984d9164c30f18e00403160493c6002058f24edc300102c0a818e18009167c78c32c0048b0249e196
  | 6, 0, 9 => 0x122058d02746389102c09d0031c40316047928ae004881ef5dac600244017cf16300122058125398008160063b70d7040b400478c7100c581343c938000213861e3140011e3161970c26188167c78c700fd0011e30cb09102d0015031c48b2e0498f24e2558b031c78c7
  | 6, 0, 10 => 0x2058100f5c3001220b810055800b023e79970c7018b024c78c7002c08f2a65c309165c6812631c488164c30f24e24597024c00c700201811e496300122058024ed80091031e3b58c004811e496196120c581263c6389102c0dd1e31c009163debb32c2440b1a0462e7
  | 6, 0, 11 => 0x2440b2af1db0928205811e31c009102cb0118c2440b1a6009371220598024c0380062cb811e498009112c63b58c2440b1a049957120c5813a3c6380130c58f18b98488165809318e2440b024c0157130d58b023c63800020d9a1e3140091631e3b32c004c3263c62c6
  | 6, 0, 12 => 0x488442cc011ee2440b023c65f7122058d26186380122e4931e318488164c30018e2440b0e0498f700244017af163001220581bc3d8009103c63b58c0048100316196
  | 7, 0, 0 => 0x40b020063860000488163cabb60026908163c63b70024403163c63b7002440b026863c700fc48b023c6197002440b2e047957122018b2e0478c812c0403160478c80000488160710c600244011e31dac7122308b2e0478c8002440b024c63c7002440b023f01570000488360478c6000048b1e31d996
  | 7, 0, 1 => 0x7e26188160478c8002442b160478c700004881604012600004880231e2c6002440b024c78c7002440b023cabb71220597023c6518122018b023c63b81220581344c78c8002440b023c6347000048b023de99600245811e31619700244011f8c62c7002440b021800c700245811e31d9970000488023deac6
  | 7, 0, 2 => 0x488032c62c6002440b0c3c63b7002440b027478c71220597021878c8000040b1e31db86000048b0231e196002440b023c64571220581263c62e80020597023c638700004e4160478c60000427160478c6002440316047bd71220581267478c8002440b026878c700205811e30cb870000488741878c6
  | 7, 0, 3 => 0x488160540c60024465160478c700205811e31db870024581263c6197002440b2e047927136440b021878c80000488023c62c600004881604abc60024401343c62c70024420021878c70024403160463c7002440b1e31db87382440b024c78c8002440b023c62e7002440b023f19570024401263c62c7
  | 7, 0, 4 => 0x2440b300498f70198488163c63b7002440b023c93b7122018b026878c80002003160478c60026e08160478c7002440b02187bd7002440b024c79570000488160464e6122018b024c78c8000040b023deb86000048b023c61960024581343c6197002440b403c63b70024597024c78c70000488163c93b6
  | 7, 0, 5 => 0x2440b021863c70000488160063b600244011e0062c70100488163c63b700004811e316196002440b2e0400c7000040b0231e386122058126e478c813a040b026878c81220597900478c8122018b023c645800205e7023c63870024403160478c700205811f8c6387002440b023c6267002440b02687957
  | 7, 0, 6 => 0x1220581261878c80000488167c78c60000488160493c60020581263c638712205a0023f18c8002440b023c65170000488023caac60002808166878c6002446a023c62c7002440b023f19270024403023c62c7002440b341878c7002440b02e478c7002440b03a478c7002440b40047bd7002440b261878c7
  | 7, 0, 7 => 0x2440b024c7927002440b021878c70000488160403d6002440b2e3c63b7002418b2e0478c7000040b023c6386002440b023c0157002440b1e31d9971220581263c6388000048b023ca9960026188023c62c700245ec023c61970020581343c6387002418b023c6197002440b400463c70000488160758c6
  | 7, 0, 8 => 0x488160780c600244010c3c62c7002778b023c619700244011fb862c7002440b920478c71220597023c63b800004011e31638600fc488163c63b7002440b026879270001f88400478c612205a0024c78c812205810c7478c800244031604795700205a0026878c7002440b027c78c701b448b023c6197
  | 7, 0, 9 => 0x40b023cab86002018b023c63870024464160478c7002440b1a0498c70002608160478c600245811e30cb870000488023c92c6002440b024c00c70000488163debb600245810c3c6197002440b1e31dac7002440b2e047bd700205811e00638700005811e30cb8600004ab160478c6122018b02e478c8
  | 7, 0, 10 => 0x245a0023c61970000403160479260025d0b023c619700004881631e3b6002440b023c0127000048b023c9196000040b023e7b86002440b021879570000488160400c6002440b2e0463c7002440b900478c7122018b021878c8002440b023f7157014048b023c6197122110b024c78c8002440b026800c7
  | 7, 0, 11 => 0x2440b343c63b701cc40b023c6387002440b03c478c71220597026878c8002440b03c878c7002440b263c63b70000488020062c6002418b024c78c71220597024c78c800004d22e0478c600244031604792700004c3164c78c6002018b400478c7010c40b023c638700004e5160478c6000048817c478c6
  | 7, 0, 12 => 0x244011e316197122018b900478c80027a88163c63b700244011f8062c71220597027478c80024474163c63b70000488023df2c600205810c3c63877e2440b024c78c800004881605ebc60000488163c63b6130c40b400478c800205811fb86387002440b0231e2c7000048b02006196002440b2e0478c7
  | 7, 0, 13 => 0x24597023c6197002440b02687bd700004881607b8c612205a0023f70c8002440b02187927002440b023f712700004881e31dac6002440b024c7bd71220581263c62c8000040b023c93860027b08023c62c70024417023c62c70000488160401560024403160400c7
  | 8, 0, 0 => 0x12205810c3c6389102c08fdc31c008160478c70c26188160478c7002440b023cab09a4205811e31c488062c08f18e2440b023c00c700245811e30cb00122008f18b18009102c08f18c2440b026878c71220581263c6380122058118f1848816047e318e0048816047bd6
  | 8, 0, 1 => 0x488160478c58e2440b023c63b77e2440b023c6380122058f18ed8488165c08f18e2440b023c619712205811f80638012205810031a009102c08f18e2440b400478c71221d0b023c638012205811e49a809102c08f18e2440b023c6387
  | 9, 0, 0 => 0x488160478c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 60
  | 8 => 53
  | 9 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x337ff3400000380000007c00000007003c00038000198066c07f800000ffc0000000000000000000000000000000387f007ffc30000007003c00038
  | 0, 1 => 0x1e0778bc7803b000e03f8000000000001e0778bc7f83b000198066f366736000e03f803f807fc0001f877efc7f83b000ffffffc000000000ffc0003fff800
  | 0, 2 => 0xe000003f800000000007003c7f8380000000003300734000fff80000007c0000000000007f800000198066c0000000000007003c00038000198066c000000
  | 0, 3 => 0x387f00007c0000e03f803f807fc0000000000000000000ffffffc07f800000e03f8000007c000000387f0000000000003fffc0007ff000198066f37ff36
  | 0, 4 => 0xe03fff0000000000ffc7ffffff83f000ffffffc000000000198066f366736000003fffffff800000e03f803fffffc000ffc780c07ffc3000e03f800000000
  | 0, 5 => 0x1fff80007fffc000ffffffff807ff000ffc780ffff83f0001fc07fc07f803000ffc0003f800000001e00783c78003000fff87f3f807c30001e00783c78003
  | 0, 6 => 0x198066c00000000000000033007340001e00783c78000000ffc780fffffff0001e00783c7f803000e007ff3fff83f0000000000000000000fff87f007ffc3
  | 0, 7 => 0xffffffff807fc0001fc07ff37ff37000e67f990c998c9000e1f8874387fc4000ffc780ff8003c000e03fff3ffffff00000000000000000000000003ffffff
  | 0, 8 => 0xfff87f3f807c0000003ffffffffff000ffc780ff8003c000fff87f3ffffc3000e0387f3f800000000000783378737000ffffffffff800
  | 0, 9 => 0x198066fffffff000fff8ffc3fffc7000003fffc07ffff000ffff8000000000001fc77ffc7f83b000fff87f3ffffc3000e038003f807c0000e000000000000
  | 0, 10 => 0xe007803f807fc000ffc7ffff8003f000ffc0003fff8000001e0778bc7803b0001fc07fc07f803000ffff803fffffc0001fffffc07ffff000ffffffc07ffc3
  | 0, 11 => 0xffc0003fff80000019807ec0780030000000003ffffff000fff87f0000000000003fffff807ff0001fffffc0007ff000fff8003ffffc0000fff87f3ffffc0
  | 0, 12 => 0x387f3ffffff000ffffffff8003c000ffc000007f800000e000003fff8000001e00003c780000001e07788078003000e0387f3ffffc30001e07788000000
  | 0, 13 => 0xe03fffff807ff0000000780078003000ffffffc0007ff000003fffc07ffff0000007783c7803b0001ff87fc07ffc30000038000000000000fff87f3fff800
  | 0, 14 => 0x1e0778bc00038000ffc07fffff803000ffc780ffff83c000ffff80ff807fc000ffc0003ffffff00000387f007f800000003800007ffc00001e07003c78038
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbbe9f7f7fffb6000803a2a15aafdb000f53faaffaafff000bbe9f7f7ffea4000ffe4552a55000000b129a2f7aaea40008afa7f15fffdb000541728bc2817b
  | 0, 1 => 0x5e1778bc7817b000ffffffea55424000def77dbdffbfb0003989e6f366736000f53faaffaafff000fffffffffffff000ffffffea55424000ffe4553fffa80
  | 0, 2 => 0xf524003faaa80000def77dbdffbfb0003109a2f322736000fffe7f3ffffdb0008ae05515ffa800003989e6e244424000d43728bdaabfb000b9a9e6f7eeea4
  | 0, 3 => 0x8afa7f15fffdb000fffffffffffff00080200015aaa80000ffffffffffea4000f53faaffaafff0008afa7f0055400000001baac00057f000bbe9f7f7fffb6
  | 0, 4 => 0xffffffea554240007fc5d5ea55024000ffffffffffea4000b9a9e6f7eefb6000001baad5aaea4000fffffffffffff000750580ffaabff000f53faaea00424
  | 0, 5 => 0xadbffc05557f000751faaea0057f000750580ea000240000ac0550055000000ffe4553fffa800005e16783c7815b000751e2a2a0055b0005e16783c7815b
  | 0, 6 => 0xbbe9f7e255424000b129a2f7aafb60005e16783c7815b000750580ffaabff000def67d3dffbdb0007fc5d5ea55024000311baaf62857f000fffe7f3ffffdb
  | 0, 7 => 0xfffffffffffff0003bc9f7f377736000c676190c998c9000a1e8874387e84000750580ea00024000fffffffffffff0008ae055005500000000000015aabdb
  | 0, 8 => 0x8ae05515ffa80000fffe7f3ffffdb000001baad5aafff000f52580ffaaaa4000fffe7f3ffffdb000fffe7f3fffe800003b1bfaf77a77f000ffffffffffea4
  | 0, 9 => 0x3989e6f7eefff000abe8d743d7e84000001baac00057f000ffffffea554240005ed77dbc7d17b000fffe7f3ffffdb000f53e2a3faafdb000f524002a00000
  | 0, 10 => 0x750580ffaabff000750580ea000240007504003faaa80000de3778bdfabfb0008ae05515ffa80000fffffffffffff0000adbffc05557f000fffffffffffff
  | 0, 11 => 0x7fc4552a550000003b9bfef67c57f0008ae05515ffbdb000fffe7f2a55400000001baac00057f000001baac00057f000fffe7f3ffffdb000fffe7f3ffffdb
  | 0, 12 => 0x8afa7f15fffdb000ffffffea55424000ffe4553fffa80000ffe4553fffa800005e04503c780000005e1778bc7817b000fffe7f3ffffdb0005e1778a850020
  | 0, 13 => 0xf53faaffaafff0000a1278147815b000ffffffea5557f0008afbffd5fffff0005e1778bc7817b0008afa7f15fffdb000803a2a0000400000fffe7f3fffe80
  | 0, 14 => 0x5e1778bc7817b000ffe4553fffa80000ffe5d5ffffaa4000f53faaffaafff000ffe4553fffbdb0008afa7f15ffe800008afa7f15fffdb0005e1778bc7817b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 120 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 120 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 120 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 120 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 120 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 126
  | 6 => 832
  | 7 => 729
  | 8 => 16
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe309b30e91193abd7cc62dc06a3786083d9b47ae3bf89781040e7bc2
  | 5, 0, 0 => 0x8b1e7a87882fa5e68777be5584637dfe7f60d5727d3393f87bdf25e17a90506c79e27d6a76d9a0c476a290e4753623b773f4259173ed1fa970ffb30a6c3bbb976bd6cf4c6b91fdff6ae856196a11db0f663f6a006398b6f3608792945f0630565e0f7e67565e9af254399ca453d0e1ec4ffb69404c2079e147b6cee546a90a7145dcfa6945440974444635c4442c4aa3441244e640901abf3898db10354b8fc5332691773267643d2a7d53b129f29a5529648b3624de70c822d06d69200b0a5f1bfe68cd1bfd213f1a548453191ccd7917f4734a122fb468103472050e37d3c10d3477ca0c9e24620a9e07f9096e7987036a2d40028c69df00be5c28006f2aea
  | 5, 0, 1 => 0xfe8d3cdaf9829d4af8bf08aaf08e05b1efeda830efd6ba3aeebf1660ee745709e9c6bdf6e6e7c829e20aadf8dff095dadfdac025dde2ec65dc3af8b4db04ac18d888ef57d841a16ed6cd43a9d5c9018ed12447afd05578dacef5b232cc5b0a80c6bd26a4c639391cc41aa1a3c2b98e18c270660bc22b6240c0c33432c09f9545c096e747bfe475b2beaeb3d6be91dd79b7a45764b76098a8b75a7f50b4ea0eb5b45f34d5b3c2e1edb04c62f1ae3a44e2a9fbda26a99c1ef6a8a70eaca48e251ba29433a3a1eb3399a1ad9171a08a8e7b9eb291c19d452a569d267e989b6d627593f5e02f91537a398d7c23c18cd392728c7239028c141463
  | 6, 0, 0 => 0x15c34bf31579d50c153370db13df14401337ace1132413281307448e127577e41273e6c91200cbbb11e0b6a111c55dcc10eae2f010220af30f1ba2130eb248340e5ba5700e4e66d90e4cd92c0e1228c80ddbeec30cf618460ce05fda0cc85ea80beec08c0be999000ba068f60b9f01de0abb573d0a3fb7b90a1f499809bdd85009aa402409908444098fde900925553908c4c894083d5f7d0780026207686a55075b1252075506c706ade109069e1c23062e315e05ba4e6005a457bc04abff480474d6a5040aa75303fac71f03e5bc9703a40c420361e6750334bada02ef24a602cfaa72026d79160269dc0e022fb07601e3846101e0cf6301233f7900967895
  | 6, 0, 1 => 0x25f0cf6f25ee9a4925ee30b325eb92e825e61b5525564fbd2516549324bbc23924664ea7239a717d22be558322ba2480227ec8172228df6b217e3ef420ca912c2059c9c920596ec81fb02b3d1f349c821f2bf1b61ee4824c1eb8bd7d1eb7d9991e46c9a71e0a8f561db176231db0cbcd1d841da21d79014e1d5ab3ea1d1a32831c9d53521bab056a1b987c831b7214451b6695ed1b4cd14c1b43d5691b05def41af0b6281ae416941ad9ee7d1aaee1d71a32414019ee131b1959544c19485d2419367170192b1fec18cc90ec182d328e180cf01717f4734a17d063091776ccdb175d059517496e33170a597d16cbf29d1610944315e790a015ddc00115d98463
  | 6, 0, 2 => 0x381515af37f96cee37b96eb43730a16c35717b16355dfcb63553c7f235020bef34ef8cda3432877d3407deba33a6654e32d59afa328f9bb43254c39c31ef421c31a4a98431915623317c717a3158e8da3135162030cc5b6830ca2ea830585626304645652fca43ce2fc0732f2ef965112eb499c42e21c6252dbb3a7b2db42a2c2db275b22d7f83bc2d0b20632c6707122c30a5872c2a0b122bcfd5742b92be842b7453e02b45ef2c2aa94ffd2a817e632a63f22b2a38606629cfa5ae29ce34752997063e2985150f294d2c8e28ef896228d0b96f289806ed287c0c86286361d128418a8b27fc437327a43cd42712702a26f81e0826d8795126a0e9872679063a
  | 6, 0, 3 => 0x4c2d33d74c1754f74bd949934b877bb24b719f004b6614ec4a98203c49fa6fdd49c56803493b88ea4923ef2b4911181748026a814780f4f24778822b476924b646f1bbe24686411f465c931d4641a1ca46389852457394d9456726ee449bc52744621c4e4449d68f443737a04434ee8a43f49d9343adab95432849b142a3806441a279664190c1c1410e4b6c40c91b2540b5e60440013edd3f40e2623f2de0433e321b313dfe883d3d8c81a83d545fb23c7c1dd53c2c24d53c08d21e3bd675873bad33c43ba6cfe73b5e7f3a3ae28fbb3a83139b3a79770c3a3362373a17eed33984542e397d8ebe397234a73944a1e438e00a0d387d5a763865cfed3820ddb9
  | 6, 0, 4 => 0x6140677f60facd1060b6a130606b12406028b15e601fcb4b5feaa5125f9d10a35f51a0335f4fbb145f21db635ec72fde5e7f0c7c5e40c1625e0e31b95dfeb0275d5f0cfc5cd213095c8a0b655c6f3af45c65d61f5c62898b5bfaaff95b8d61b95b8c7f7c5b2728815b1995a85b043b9c5a02d32a595da82958ea5c6e58ceb823588b475d5865406e585f828e58356a20582f87bf581da76057d23c3d57ace55057a85e48571fc65f55e9796b54caa43754062d6753e72a72538754415214cc6852137c8e51b8f2855159509250f095da50876cc65017ed5d4fb245084f5926844f43a79e4f0dfe504f046f694e33e1544dad3e134cb5dc604ca00d2d4c3bfa90
  | 6, 0, 5 => 0x754e189073f142e273d66d9a73d4d57673287a427325425a7324ce32721b4f3b70ffb30a706c31b170410102702977c27027ca19700376f96ffc87956f45ecfd6eac17506e8c02366e6e71ba6e3bc4836e2d5cff6e00982c6d8baa6b6d2bef536cb12f8f6c87234d6c7710546c1794346babb6246b91fdff6b8a4f5e6b50eab86b18fd2d6b13260e6b120f576b06f1056adc162e69fa508669da40b469d8455c6932151669257f246918c9ec6912e71168ea44b468493743684551da6826a4f367c878ba678eff1b67501c4266eabeea66e2e8c76555ff1b654bd8f564ecb43d640b612163e9443563d781ff63392a1d62fccbeb625eaf4161f0819761a67899
  | 6, 0, 6 => 0x89beb26e8966bcd6887c9996882f908987c4930c87b65eba87a7c47287967cec86f7aa5a86d4d0d6869346a8861d077785a2f677857bab0b8507799184fd95a884533bbc83ebb9b683dc701d830e3b5182b217d38210152081f4a5d7809398f580608f067fede2fe7f87cb3e7f5c4ce77f1a59ea7eb7f4d47e5e58347e428a387e29ac0b7d5436487c893d107c6869847c494b317c2ca0d57c2857097c0b96a17beeaaba7b2f37fa7b2932017af606bc7aceb1427a907a727a492f7679c6120a793f4c26792f1b9178b70ef27883bd00786f7744785452a178448c267837dfa17810d7b3779cdacf778deedc77365cd776e7306076cfaf4475d2e9e67581d67f
  | 6, 0, 7 => 0x9edce4d69e869c2f9d9009469cdfef2e9ca7a6a79ca0206b9c8abda39c7096c79c44bcb89c2907eb9b99af609affdc3d9aee9fd09aeca8b39ad038119aaf2d569a5ae0e699d274b199bb258c995a049e98f68025980da604976d554b96bd3b3396637f339606f88795e33974959eeaeb9508be9894c05ab9943b856f93ef146f93d2cab793cc719a93a9983b93850230933f98d392fb507a92522a7291f9ca6b91dc2f3190e7378390ce6359909a975a8ffb05bc8fdec8868fd614718ed644c38e488fea8e36b9fc8dd6076e8dccf9328d9f8fb28d8907858d2e19528d2100158ce3518e8ce1846c8c93e65f8c8f52238c8eac6f8bf5f8b18b72ce358aa54de7
  | 6, 0, 8 => 0xb4e0b5b5b3ce6027b2a44260b296733eb22d018cb22cd39eb20219bfb20069a3b1997ca7b155d8a7b1446417b0bbe425b09db0a0aff2d8cdaeb6a0bcae8deb01ae8042d3ae5198e5adfa162fad843467ad8089f1ad6ec740ad6849e5ad01b197acdedb8cacd69e8daccc076bacb59593abd1c6ecaae827e9aa904944a9db87b4a9d90cbfa9c455d8a98b6eb2a8bf3b49a8222d18a81a8612a7d54faea7a8e0ffa6543c9ca6416b29a61dd565a61a84bea5be5945a5b1ca06a50f0e84a4e6c549a4b94ecba4b8d468a4a40e17a423cfcea40f4d2aa3bb00b8a3a11597a30e6792a294597ba259ce42a2037665a171e88da0fb84c3a092f0f79f6245499f04720f
  | 6, 0, 9 => 0xc6c7c526c6b3fc72c693ec51c683f7e1c61dcb30c5f9d076c59115bec57a72a0c56b3cc5c553e6efc3eb2cf4c3be3ae2c3ae7e34c34d3972c30d81e7c2b98e18c29bd169c27d0a88c262512cc23ff77bc1d686acc149a185c0a3eb8ec0948fcac06cea50bfeae7e4bfc3cc88bfa2d3ccbf969ec4bf6b5e99bf22701cbe65e7e7bde0adb3bdb443b8bd399290bd1d1b32bd1baa3cbd0429a0bcb4f376bc97bcb4bc8f6f2abc3d280ebc29aec4bbc33857baa2929cba45f661b9dd3ba9b983bd8fb95913a5b93c450bb91aba97b8a1ebaab88f16a8b85e785fb85a0653b705b403b657cae2b642f94ab6300221b5d365e6b5782fedb5309aa3b50a0577b4e4952b
  | 6, 0, 10 => 0xdbf2aceadb3c8fe3dad4c498dab3c73bda96c8bcda89ec53da869ebcda83e5e4da2e0e04d9f67effd9a2719cd957485ed8e4fd13d8d95935d6eae1a3d67eb899d67b45e2d66b8cb6d65f349cd654f37bd64e6bb8d6175bd8d5f7a058d56c23bcd568ece7d560c6fdd5318810d527b771d4828344d3dd8dc1d3d45a76d3b1590ad3a1434bd361ea9dd35d3e14d34f5335d303be64d302e02dd2513bfed24c5c4cd247c666d2400157d23bfabbd1f86262d1569097d09b2fddd098f2a8d047cf96cfe07347cef1a2cfce70c732ce30e49dcdd93d51cd49eeefcd2bc741ccbe2744cb1a0517c919f3dcc90416a2c8eb04ebc86b586dc7f3238cc7a121d1c783f1d8
  | 6, 0, 11 => 0xea85cac3e9999ddee939dcd3e846837de82e424de8277636e7e98b81e7e6f499e7d779e3e75599d0e72ca21de7237c94e6ebff98e6a4229ce5f3cbaee5dffdf0e562e0c0e55e201fe55a16a7e556baa7e533c3b9e517fbe1e5147aa9e513ede8e4c32002e47afcf3e4786c5ce4705f66e44bf4eee42b5b9be37fd1d0e36a1e22e3633e22e33233c3e321d30fe2cddce3e2cbd729e2aef97ce2a02e9ae29ce824e25eecf1e226f6a0e220c939e175ef24e09cc88ae098ffbfe04c3608dfb28f3bdf9c1bf0df5db774df46aa8edf2b8f67dec9d727dec1a114de6013dcde239233de0f207bddff67eeddc977b6dce6c20ddcc724d7dca85eecdc2d3682dc170abf
  | 6, 0, 12 => 0xffe65e7dff0be3a1fee3ca27fe9d27b2fe86082afe52a7ddfdcd7b34fd0725aefcaf2779fc253edefbfcef74fb67890cfa39c61ff990b6e6f91480eff8ec2ee3f880cf77f856cd3ef8487d0bf78e510ff78602eaf75620cbf7259657f70dd372f6c0b97ef6b06ad4f63b964af5c1cdb6f5b8d1d6f5958e71f5671db2f541a320f52cd3b9f4e485a1f4db668cf4ab6bcdf44f1a9af3d06842f2ffd8b6f2ed61b7f2bedc7ff2381188f235493df2291063f13eed23f0304dc5eff0dfbfefc34b73ef48c451ef325cbfedfd947eedc12863ed5001b3ed243ce4ed1b79afec880de7ec7ce721ec6de331ec3d384febe480b5ebb71c9eeba2b13ceb652733eb28473f
  | 7, 0, 0 => 0x15ec745915d4a41d15b46d3a1523cba914ee6a011484803313df144013bc9de71321aad5127577e411a73a9a114e4de610b567981088cce410544b460fe6cdff0fe17e9f0fd6e6710f8c985b0f349a8c0edf980f0e9b549e0de4cf9b0dddff010d839c8e0d6e80800d207aad0cdfb23f0cc5bd4a0caa523c0c25f3270c17f8930b9247c60b63f2010b2ed1540a6efec00a19fad109840ccf089bd0620821383307e018b707d0f1cd074b897406ba67a605c90790057fcb2b05158c5c04bd70cf0478d9f804321b9a03bff90803626932034254a002e96297026d791601d8277a01ce9936018e10c7018c6412014fb19f014f81680096789500721912003eaa29
  | 7, 0, 1 => 0x30612f05300672d02fbe81312f31f93b2efcaf4f2dfc72312de9925b2dc0e8b22db859fd2ce9f7bc2ca6004f2c81619f2b625bce2b530bc628f9977b2877de04286e5291263c901a25e61b5525a4059d25999b912525c52a24dcb012240aa71c23e1c1582333a52423291b98231c766e2281c7e122592b4c21f2d3a821d71c2021593c6d20b7815b20a942e5206b17db20155edb1fd777881f3fda601f0bf7061ebebebd1eb5e7691e9ca92a1e8426c31e83ec651e836cc41dd42b3c1d797db71cc966da1c8b29c71b803eb01b30d6381afd02711ac6846f1a6025801a1b931e1a0a20ff19171cc218ab1f90189d3bef183f9f18180991641797b26a16d3ce4e
  | 7, 0, 2 => 0x450fcc3144ef023c44b6e6bc448ac5f84489459d4476019843ef451a43e34e8343c0bfe2439222b3438c520e4380007f42dc4aa942426ca24211e4ad4190c1c141695e594105b4c7408975fa404a6393401491f13f0029f63ee1dc4f3d3ccd513cc40a283c8e58573c8c5ed63c5b8d013bc1b1223b4fdfa13b3c67d13b35f3503aff2c8c3af646793ae28fbb39f8120939847c94397d8ebe38f9006438f87f0f386c966d3865cfed37e5269537472fc4373c514d36b6327f3663dce736414a51363ff1743621f77135fda3af3598c17a356af25b3512a47334e7853c3496897e34447df33442567633e6403633c17e823296f51a3254c39c31ad52bf312abbd9
  | 7, 0, 3 => 0x5e5e44e35da6c9425ca239635c531d795bc0a9475b722e025a5e466c5a32c81559639fe6591d052758baf33758b6d8fa5838e9d6582ab17657d23c3d57b7c3b157aa96c356a6465d5664a7225621de2155ffad2f553d486e55397fa354f1f02b54e93c1654e75bd9548886de5477114e542585925394039d536ee4d952670cad525d432a51c8982251b2e6a75194a19f5167fe2e515c770a512dfbbc510981b750df29454fe73eab4ea9bb354e0f906e4deafe164cb4a5cb4c1e62284bfcd8db4bc86c064b89c3364b34e76f4b177c304a65ece54a32d340493e1616493a30a9483bf7ed48319171475dbb89475bbf8d4660ca8c46284a0445f404414534885b
  | 7, 0, 4 => 0x760978247534bf407461b8e073a174077361ca017324ce3272876621723ab1e371adec5e7141ad8570be74fd7064831770636928701f47d3701c62d66fe6218e6e8b9b746e6598956e3540a36dbc9c546da532816d5ad2dc6bfa69386bf6a0af6ba540c06b50eab86b13260e6adc162e6ad180ea6aa159176a95d8496a121ef86a0f59396912e71168a3746068863a7a68830c7567adefec67593fdd66404534660f821265feb8a56581abf06573abab650a9ae864d5088563e9443563e4fa5463d4cb3063993593636b9dc662e7902262d0616c62540a246237f101622fb4ac61df740561dcca6960a9632b6065644c605bb2945f816d795f21db635f0616c1
  | 7, 0, 5 => 0x8af5bb5c8adf79778ab821df8a7524018a321d678a2806c4895e6dd88942ff69893faf3b889e76e58869c27087fec24787d82cc587ceb8fe87b6557f8608ca5586029aa285eecdca855d063584fe049c84fd95a884ef8c47848dae2683c3e7c583bde37b837c8be182fc7ec782f7db7382b6c54f820f00648202caa8819e0911808eb2f680143ff27f59da027ec149ec7eb414f47eaf173e7e6282e67e18f7e07dad489b7d6e5ebe7d5cec9f7d2004bb7c4243557bec09587bd3c94c7b642a017a8280de7a65811c7a6539c97a4a11df7a3af3b579ec40a679b60c40791959dc78b9d071784eebe87808960c77f7689777f6ee1977f4d95076845701765b264f
  | 7, 0, 6 => 0xa1d550afa1d54f27a18a77a0a11eb40ca11b6cdca0a77a22a05a32f8a00f9d929ff38baa9f50fba19f4371929ec4ff0a9e68f6b69dff4a429d9009469d1a732e9d185de89b725c419b21feb89afd08549afb2d4f9a8bc6109a8789319a44858199addcf3999561fd990412fe986ac3f8980ea9a797e9551e97bd5bb4978573439761cd0796abf8aa9693538c959d646995001e5f94f430d794ef774894d279fb94894a97943fb19593075bc192b3b7389250dbd39219fd9b9156eb4790ef1b069088f426904b60da900715d18fdef6e98f715dc68e90ab6c8e413ed58e3d33108caf4b878c33bfed8c1ffb928bf2b0048ba511f78ba485ce8b3d74fb8b3b66b0
  | 7, 0, 7 => 0xb930801bb8be9e9cb8a62e80b83a2779b825ba62b7966104b7260f54b705a7f4b703b1b0b6985462b6276fe6b5c11937b58a8bc5b512d419b4dbd193b49083f0b474dc39b44c16c3b3c74aedb3af062db348e119b287e221b1aabe5fb17c54aaaf4d705baf0c4238aee17dc7ae1e0ea2adc936dbac078ad7ab8da605ab40df92ab304bd2ab04d5b6ab01b4c0aac380cbaaadda75aa5e2c51aa089c7ba9b32457a8c6d20fa87bd059a861fe66a78134a0a77ca38fa6c72f31a6b6f5e1a6512cf6a60ebafba4f9c25aa4aa6de1a478a42ba3e8cc6ba3c18019a3a1673aa39d2f33a380a072a36ea6c0a36aef61a2fd87fca25e290fa252f596a21bd5d4a1e84b9e
  | 7, 0, 8 => 0xcdd7f039cd7c1c0ecd3f203fcd102014cd08a719ccd1a023cc497d5bcbd9061acba9e3afcb458b2dcb28973dcad8c70acac25e05c9e0437cc9d758f7c8d82110c8b4cad7c827d425c7f2bc90c7b45da6c7aa2db6c702f566c6c09b57c685b405c65fa5dbc63a5bc2c62f1187c5aa019bc52f9609c427a42fc4193a39c3fc6675c3e3e6c5c3c41becc3ae7e34c34a3b19c330d7c5c31cfeabc23c0edfc2327f5dc1b5bb96c0948fcac08abf2bc06674ecc0616c64bf651fcebf0e83f0bee71562be501c9dbe409950bd64b5bbbd64a88cbd23c7c8bcaf26b1bb9c3d82bb8bfe2bbb3120c5bb014a70ba1d6593ba10e1fcb9f62786b99c756bb94fc28ab9390faf
  | 7, 0, 9 => 0xe41fbd3fe36f26ade2d83128e2977e05e23268eae22b81f5e206e094e1fb0477e19c369ce172fc68e06c4b22e045c0a4e02acf42e0091fd7df5f564bdf5807d4ddff67eeddb5f1a0dd9e76ffdd6e2370dd43f444dd2af69cdc93b146dc7da82fdc7c3a98dc5155ecdc4251a9dbf9baa7db47a4f0db41cea0dacb7685dab0f352da9c72bfda7da309da67a820da46f9e1d97acf00d94ee252d926d6a4d8857a38d7e7335fd762013ad727ec22d6065b65d5032759d4fd04edd499b0c5d491e68fd41b0e2ed3a696a5d338ed2ed31ef839d2d1acc6d1c0c00ed1901a2fd1880c43d126359bd0bb3b31d0084661cfbb00cfcf9e42b6cf8f49a5cea6e370ce30e49d
  | 7, 0, 10 => 0xf94cbc2df9372758f8f03009f76ed6aaf6dd7876f6c4cda6f6a7efe8f6721cdbf6588d8bf63acd41f5b7075df59ca3eff5719f14f5468c80f545bf96f538fd7bf52481cef4e2b8eaf3fa59e6f3f5001af362f12bf32792f9f32741a0f2e5f914f1e0ec8af156683ff0ada599f050d5d0ef978657ef2300c2ef0c920deeea91c3eecb1de2eec4ee2feeb3b3f1eea0bab3ee41d5ffedaede8ced97711ded243ce4ed1a3f0fed1165d0ecef6bccec95cb09ec54c4dbec46a76fec344fa8ebe65462ebe480b5ebc63351eac46785eabcc4ceea9d086bea17373be8467fd1e7f20cb1e73c6871e7381053e65fb9d9e5c2a5f9e4e53a51e4dca1efe4c2cfa7e48f760e
  | 7, 0, 11 => 0xff963b40ff645166ff3cc9d5ff06252dfed65b1afec14a1dfe831571fe19d2e5fd554345fd0a4254fceda5f9fc882605fc56de9efc1df519fc0e50d5fbf33cb4fbe60207fbda5f69fbd9382ffbbd8f98fae4f66efadd5848fa5e1c00f9bfde72f96afbd1
  | 8, 0, 0 => 0xfd0a4254ef2300c2e045c0a4dd43f444cac25e05c5aa019bc34a3b19a9b32457a39d2f339693538c85eecdca820f00647361ca016a121ef84bc86c06404a6393
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188504c430000000000c8110000004310020100000000c0108000000004110a00000430c420000188504c4300
  | 5, 0, 0 => 0x43100201000000008010a00000430c4200000004310020100000520c5200000004308020000000430c42000000000000007000005310920100000430c420000000000000030000053109201000000000000200000430c4200001902148430100000531092020000000080104000000010c10100000000c0108000000000000b00000520c5200000000000000a000000000000d00000000c010800000320802000000051109201000000000000d0000000000008000005110920100000000c410000000000000060000032080200
  | 5, 0, 1 => 0x1000000000000c000000010c10200000000c810c000000000001000000430c420000000000801010000032080200000000000000d00000000c01080000000100105000000008010e000000000000a00000000c810c0000000000001000000000000b000000000000c000000010c10100000000000070000000080104000000000000a000004310020100000504c4202000000000000200000000000060000000000007000005310520100000510c920100000000c810c00000504c420000000000c41090000000100105
  | 5, 0, 2 => 0x43080200000000000000d000000000000a000005308520100000500c5200000000000000400000000000100000000000001000005110920200180314c430000000001001050000043080200000000000001100000540c520000000504c4201000000000000600000500c520000000000c81100000000080101000000000000b00000000801090000000000006000000000000b00000000c810c000004308020100000000c4100000000004010b00000000c410900000000c4109000000000000c00000000000080000000000006
  | 5, 0, 3 => 0x510c92020000051109202000000000000c00000000000100000000000001000000000000800000430c820000000504c420100000430c820000000430c42000000000000004000000008010e00000000801010000053109202000000010010100000430c8200000000000000a000000008010a000004310020100000000c010800000504c4200000004310820100000504c4202000004310020100000000c5104000000004110a0000000000010000000010c100000000000000f000000000000b
  | 6, 0, 0 => 0x3000000000000100000000121000000053109201000000000000c0000000000001000000000000600000540c92020000000006102000000010c100000000000000c00000510c9202000000004010b0000000000011000000000000b00000000000070000000040100000000000000400000000000050000000000003000000000000b000000000a10100000000061000000000000001000000010c101000000010c10000000000000080000000000003000000010c102000000000000d00000001001050000000000000
  | 6, 0, 1 => 0xc81020000000000005000000000a10000000000000010000000080100000000000000600000000000060000000002100000000000000800000000801040000000006100000000000000b000000000000b00000000000070000000000006000000000000400000000c8100000000000000300000000000090000000080104000000000000b000000000000a00000000000030000000000003000000000000800000000000040000000000003000000000000a0000000080101000000000000a00000000000070000000000003
  | 6, 0, 2 => 0x90000000000008000000000000500000000c8101000000008010000000000000070000000000008000000000000b0000000000005000000000000600000000c0108000000008410100000000c4101000000000610200000001001050000000006102000000000000e00000510c92020000000080109000000000000600000540c9201000000000000a000000000a10100000000000050000000002100000000000e100000000000610200000511092010000000000008000000001210100000000121020000000000005
  | 6, 0, 3 => 0x4000000000000e00000000000060000000109102000000000000100000000000060000000000004000000008010900000000000060000000000006000000000000600000000000070000000000007000000000e100000000000000c000003208020000000000121010000000080101000000000000700000000000060000000080109000000000000600000000c0105000000000000600000000c410100000000000040000000000008000000000000100000000000090000000080101000000008010100000000c0100
  | 6, 0, 4 => 0x8010a000005110920100000000000040000000000006000000000000400000000000080000000100101000000000000500000000000030000000000003000000000000700000000000070000000000008000005310520100000510c9201000000000000a00000000000010000000000003000000000000700000000801000000000000003000000000000b000000000a101000000010c10000000430c8200000000004010b0000000000006000000000a1010000043100201000000000000400000000c4100000000010c100
  | 6, 0, 5 => 0x80100000000000000a000000000a10200000000c4100000000000e1010000000002100000000000000900000000c410200000000000070000000000003000000000e1010000000000007000000010c10000000000000080000000000000000000000000600000000000040000000000008000000000000900000001001000000000000007000000000000a000000000000400000000c810c000000000000300000001081010000000108102000000000000400000000061000000000000006000000000000400000000c8100
  | 6, 0, 6 => 0x3000000010c10100000000000090000000080101000000000000200000000000030000000000004000000000000300000000c41090000000006100000000000000c00000531092010000000000006000000000000f0000031084202000000000000a0000000000008000000000000400000510c92010000000000004000000000a10100000000c81000000000000007000004310020100000000021020000000000009000000000000400000504c42020000000080109000000000000400000000000010000000000006
  | 6, 0, 7 => 0x30000000002102000000000a10000000000061000000000002102000000010010500000000000040000000000004000000000000600000000c81000000000000005000000000000400000000c81000000000080101000000000e1010000000080109000000000a100000000000001100000000c41000000000000003000000000000700000000801010000000000003000000000000600000001001010000000000003000000000000400000000000030000000000006000000010c10000000000061000000000000003
  | 6, 0, 8 => 0x6000000000000b000000010010500000000c4100000000000000d00000000000080000000000001000000000000900000520c52000000000100101000000001210000000000000030000000006100000000000e1000000000080101000000000000300000000000060000000006100000000000000b000000000000300000000000040000000080101000000000000b0000000000003000000000000e000000008010f000000000000700000000c810000000000000050000000000001000000000000c00000540c9201
  | 6, 0, 9 => 0x6000000000000300000000000050000000000003000000010c100000000010c100000000000000700000000c41020000000000008000000000000300000000000070000000000007000000000000d0000000000003000000000000200000510c920100000000c4102000000000000500000000c41090000000000005000000010c10000000000000070000000000003000000010c100000000000000500000431002010000000000003000000000000800000000c0105000000000000700000500c5200000000000e100
  | 6, 0, 10 => 0x8010100000000c4101000000008010a00000000c810100000000000050000000080101000000000a10000000000c01000000000012101000000000a1010000000000005000000000000200000001001050000052105201000000000000400000000000030000000012101000000000e100000000000000c00000000000010000000000008000000008010900000000c4101000000000000700000000c010800000000000000000000000003000000000000300000000000040000000000003000000010c1000000000006100
  | 6, 0, 11 => 0x40000000000004000000001210100000000c4100000000000000c0000043080201000000000000100000430c4200000000000000100000000000060000000000007000000000000600000000021000000000000003000000000000e000000000000700000000c51040000000006101000000008010900000000000060000000000003000000000a1020000000000006000000000000a0000000000006000000000000500000000c01050000000000003000000000000b000000010c10100000000c41050000000000002
  | 6, 0, 12 => 0x80000000000007000000000000a00000000000040000043100201000000000000f0000000006102000000000000500000504c42000000000109101000000010c100000000000e10200000000801040000000000005000000000000600000000801040000000000008000000000000d000000000000500000000c41050000000012102000000008010800000000000040000000000008000000000000300000000c010800000000c410000000000000030000000000007000000000e10000000000000070000053109202
  | 6, 0, 13 => 0x10010100000000801010000000000003000000000000800000000000060000000080101000000001210000000000401000000000000006000000000a100000000000000c00000000801010000000080109000000000e100000000000000d000000000000500000000c4100000000000000900000504c4202000000000000600000500c5200000000000000a0000000000007000000000a1020000000000005000000000a1020000043100201000000010c1000000000100101000000000000d00000000000030000000000006
  | 6, 0, 14 => 0xa00000000801090000000100105000000010c100000000008010000000000000030000000108102000002148420100000000c4100000000000000800000504c4201000000008010900000000c810c00000000000010000000000006000000000210100000000000030000000080104000000000a10100000430802000000000000005000000000e1020000000100101000000000000a000000000e1020000000000006000000000a1010000000012100000000000000a000000008010000000000c4101000000000e102
  | 6, 0, 15 => 0xa000000000000d0000000000000000000000000c00000000801080000000000004000000000000a00000000c0105000000000000600000531092010000000080100000000000000a0000000000009000000010c1020000000084102000000000000600000000c4100000000000000500000000000030000000000004000000000000c00000000c41000000000000001000005308520100000000000040000000000005000005308520100000000000030000054085201000000000000700000000000110000000000008
  | 6, 1, 0 => 0xf00000000c41010000000080101000000000000f0000000000001000000000000500000000c8100000000000000b000004310820100000000000090000000100105000000000000b000000000000c0000000000008000000000000400000000000030000000080101000000008010a000000000a1000000000000003000000008010e00000000c41000000000100101000000000000400000000000080000043100201000000000000800000000000030000000000003000000000000c00000000000050000000000004
  | 6, 1, 1 => 0xc4101000000000000300000000801000000000000003000000000a10000000000c410000000000000040000000000008000000000e1000000053105201000000000000500000000000080000000000008000000000000300000000121020000000006100000000000000500000000021020000000000007000000010c10000000000801090000000000008000000004010b000000010c10000000000000080000000000005000004310020100000000801000000000000012000000010c10000000000121000000000012101
  | 6, 1, 2 => 0x801000000000080101000000000000b0000000000004000000000000300000001041010000000100105000000000e10000000500c52000000000000003000000000000a000000000000400000000000040000000000005000000000000300000000000060000000012100000000000000300000000000040000000000004000000000a1000000000000006000000000000a00000000000030000000000004000000000000a00000000000070000000000001000000010c10000000000000080000000000003
  | 6, 1, 3 => 0x7000000000000600000000c410200000000c010500000000801090000000000004000000000000300000000000080000000084102000000000e100000000000000b0000000108101000000001210000000000000050000000100101000000010c100000000008010000000000c41020000000000007000000000000b0000000006101000000001210200000000121020000000000001000000000610100000000000070000000100101000000010c10000000000000030000051109202000000000e1000000000012102
  | 6, 1, 4 => 0x5000000000000c000000010c1000000000000003000000000000d000000000000600000000000030000000000011000000000000200000000000040000000080101000005110920200000000000050000000000003000000000000a00000000000060000000000006000000008010000000000c5100000000000000200000000000060000000012101000000010c1000000000000004000000008410100000000801090000000000006000000010c1000000000000003000000000000e000000000e1000000000000003
  | 6, 1, 5 => 0x801040000000000003000000000000300000314c4200000000000000600000000000050000000108102000000010c100000000000000300000000801090000000000003000000000000d0000000000004000000000000e0000000000003000000000000d000000000000300000000000030000000000003000000000000600000000c01080000000100105000000000000b000000000000900000000000040000000000005000000000a101000000000a1020000000000007000000000610100000000000090000000000007
  | 6, 1, 6 => 0x10c10100000001001010000000000003000000000a10200000000c810c0000000000009000000000000900000511092010000000000003000000000e1010000000002101000000000000100000000801000000000000003000000000610000000000c01050000000000004000000008010400000000000080000000000007000000000000f000000000000400000001001010000000000007000000000000c0000000000003000000000e100000000000000500000000c810000000000c410000000431002010000000000003
  | 6, 1, 7 => 0x610000000000000070000000000004000000010c1000000000000003000000004010000000000c410900000000000050000000000003000000008010100000001081010000000000005000000000000800000000000060000053109202000000000000500000000000030000000000004000000001210000000000c0108000000000610000000000000030000000000006000000010c1010000000080102000000000000800000000c5100000000000000f000000000000a000000000000b00000000000070000000000005
  | 6, 1, 8 => 0x5000000010c10000000540c920200000000000050000000000009000000010010500000000000060000000000005000000000000a0000000000005000000000000900000000801010000000000003000000010c1010000000000005000000000e1020000000080100000000000000600000000000080000000000006000000000000800000000000050000000100100000000000000600000000000070000000002100000000000000c000000000000100000000000090000000000007000000000000300000000c8102
  | 6, 1, 9 => 0xc000000000000c000000000000400000000801090000000000003000000000000a0000000000012000000000000d00000000000030000000000008000000000000c00000000000000000000000007000000000001000000000121000000000000004000005310920200000000000040000000000006000000000000f00000000c4100000000008010200000000000030000000000006000000000000c000000008010200000000c41050000000000005000000000000400000000000070000000000005000000000000d
  | 7, 0, 0 => 0x100100000000000000c0000000000003000000000000a0000000000001000000000000400000000000050000000000000000000000000200000000000090000000000001000000010810100000000000070000000000006000000000000800000000801000000000085101000000000a10100000000121000000000000008000000000000b000000010c100000000000e10200000001001010000000000002000000000000300000000000070000000000000000000000000000000000000080000000000002
  | 7, 0, 1 => 0x1000000000000900000000121010000000000005000000010010100000000c81000000000000001000000000000900000000000080000000000001000000000a1020000000080102000000000e101000000000000900000000000070000000000001000000010c1020000000000004000000000000300000000000010000000000001000000010d10200000000000020000000000003000000000000200000000801020000000000004000000010c100000000000000600000000000080000000000001000000010c102
  | 7, 0, 2 => 0x610200000000801010000000000006000000000210000000000121010000000000004000000010d1010000000000003000000010c1010000000000004000000000e10200000000000000000000000003000000000000100000000c8102000000000000600000000021000000000000007000000010c101000000000000500000000121000000000000007000000010c10000000000c010000000000021010000000012100000000000000900000000121000000000000009000000000610000000000000060000000000008
  | 7, 0, 3 => 0xc8102000000000610200000000000090000000000006000000008010000000001091020000000000004000000000000b00000000000080000000000006000000010c10200000000c810200000000000060000000000003000000000000d0000000080102000000000000500000000000070000000000001000000000000b00000000000010000000000003000000008410100000000000080000000000004000000000000e00000000000010000000000002000000000a102000000000000400000000000010000000000007
  | 7, 0, 4 => 0x500000001081010000000000001000000000000800000000000030000000000009000000000000b0000000000001000000000000100000000000000000000000000000000000000500000000000000000000000009000000000000300000000000030000000100101000000001210200000000000000000000000001000000000000800000000c4100000000004010200000000000030000000006102000000000000900000000121000000000000000000000000000a0000000000003
  | 7, 0, 5 => 0xd00000001001000000000000006000000000610100000000000060000000012101000000000000500000000c0100000000000000a000000000000000000000000080000000000001000000000000600000000000070000000000000000000010c101000000000000400000000c81010000000109102000000000000000000000c4101000000000000a000000000000d0000000000005000000000e1010000000000000000000000000600000000000050000000000008000000000000900000000000060000000000003
  | 7, 0, 6 => 0x12102000000000000900000000000030000000006100000000000000000000000000050000000109101000000008010000000000000080000000000000000000008010000000000c81000000000000004000000000000700000000c410100000000000060000000000001000000000000300000000000000000000000007000000000000300000000021000000000000008000000000000400000000000040000000000004000000000210200000000000050000000000008000000000000000000000000010000000000007
  | 7, 0, 7 => 0xc41000000000000004000000000000400000000000070000000000004000000000000400000001001010000000000000000000000000200000000000010000000006102000000000000e0000000006101000000000000700000000000010000000000005000000000610100000000000000000000000009000000000000100000000000000000000000000000000000000500000000000010000000000006000000000a1000000000000001000000000000200000000c81010000000000009000000010d1010000000000003
  | 7, 0, 8 => 0x3000000000000200000000801000000000000011000000000000300000000c41020000000000000000000000000b00000000021020000000000007000000000000500000000000050000000000004000000000210100000000000000000000000008000000000a10100000000000040000000000003000000008010000000000000020000000000004000000000000900000000021020000000000004000000000e1000000000000003000000000a101000000000000f000000000000300000000000070000000000009
  | 7, 0, 9 => 0xe10200000000c810100000000000040000000006100000000000000000000000000010000000000004000000000000d00000000000030000000006100000000000000400000000000010000000000007000000000000900000000c8100000000010c10000000000c81020000000000001000000000000c00000000c81000000000000003000000000e101000000000000400000000000020000000080102000000000000200000000000080000000000005000000000000c000000000000500000000000010000000000000
  | 7, 0, 10 => 0x9000000000000b000000000000b000000000000800000000c5100000000000a10000000000000070000000000008000000000000300000000c01000000000080101000000000000300000000000000000000000009000000000000b000000010c10100000000000010000000000005000000000000b000000000000900000000c4102000000000000000000000000070000000000000000000000610100000000000030000000000003000000000000300000000000010000000002101000000000000800000000c4102
  | 7, 0, 11 => 0x300000000c410100000000c8102000000000000100000000c510100000000000000000000000004000000000000a000000000000300000000000090000000080102000000000a1020000000000000000000000000100000000c81000000000000003000000000000100000000000000000000109101000000000000500000000000050000000000009000000000000800000000000020000000002100000000000000200000000000000000000000005000000000000700000000000000000000000006000000000000b
  | 7, 0, 12 => 0x3000000000a102000000000000100000000121000000000000003000000000e10200000000000050000000000005000000000000900000000000040000000000005000000010410100000000000050000000000007000000000000000000000000090000000000006000000000000200000000000000000000000006000000000000200000000000040000000000007000000000610200000000801000000000000005000000000000900000000000040000000000001000000000e10000000000000010000000006100
  | 7, 0, 13 => 0x90000000000005000000000000600000000000040000000012101000000000000100000000000050000000012100000000000000400000000c41020000000000004000000000a100000000000000400000000c41010000000000000000000000610100000000000020000000000003000000000000800000000000000000000000007000000000a10200000000000070000000000004000000010c10000000000c810100000000021010000000040100000000000610000000000c410000000000000010000000000009
  | 7, 0, 14 => 0xa1010000000000002000000000610200000000000020000000000000000000000000400000000000030000000000001000000000000200000000c51000000000000009000000000e10200000000c8102000000000000a0000000000006000000000000700000000000000000000000007000000000000000000000c910200000000000010000000000000000000000e1020000000000000000000000000700000000000000000000002100000000010c1020000000000001000000000000a0000000000007000000000000e
  | 7, 0, 15 => 0x100000000000060000000000008000000000a100000000000e10100000000c4100000000000000400000000c91020000000100101000000000000800000000000060000000000001000000010c102000000000000300000000000030000000000003000000000000700000000000030000000000001000000000000000000000000000000000000004000000010c10200000000000070000000000005000000000000b000000000000600000000000050000000000004000000000000800000000121010000000000003
  | 7, 1, 0 => 0x61010000000000000000000000000f0000000000000000000000000600000000000000000000000011000000004010000000000000070000000000001000000000000200000000021020000000000001000000001210000000000c41010000000000007000000000a1010000000000006000000000210100000000021000000000000001000000000000600000000000030000000000008000000000000c0000000000005000000000000b000000000000800000000c41000000000000007000000000e1010000000000000
  | 7, 1, 1 => 0xc00000000841020000000084101000000000000d000000000000900000000000050000000000006000000000000f0000000080100000000000e101000000000000000000000000040000000000001000000000000700000000121000000000000007000000001210200000000801010000000000008000000000000700000000c91010000000000003000000000000d000000000000000000000000090000000080100000000010c1010000000000000000000000e100000000000000600000000000020000000000005
  | 7, 1, 2 => 0x10000000000004000000000000e000000000a1000000000000000000000010c10100000000000010000000000005000000000a10000000000121020000000000001000000000000b000000000000000000000c5101000000000000b00000000c4102000000000000b0000000000001000000010c10000000000000060000000000003000000000a10100000000c41000000000000003000000000000600000000000090000000000005000000000000000000000000060000000000006000000000000a0000000000002
  | 7, 1, 3 => 0x300000000c410100000000c810100000001081020000000000009000000000000000000000c510000000000c4100000000010010000000000000070000000000004000000000000000000000000050000000084102000000000a101000000000000300000000000050000000000001000000000000800000000000040000000000000000000000210200000000000050000000000004000000000000200000000000060000000000001000000000000a00000000801010000000012102000000000e1000000000000000
  | 7, 1, 4 => 0x30000000000001000000000000100000000000040000000006100000000000000000000000000090000000000005000000000000100000000000040000000000003000000000000a000000000e10100000000000010000000000006000000001210100000000000010000000000001000000000000000000000c81000000000000005000000000000000000000000040000000000005000000000e1000000000000009000000000000300000000000000000000000003000000000e1000000000000007000000000000b
  | 7, 1, 5 => 0x1000000001210000000000000070000000000006000000000000100000000000030000000000000000000001210100000000c8101000000000000000000000c410200000000801000000000000006000000010c10000000000000080000000108102000000000a10200000000000040000000000003000000000000000000000000030000000000009000000010c100000000000a10000000000c4102000000008410100000000000020000000000007000000000000100000000000040000000000009
  | 7, 1, 6 => 0x3000000000000800000000000060000000012101000000000e100000000008010200000001051010000000012102000000000000700000000000000000000000009000000000000400000000801010000000000008000000010d1020000000000002000000000000200000000c810000000000c9101000000004010000000000000040000000000000000000010c10100000000061010000000000005
  | 8, 0, 0 => 0x2000000000000100000000000020000000000000000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000200000000000020000000000002000000000000000000000000010000000000000
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_928 roots_928 7 s ws hint
  | 1 => checkCutEntry dom_923 roots_923 7 s ws hint
  | 2 => checkCutEntry dom_927 roots_927 7 s ws hint
  | 3 => checkCutEntry dom_899 roots_899 6 s ws hint
  | 4 => checkCutEntry dom_911 roots_911 6 s ws hint
  | 5 => checkCutEntry dom_885 roots_885 6 s ws hint
  | 6 => checkCutEntry dom_668 roots_668 5 s ws hint
  | 7 => checkCutEntry dom_867 roots_867 6 s ws hint
  | 8 => checkCutEntry dom_766 roots_766 5 s ws hint
  | 9 => checkCutEntry dom_924 roots_924 6 s ws hint
  | 10 => checkCutEntry dom_772 roots_772 5 s ws hint
  | 11 => checkCutEntry dom_827 roots_827 5 s ws hint
  | 12 => checkCutEntry dom_811 roots_811 5 s ws hint
  | 13 => checkCutEntry dom_702 roots_702 5 s ws hint
  | 14 => checkCutEntry dom_851 roots_851 5 s ws hint
  | 15 => checkCutEntry dom_709 roots_709 5 s ws hint
  | 16 => checkCutEntry dom_849 roots_849 5 s ws hint
  | 17 => checkCutEntry dom_834 roots_834 5 s ws hint
  | 18 => checkCutEntry dom_765 roots_765 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_943 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_928 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_923 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_927 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_899 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_911 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_885 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_668 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_867 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_766 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_924 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_772 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_827 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_811 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_702 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_851 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_709 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_849 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_834 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_765 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_943 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_943 goalM u ys) : RunD dom_943 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_943 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 65 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 65 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 202 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 202 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_208 : ∀ i, 208 ≤ i → i < 222 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 208 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 222 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 30 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 30 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_943 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_943 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_943 roots_943 goal_943 10 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_943 goal_943 := by
    have h0 : isConstB dom_943 goal_943 = false := by decide +kernel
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
end S_943
theorem low_943 : Lower dom_943 roots_943 goal_943 10 := S_943.noCircuit

def dom_949 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_949 : Nat := 0xffeeff00e0a00000f0000000c0000000
def roots_949 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_949 : Lower dom_949 roots_949 goal_949 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 26, 30)] (by decide +kernel) (by decide +kernel) low_943

def top_dom : Nat := dom_949
def top_roots : List Nat := roots_949
def top_goal : Nat := goal_949
theorem top_low : Lower top_dom top_roots top_goal 11 := low_949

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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194077661451838090432623681548058624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT7 : ∀ r : Fin 128, top_goal.testBit r.val = (340194077661451838090432623681548058624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194077661451838090432623681548058624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (340194077661451838090432623681548058624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) top_goal 11 hT7 (by unfold IsConst; decide) top_low

end PEqualNP.Outside.V_meta_113426__k11_aux

theorem PEqualNP.Outside.V_meta_113426__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194077661451838090432623681548058624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194077661451838090432623681548058624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113426__k11_aux.upper, PEqualNP.Outside.V_meta_113426__k11_aux.lower⟩
