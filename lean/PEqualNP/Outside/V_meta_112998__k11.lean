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
namespace PEqualNP.Outside.V_meta_112998__k11_aux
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

def dom_459 : Nat := 0xa000a000a000a0000000000000000
def goal_459 : Nat := 0xa0008000800000000000000000000
def roots_459 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_459
def pairsG : List (Nat × Nat) := [(67, 83), (67, 99), (81, 83), (81, 113), (97, 99), (97, 113), (65, 83), (65, 99), (65, 113), (67, 115), (81, 115), (97, 115)]
def r1sG : List Nat := [67, 67, 81, 81, 97, 97, 65, 65, 65, 67, 81, 97]
def r2sG : List Nat := [83, 99, 83, 113, 99, 113, 83, 99, 113, 115, 115, 115]
def mpG : Nat := 0xfff
def pool6G : List Nat := [107001651749715, 107001649787235, 107001650828145]
def xsM : List Nat := roots_459.map (· &&& dom_459)
def goalM : Nat := goal_459 &&& dom_459
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80970843
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000000000000000000000000000a0000000a0000000000000000000000080008000800080000000000000000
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_459 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_459 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff0000, 16)], [(0xcccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc, 14), (0xffff000000000000ffff0000, 16)], [(0xcccccccc00000000cccccccc, 30), (0xffff000000000000ffff0000, 16)], [(0xcccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_459 == dom_459) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_459 goalM u ys) : RunD dom_459 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_459 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_459 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_459 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_459 roots_459 goal_459 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_459 goal_459 := by
    have h0 : isConstB dom_459 goal_459 = false := by decide +kernel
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
end S_459
theorem low_459 : Lower dom_459 roots_459 goal_459 4 := S_459.noCircuit

def dom_471 : Nat := 0x220022002200220000000000000000
def goal_471 : Nat := 0x220020002000000000000000000000
def roots_471 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_471 : Lower dom_471 roots_471 goal_471 4 :=
  lower_iso [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_459

def dom_472 : Nat := 0x110011001100110000000000000000
def goal_472 : Nat := 0x110010001000000000000000000000
def roots_472 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_472 : Lower dom_472 roots_472 goal_472 4 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_459

def dom_609 : Nat := 0x4040404000000000404040400000000
def goal_609 : Nat := 0x4040400000000000400000000000000
def roots_609 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_609 : Lower dom_609 roots_609 goal_609 4 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0x33333333333333333333333333333333, 2), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_459

def dom_610 : Nat := 0x2020202000000000202020200000000
def goal_610 : Nat := 0x2020200000000000200000000000000
def roots_610 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_610 : Lower dom_610 roots_610 goal_610 4 :=
  lower_iso [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_459

def dom_611 : Nat := 0x1010101000000000101010100000000
def goal_611 : Nat := 0x1010100000000000100000000000000
def roots_611 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_611 : Lower dom_611 roots_611 goal_611 4 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_459

def dom_684 : Nat := 0x8000800080008000800080008000800
def goal_684 : Nat := 0x8000800080000000800000000000000
def roots_684 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_684 : Lower dom_684 roots_684 goal_684 4 :=
  lower_iso [(0x33333333333333333333333333333333, 2), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccccccccccccccc, 62), (0xcccc0000cccc0000cccc0000cccc, 14), (0xffff000000000000ffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_459

def dom_744 : Nat := 0xf000f000f000f0000000000000000
def goal_744 : Nat := 0xf0008000c00000000000000000000
def roots_744 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_744 : Lower dom_744 roots_744 goal_744 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0000000000000000, 98, 99)] (by decide +kernel) (by decide +kernel) low_459

def dom_750 : Nat := 0x330033003300330000000000000000
def goal_750 : Nat := 0x330030003000000000000000000000
def roots_750 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_750 : Lower dom_750 roots_750 goal_750 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_471

def dom_756 : Nat := 0x550055005500550000000000000000
def goal_756 : Nat := 0x550050005400000000000000000000
def roots_756 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_756 : Lower dom_756 roots_756 goal_756 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440044004400440000000000000000, 80, 82)] (by decide +kernel) (by decide +kernel) low_472

def dom_769 : Nat := 0xa0a0a0a0a0a0a0a0000000000000000
def goal_769 : Nat := 0xa0a0a08080800000000000000000000
def roots_769 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_769 : Lower dom_769 roots_769 goal_769 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffff000000000000ffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_756

def dom_770 : Nat := 0x5050505050505050000000000000000
def goal_770 : Nat := 0x5050500040400000000000000000000
def roots_770 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_770
def pairsG : List (Nat × Nat) := [(66, 82), (72, 104), (74, 90), (74, 106), (80, 82), (80, 112), (88, 90), (88, 120), (96, 104), (96, 112), (98, 106), (98, 114)]
def r1sG : List Nat := [66, 72, 74, 74, 80, 80, 88, 88, 96, 96, 98, 98]
def r2sG : List Nat := [82, 104, 90, 106, 82, 112, 90, 120, 104, 112, 106, 114]
def mpG : Nat := 0xfff
def pool6G : List Nat := [81674212235858, 81674212370522, 81674212764264, 81674212896874, 81674213290608, 81674210801778, 81674211316344]
def xsM : List Nat := roots_770.map (· &&& dom_770)
def goalM : Nat := goal_770 &&& dom_770
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x936406b6
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000000000000000000050500000505000000000000000000000500050005000500000000000000000004040404040404040000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0000000000000000f000000000000000ce0000000000000c0d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaa0000000000000af500000000000005ce0000000000000c5d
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_770 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_770 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_770 == dom_770) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_770 goalM u ys) : RunD dom_770 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_770 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_770 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_770 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_770 roots_770 goal_770 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_770 goal_770 := by
    have h0 : isConstB dom_770 goal_770 = false := by decide +kernel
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
end S_770
theorem low_770 : Lower dom_770 roots_770 goal_770 4 := S_770.noCircuit

def dom_832 : Nat := 0xc0c0c0c000000000c0c0c0c00000000
def goal_832 : Nat := 0xc0c0c08000000000c00000000000000
def roots_832 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_832 : Lower dom_832 roots_832 goal_832 5 :=
  lower_iso [(0x33333333333333333333333333333333, 2), (0x22222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff0000, 16), (0xffff0000ffff0000, 48)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_756

def dom_833 : Nat := 0x3030303000000000303030300000000
def goal_833 : Nat := 0x3030300000000000300000000000000
def roots_833 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_833 : Lower dom_833 roots_833 goal_833 4 :=
  lower_iso [(0xf000f000f000f000f000f000f000f0, 4), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_750

def dom_839 : Nat := 0xa0a0a0a000000000a0a0a0a00000000
def goal_839 : Nat := 0xa0a0a08000000000a00000000000000
def roots_839 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_839 : Lower dom_839 roots_839 goal_839 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xf000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff0000, 16), (0xffff0000ffff0000, 48)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_756

def dom_840 : Nat := 0x5050505000000000505050500000000
def goal_840 : Nat := 0x5050500000000000500000000000000
def roots_840 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_840 : Lower dom_840 roots_840 goal_840 4 :=
  lower_iso [(0x22222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f0, 4), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_750

def dom_887 : Nat := 0xa0a00000a0a00000a0a00000a0a0000
def goal_887 : Nat := 0xa0a0000080800000a00000000000000
def roots_887 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_887 : Lower dom_887 roots_887 goal_887 4 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xffff0000ffff0000, 48)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_770

def dom_888 : Nat := 0x5050000050500000505000005050000
def goal_888 : Nat := 0x5050000040400000500000000000000
def roots_888 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_888 : Lower dom_888 roots_888 goal_888 4 :=
  lower_iso [(0xffff0000ffff0000, 48)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_770

def dom_903 : Nat := 0xc000c000c000c000c000c000c000c00
def goal_903 : Nat := 0xc000c000c0000000c00000000000000
def roots_903 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_903 : Lower dom_903 roots_903 goal_903 4 :=
  lower_iso [(0x33333333333333333333333333333333, 2), (0xf000f000f000f000f000f000f000f0, 4), (0xf0f0f0f0f0f0f0f0, 60), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xffff000000000000ffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_750

def dom_911 : Nat := 0xa000a000a000a000a000a000a000a00
def goal_911 : Nat := 0xa000a00080000000a00000000000000
def roots_911 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_911 : Lower dom_911 roots_911 goal_911 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x22222222222222222222222222222222, 1), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccccccccccccccc, 62), (0xcccc0000cccc0000cccc0000cccc, 14), (0xffff000000000000ffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_744

def dom_912 : Nat := 0x5000500050005000500050005000500
def goal_912 : Nat := 0x5000500040000000500000000000000
def roots_912 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_912 : Lower dom_912 roots_912 goal_912 5 :=
  lower_iso [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x22222222222222222222222222222222, 1), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccccccccccccccc, 62), (0xcccc0000cccc0000cccc0000cccc, 14), (0xffff000000000000ffff0000, 16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_744

def dom_915 : Nat := 0xa000a000a000a000a000a000a000a
def goal_915 : Nat := 0xa0008000800000000000000000000
def roots_915 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_915 : Lower dom_915 roots_915 goal_915 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0000000000000000, 19, 83)] (by decide +kernel) (by decide +kernel) low_459

def dom_929 : Nat := 0x8080808080808080808080808080808
def goal_929 : Nat := 0x8080808080800000800000000000000
def roots_929 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_929 : Lower dom_929 roots_929 goal_929 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0x33333333333333333333333333333333, 2), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaaaaaaaaaaaaaaaa, 63), (0x22222222222222222222222222222222, 1), (0xcccc0000cccc0000cccc0000cccc, 14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_744

def dom_930 : Nat := 0x4040404040404040404040404040404
def goal_930 : Nat := 0x4040400040400000400000000000000
def roots_930 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_930 : Lower dom_930 roots_930 goal_930 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404000000000404040400000000, 26, 58)] (by decide +kernel) (by decide +kernel) low_609

def dom_931 : Nat := 0x2020202020202020202020202020202
def goal_931 : Nat := 0x2020200000000000200000000000000
def roots_931 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_931 : Lower dom_931 roots_931 goal_931 5 :=
  lower_iso [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_915

def dom_932 : Nat := 0x1010101010101010101010101010101
def goal_932 : Nat := 0x1010100000000000100000000000000
def roots_932 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_932 : Lower dom_932 roots_932 goal_932 5 :=
  lower_iso [(0x55555555555555555555555555555555, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_915

def dom_943 : Nat := 0xf0f0f0f0f0f0f0f0000000000000000
def goal_943 : Nat := 0xf0f0f080c0c00000000000000000000
def roots_943 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_943 : Lower dom_943 roots_943 goal_943 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0000000000000000, 98, 99), (0xf000f000f000f000000000000000000, 96, 104)] (by decide +kernel) (by decide +kernel) low_459

def dom_962 : Nat := 0xf0f0f0f000000000f0f0f0f00000000
def goal_962 : Nat := 0xf0f0f08000000000f00000000000000
def roots_962 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]
theorem low_962 : Lower dom_962 roots_962 goal_962 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000a0a0a0a00000000, 98, 99), (0xc0c0c0c000000000c0c0c0c00000000, 97, 99)] (by decide +kernel) (by decide +kernel) low_609

def dom_978 : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def goal_978 : Nat := 0xf0f00000c0c00000f00000000000000
def roots_978 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_978 : Lower dom_978 roots_978 goal_978 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_887

def dom_990 : Nat := 0xf000f000f000f000f000f000f000f00
def goal_990 : Nat := 0xf000f000c0000000f00000000000000
def roots_990 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_990 : Lower dom_990 roots_990 goal_990 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c000c000c000c000c00, 88, 90)] (by decide +kernel) (by decide +kernel) low_684

def dom_992 : Nat := 0xf000f000f000f000f000f000f000f
def goal_992 : Nat := 0xf0008000c00000000000000000000
def roots_992 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_992 : Lower dom_992 roots_992 goal_992 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000a000a000a000a, 98, 99), (0xf000f000f000f0000000000000000, 18, 82)] (by decide +kernel) (by decide +kernel) low_459

def dom_996 : Nat := 0x330033003300330033003300330033
def goal_996 : Nat := 0x330030003000000000000000000000
def roots_996 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_996 : Lower dom_996 roots_996 goal_996 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x330033003300330000000000000000, 20, 84)] (by decide +kernel) (by decide +kernel) low_471

def dom_1003 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def goal_1003 : Nat := 0xc0c0c080c0c00000c00000000000000
def roots_1003 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_1003
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (26, 58), (26, 90), (27, 59), (27, 91), (35, 99), (42, 58), (42, 106), (43, 59), (43, 107), (50, 58), (50, 114), (51, 59), (51, 115), (66, 82), (67, 83), (67, 99), (74, 90), (74, 106), (75, 91), (75, 107), (98, 99), (98, 106), (98, 114)]
def r1sG : List Nat := [18, 19, 26, 26, 27, 27, 35, 42, 42, 43, 43, 50, 50, 51, 51, 66, 67, 67, 74, 74, 75, 75, 98, 98, 98]
def r2sG : List Nat := [82, 83, 58, 90, 59, 91, 99, 58, 106, 59, 107, 58, 114, 59, 115, 82, 83, 99, 90, 106, 91, 107, 99, 106, 114]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [28669214079802, 28669214610258, 28669215202138, 28669215730275, 28669216256619, 28669212572275]
def xsM : List Nat := roots_1003.map (· &&& dom_1003)
def goalM : Nat := goal_1003 &&& dom_1003
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe647aa70
  | 4, 0, 0 => 0xa0329e065575ca2a30d434bd
  | 5, 0, 0 => 0xeabf2853d0e29ed04fc4aeb3430b28de3d220af414f7472a
  | 6, 0, 0 => 0x36e06712
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000c0c0c0c000000000c000c000c000c000c0000000c0000000c0c0c0c0c0c0c0c00000000000000000c0c00000c0c00000c0c00000c0c00000c0c0c0c000000000c0c0000000000000c0c00000c0c000000000000000000000c000c000c000c000c000c000c000c0008080808080808080808080808080808
  | 0, 1 => 0xc0c0c0c0c0c0c0c00000c0c00000c0c00000c0c00000c0c0c0c0c0c0c0c0c0c0c0c00000c0c0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x872105574605534105
  | 5, 0, 0 => 0x8574106574210657410a6057109507410a55741096
  | 6, 0, 0 => 0x574105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c07fc000000000003c003c0000000001ff8000000000000000783f0000000001c07800000000000000000000000000003c07bc0000000000336672
  | 0, 1 => 0x7fff0000000001ff87c00000000001fff83f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ea7fd40000000000bc2fbc0000000001ffd56b000000000115fabf0000000001ea7fd4000000000115d02b0000000000bc2fbc0000000000736672
  | 0, 1 => 0x2a940000000000ea05400000000001ffffff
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
  | 4, 0, 0 => 0xa63db9b08df3e9fa6c66665f5d0cee1c36e067121eefbbd70e02642d
  | 5, 0, 0 => 0xe275540fe19ca8cae1633398d640899fcc3942b6c49830b1ae6da47795ca323194fe6b788a6c9da080516ef57d97b3917c2fc5a9744211667423d4f360fc2d2e564b79424f179894436c208042eab95642043298402196a93b30e9fa36e0671232230bb1301e87c62b0cdfdd2972e0c11a9d514508bf2645
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3000000000000000000000000010000000000000000000000000000000000000020000000000002
  | 5, 0, 0 => 0x100000000000010000000000001000000000000400000000000010000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000020000000000003000000000000100000000000010000000000004000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000010000000000003000000000000300000000000010000000000002
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_930 roots_930 5 s ws hint
  | 1 => checkCutEntry dom_832 roots_832 5 s ws hint
  | 2 => checkCutEntry dom_929 roots_929 5 s ws hint
  | 3 => checkCutEntry dom_903 roots_903 4 s ws hint
  | 4 => checkCutEntry dom_684 roots_684 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_1003 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_930 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_832 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_929 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_903 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_684 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_1003 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_1003 goalM u ys) : RunD dom_1003 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_1003 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_1003 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_1003 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_1003 roots_1003 goal_1003 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_1003 goal_1003 := by
    have h0 : isConstB dom_1003 goal_1003 = false := by decide +kernel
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
end S_1003
theorem low_1003 : Lower dom_1003 roots_1003 goal_1003 7 := S_1003.noCircuit

def dom_1004 : Nat := 0x3030303030303030303030303030303
def goal_1004 : Nat := 0x3030300000000000300000000000000
def roots_1004 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_1004 : Lower dom_1004 roots_1004 goal_1004 5 :=
  lower_iso [(0xf000f000f000f000f000f000f000f0, 4), (0xffffffff00000000, 32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_996

def dom_1007 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal_1007 : Nat := 0xa0a0a08080800000a00000000000000
def roots_1007 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_1007
def pairsG : List (Nat × Nat) := [(19, 83), (25, 57), (27, 59), (27, 91), (35, 99), (41, 57), (41, 105), (43, 59), (43, 107), (49, 57), (49, 113), (51, 59), (51, 115), (67, 83), (67, 99), (73, 105), (75, 91), (75, 107), (81, 83), (81, 113), (89, 91), (89, 121), (97, 99), (97, 105), (97, 113)]
def r1sG : List Nat := [19, 25, 27, 27, 35, 41, 41, 43, 43, 49, 49, 51, 51, 67, 67, 73, 75, 75, 81, 81, 89, 89, 97, 97, 97]
def r2sG : List Nat := [83, 57, 59, 91, 99, 57, 105, 59, 107, 57, 113, 59, 115, 83, 99, 105, 91, 107, 83, 113, 91, 121, 99, 105, 113]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [29794512354105, 29794513410899, 29794513938787, 29794514465131, 29794510666099]
def xsM : List Nat := roots_1007.map (· &&& dom_1007)
def goalM : Nat := goal_1007 &&& dom_1007
def NN : Nat → Nat
  | 4 => 1
  | 5 => 13
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1d608fa5
  | 5, 0, 0 => 0xf1da99bfe5b767a1c3324a04a7024b029ab87e41909c200d8d71d3b78611801934b7a5751836e90f18331ff91327ac880c3dd9b2
  | 6, 0, 0 => 0xa7024b029de9f5a693c4d3c17d5ea8cc357cef91217a2e340bab2fa1045fa693
  | 7, 0, 0 => 0x93c4d3c1
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a000000000000000000000a0a00000a0a00000a0a00000a0a000000000a0a0a0a000000000a0a0a0a0a0a0a0a0000000000000000000000000a0a00000a0a000000000000000000000a0a0000000000000a0a0000000000000a000a000a000a000a000a000a000a0008080808080808080808080808080808
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a000a00000000000a000a00000000000a0a0a000a0a0a000a000a000a000a0002020202020202020202020202020202080808080808080800000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a000000000a0a00000a0a0a0a0a0a0a0a0a0a
  | 0, 2 => 0xa0a0000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4188205
  | 5, 0, 0 => 0xea4c42063a92104180a4858f501d41019409080af501d4e0194ea6a4606391220818075058653a9215998ea1882063a921021807080c55
  | 6, 0, 0 => 0x1d410194ea22420601d49081407525c050292103d4075242c53a9210198ea488206
  | 7, 0, 0 => 0x7524205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 4
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe0000000000001c3e1f000000000003fe00f0000000001c0000000000000003c00000000000000001e0000000000003381ee000000000003799d
  | 0, 1 => 0x1fff00000000000001e000000000003f81ee0000000001fc866200000000000360000000000001c01ff000000000003c1e0f0000000001c3ffff
  | 0, 2 => 0x3fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fff5590000000000c2c15000000000001520090000000001ead55000000000013d34090000000001281ea60000000000b38bee000000000057799d
  | 0, 1 => 0xaa60000000000a28be60000000001bfbfef0000000001a8866200000000005771190000000001eadff600000000013d3eaf0000000000c2cbf6
  | 0, 2 => 0x12814000000000000152aaf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 18 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 18 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 3 => 2
  | 4 => 11
  | 5 => 72
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xdcc9f5bab67bc2b0
  | 4, 0, 0 => 0xb14e530493f17b1193c4d3c17d5ea8cc5c9b4b00577e850b541b4983479786cf408211b218bec2da1618cfad
  | 5, 0, 0 => 0xaa6ce047a9f74b5f9f4dd68c9f4bb16a9de9f5a69de126d99b9e3ff393c4d3c18dff643e89ea623a8783cab18173aad07d5ea8cc79e30c12758e46d172574ee96d5752a46b0d7fdb69028d63681cd84b64be7b9e649b74b95f6e050d5ba5c14556647a5451611cac4c0574224a5312de49f9630b49d464764907da18453f9650451529f2440e6cb2426a17234208a8ff3e2d60dd3afaf1b739cd0e4e39233bbf386d393b357cef9131a1a76f2df1453a25356d112503e9ba22cafafa22bd10ca217a2e34214ac6321da0eb9518cceb3417a1622f14f575b210eb60011090887b0ec8399d0c9b5b000bab2fa10b14033f058c1bdf04ee1f8a045fa693000fa192
  | 5, 0, 1 => 0xe11fde93dd35dba4d91ca52cd8de98cebca1e193b90fc27bb5b1dc5fb1b4a03f
  | 6, 0, 0 => 0xdd35dba4d8de98ceb5b1dc5f9de126d98173aad06d5752a469028d635f6e050d5ba5c14539233bbf1090887b000fa192
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x30000000000001
  | 4, 0, 0 => 0x10000000000005000000000000200000000801020000000000007000000000000100000000851010000000000001000000000000000000000000030000000000006
  | 5, 0, 0 => 0x30000000000000000000000000100000000000010000000000002000000000000000000000000020000000000003000000000000100000000000010000000000002000000000000600000000c410100000000000020000000000009000000000000300000000000020000000000003000000000000000000000000010000000000000000000000000500000000000060000000000002000000000000800000000c0100000000000000700000000000060000000000006000000000000500000000000030000000000000
  | 5, 0, 1 => 0xc01000000000000001000000000000400000000801040000000000001000000000000000000000c0105000000000000200000000c0103000000000000600000000000030000000000003000000000000000000000c01000000000000001000000000000000000000000000000000000003000000000000000000000c8102000000000000700000000000010000000000001000000000000200000000000050000000000000000000000000500000000801020000000000004000000000000200000000c41010000000080102
  | 5, 0, 2 => 0x100000000000020000000000007000000000000200000000000030000000000000000000000000200000000c4100
  | 6, 0, 0 => 0x200000000000040000000000004000000000000000000000000030000000000000000000000000100000000000010000000000002000000000000300000000000040000000000000
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_915 roots_915 5 s ws hint
  | 1 => checkCutEntry dom_769 roots_769 5 s ws hint
  | 2 => checkCutEntry dom_931 roots_931 5 s ws hint
  | 3 => checkCutEntry dom_839 roots_839 5 s ws hint
  | 4 => checkCutEntry dom_929 roots_929 5 s ws hint
  | 5 => checkCutEntry dom_911 roots_911 5 s ws hint
  | 6 => checkCutEntry dom_610 roots_610 4 s ws hint
  | 7 => checkCutEntry dom_887 roots_887 4 s ws hint
  | 8 => checkCutEntry dom_684 roots_684 4 s ws hint
  | 9 => checkCutEntry dom_459 roots_459 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_1007 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_915 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_769 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_931 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_839 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_929 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_911 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_610 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_887 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_684 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_459 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_1007 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_1007 == dom_1007) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_1007 goalM u ys) : RunD dom_1007 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_1007 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_1007 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_1007 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_1007 roots_1007 goal_1007 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_1007 goal_1007 := by
    have h0 : isConstB dom_1007 goal_1007 = false := by decide +kernel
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
end S_1007
theorem low_1007 : Lower dom_1007 roots_1007 goal_1007 8 := S_1007.noCircuit

def dom_1008 : Nat := 0x5050505050505050505050505050505
def goal_1008 : Nat := 0x5050500040400000500000000000000
def roots_1008 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_1008
def pairsG : List (Nat × Nat) := [(18, 82), (24, 56), (26, 58), (26, 90), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (66, 82), (72, 104), (74, 90), (74, 106), (80, 82), (80, 112), (88, 90), (88, 120), (96, 104), (96, 112), (98, 106), (98, 114)]
def r1sG : List Nat := [18, 24, 26, 26, 40, 40, 42, 42, 48, 48, 50, 50, 66, 72, 74, 74, 80, 80, 88, 88, 96, 96, 98, 98]
def r2sG : List Nat := [82, 56, 58, 90, 56, 104, 58, 106, 56, 112, 58, 114, 82, 104, 90, 106, 82, 112, 90, 120, 104, 112, 106, 114]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [28690688916024, 28690690366034, 28690690894440, 28690691420784, 28690687342712]
def xsM : List Nat := roots_1008.map (· &&& dom_1008)
def goalM : Nat := goal_1008 &&& dom_1008
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4ad1ad632a341f47
  | 6, 0, 0 => 0x63fba693
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050000050500000505000005050000050500000505000000000000000000000505050505050505000000000000000005050505000000000505050500000000050005000500050005000500050005000404040404040404040404040404040400000505000005050000050500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8f545846885
  | 6, 0, 0 => 0x47915
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 4
  | 5 => 22
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f00000000000f00000000000000fff0000000000000f00ff000000000000ce0fe0000000000c0dccd0000000000f0f0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaf5f5f0000000000af5a090000000000fffaa90000000000faaff600000000005ce5fe0000000000c5dccd000000000050a0a0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 7 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 7 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 24
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xf47298367daa8cf263fba69349e67afa
  | 5, 0, 0 => 0xf35b166dedd9dd49d7c6e0f1d218ccfcd170ddaabf875ee2b761cb8eb26a2118ac7005b0a4b6e4669941934a72fb52c963fba6934b38f24e479c412f4021eab729aa01ef25d54eca1d69dc8619a9da00190550fa0b4a0136090e07890454d2ae
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2000000000000100000000000000000000000000
  | 5, 0, 0 => 0x200000000000000000000000000000000000000100000000000000000000000001000000000000000000000000050000000000004000000000000100000000000020000000000004000000000000000000000000010000000000003000000000000000000000000000000000000003000000000000100000000000010000000000003000000000000000000000000000000000000000
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_932 roots_932 5 s ws hint
  | 1 => checkCutEntry dom_912 roots_912 5 s ws hint
  | 2 => checkCutEntry dom_770 roots_770 4 s ws hint
  | 3 => checkCutEntry dom_611 roots_611 4 s ws hint
  | 4 => checkCutEntry dom_840 roots_840 4 s ws hint
  | 5 => checkCutEntry dom_930 roots_930 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_1008 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_932 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_912 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_770 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_611 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_840 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_930 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_1008 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_1008 == dom_1008) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_1008 goalM u ys) : RunD dom_1008 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_1008 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_1008 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_1008 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_1008 roots_1008 goal_1008 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_1008 goal_1008 := by
    have h0 : isConstB dom_1008 goal_1008 = false := by decide +kernel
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
end S_1008
theorem low_1008 : Lower dom_1008 roots_1008 goal_1008 7 := S_1008.noCircuit

def dom_1022 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_1022 : Nat := 0xf0f0f080c0c00000f00000000000000
def roots_1022 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
namespace S_1022
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (66, 82), (67, 83), (67, 99), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 113), (88, 90), (88, 120), (89, 91), (89, 121), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (98, 99), (98, 106), (98, 114)]
def r1sG : List Nat := [18, 19, 24, 25, 26, 26, 27, 27, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 66, 67, 67, 72, 73, 74, 74, 75, 75, 80, 80, 81, 81, 88, 88, 89, 89, 96, 96, 97, 97, 97, 98, 98, 98]
def r2sG : List Nat := [82, 83, 56, 57, 58, 90, 59, 91, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 82, 83, 99, 104, 105, 90, 106, 91, 107, 82, 112, 83, 113, 90, 120, 91, 121, 104, 112, 99, 105, 113, 99, 106, 114]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [98067850410041, 54083728271416, 107829907837778, 54083090331960, 54083072440888, 54082686636600, 47456576878649, 82781658567506, 56226142042211, 27592370516024, 89404749265464, 54083493390392, 98067849368121, 89404730849384, 82781609146936, 26470189250872, 26470191354706, 26470192343139, 26470192869483, 26470193395827]
def xsM : List Nat := roots_1022.map (· &&& dom_1022)
def goalM : Nat := goal_1022 &&& dom_1022
def NN : Nat → Nat
  | 3 => 1
  | 4 => 30
  | 5 => 192
  | 6 => 574
  | 7 => 319
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x18a046b6
  | 4, 0, 0 => 0xeff2a3e1e5d1dd05df2a6d00d3ca684dd336eae4cedc66d3b0fd0848a83d61759fb301b499b7928796e1a3629113af468c5ddaa185f729eb7f97d1747e9f594478674a5171cb352569673be25a8932105549d6704501c5ca3f0085283e514ca034ef2af22993e165294bb4b913d3a40210e088e309ee1fe9
  | 5, 0, 0 => 0x53dcf65b516ec6d050d2e2bb50cbda7b4ff41fd74d1d7d0749db2f3b47e4c0b54745cbbe471a593e45892c3b43a9b0b54130496e3fb7d7c83fac02033effe1c73ee0ff943a3f4f683a1a1f983a0f1fda39f770113968b1bd387b6f2b378ccd4534ecc56d34cfc43a32f9ff6731ceb0dc2ff9431c2ece0efa2c7fb93a2969c11d2747ccd825dd34832581b0cc2525324c229eb55d229166e4219ffc811f3cd5571efff47c1ccca8621c3e69fe1afcbe2a1af48ab119c4afc018f374a5165256a0147518bc128ba96a124f204e120b4659120359870faf72080f288b650ef059480938058306f1184d054b066f04c8139e03f774c201aa579a004148fb000d6a8e
  | 5, 0, 1 => 0xa154ba04a071f62d9fc2b3b99f0ea4309dca46979c344dca9b7689469a103d6799d5cc629798b86694d89390906af71b8d8feba18a23dbdc8a22e85e89df8604895ae50088f5cafa88b6168f87b7125c87acde31878333ef862ddcfb85cf59ed85b3068a839a93a08361833c80b653ec7dd18e437b7246e17b3cfe78795a836f78acf776776f36967541d7c073c9661a73241a58731062cb71e2afbe70a73ee36d73e4d46ca7ea4e6b145db06ad92b8269fb019f69083aa2686750a06766ebe7663d711f619e46f760d35eb860cb9e665f4529485e3270f05e2e78f95dd7c5245d76d73e5ae6a2a159797857581f3ffa581b260756b51fcb56244e3f54e48033
  | 5, 0, 2 => 0xfc207d80faae6cb5fa655edffa3ff1e8f99aca63f74ceec8f622838df3ebc89bf35991ccf31a3bd3f170227aef144471edf4146fedd91d12ed57d6c4eca97272ebf0a134eaf180cee974b761e8492819e8446f75e75a939ee6de317de6a0a91be5aea37fe36cd603e285383ee0b57a8ce024042fdfa53732deddfb93dc63ab84dc5a4994dad9eb4bda6c9ae7d9e49678d955d505d75c3cc1d73fc037d66f857fd48fdc04d0da7f21ca56373ec8a612cfc4118e2bc169b14ebea5420abcee722dbb029261ba52772ab8fd3a66b8e53424b4ec44fab2b3f7d8b0a69c63ae70b358ab1b1e90a7619705a6d70bd2a6caacf9a6c419a8a5e51a8ca497644fa3ddf48b
  | 6, 0, 0 => 0x1c557fb31c05a7711b4c04071af1b2831aba7a2c1a26d8441989741b18958bcd182bd2d117b6f8c017a34fe8179ecdb71712bb0f16989ed91637b9f016123f7915ca03c114a2e2c51472b337146fc8d014271118136f697d136d0c0e128aa7ba127bcbc710e9625f10d04eb910a31db91092b6ae103b97b2101b03040fc609a30f5d25820f59f7a00f53282c0d60d9b90d48b6fa0ccd17690cc5e1e80c5de4050bad00ce0ba8e8df0b612cf90a734b500a52149e09af0b54098ea9ed086c42ec08406158079dc835079cd4b707957d7b0774b22a07161e3c07149961070942cb05f7895b048d9caa0470915d044cb92d03a45d0e032a522c02d9c44d00f69742
  | 6, 0, 1 => 0x3b0ea2153ace14533aba32213a4ee27839a618e7391105223896044d368f319c35aa3c09354d1fa835212c6534282f6b340730373288b0643272e6a630f6456a3051c8452f0917802ee600bb2ec308bc2e371a052de630952d76e0f72ce229f02cb2f1522c50548d2c26eea42b41d9812a57b3342a4ef8192a16609a289160df2719dd8e26c24c7c26559d92260e5f0025b7c73d25a9239a2528c089250f4f1824fa88a124deb460244d176d236972d52301deea22f3288f22e3353122b82763225421b22220fe7820d99dd1206eb6db203bc1de1fd0e46a1f8e14931f1bd4021ed8770c1ec66f731e85cf911e793adf1e2782151df41f331db455121d85f7fa
  | 6, 0, 2 => 0x52ebce0a52e9a65d52d551f852998167521261064fc4b0a94fb6be114f5285ac4f3df6c74f1978e44ea1d5904d39435f4d186dab4c862bed4c48c59a4bcaeded4b9d0ccf4b59dcba4b0dba474ac0eb584aaa477549e2081d49c9915e4980ef69491a555e4902883748f6e6cb48cd4183489d2ae34898f7cc4870757a483142474814268047f6f1f347b1ceee47b131b746bcf2d8462e39ed4617ebfa45f16c5745c40c7245c35ee945aa04b2444d6cff432bc73742cfa91342cef020426f40f741bb7eb641b3e05b40a1047c409781c040518c303f1edbc23f0389713edec90a3ebbecf73ea21b843ddf30333cfcc5083ce4bde63c8981293bd1225c3bb0f5ab
  | 6, 0, 3 => 0x6eebba666ea92b566e9cb6086e8867176e80154b6e0508d06dc4a5946c6fbec46c5e12e36c2931ad6bcdad486a4d5cbf6a0b1d5c69a9c9a6692fad7068d426e668b62122687bb8c46801fa63673d002666fdaa2d66fc24c9667cd7906678e530660560e665ccd0bf655390d4653f8a0a651707b863be785d63ac06a4639904da62f51e466217c829616f9a1a61267cee6036e5515fd259755f290cf45f016ed05ed4ef285e5e7e3a5e5d6a6c5d3e13fe5cf8a96b5cd5700c5b1c3ec85af4f4915aa978bb5a96e99c5a3bb4cf59c070405829f23f57cd8df95696d135563b6ba55582a03954d4d43d547fe787544dc39e53cb227e53a5299d5335c3da52f691c3
  | 6, 0, 4 => 0x8c3099278bab30238b32b2128b0a2fc08ac68ec089c33a8b8803854187dfd1b887710a9087103618870b70d486fa03a986b21eab862ddcfb85eeb4b385de772385dcb48e85cc44dc85849e0083c85f8d8348a2fc83313c0681b93f95818e466180f177ea80e69006804fd496801ea3fc7fd9fa9b7f210fef7e9eaaee7e39e2a27c25b4d27ba0925e7b286f767afc77107ab98fa17a9809db7a6ca3037a11ae3979f51b0179acc9ee7987609579658b5c78d2f89b774369aa7731f7e2769d721f762262da7526ae14750a503774cfbd7973f0d8e873eb1c167389550c7370ac68720adf8771f416f0719df3ab7094516e707feadb70767031701f70e96f5cd3cd
  | 6, 0, 5 => 0xa68d8313a660a55ca5d88dd4a5cc2e3fa57fc9d8a5308ffea5035353a4ff0e83a4aeb2a9a438b486a38ed704a36d774ba1d73537a1cebc50a15a4599a1315baba01041729fb77d769f3c0eee9d48290b9d41560c9ce98ade9c4e13279be87c989aa8d63b99b3b6099990eb539908a0a698d080ba98aea7399870c155977efc99973e9c1997213e7c96ea6c9696b56d4596389b2895f5618e95c9c62595604dc995427d269539b47b94f2dd5994564d8693f830d8938792d692a254ec91a8e6fe91764fb791737c8590ed20e390bdd4129021d8588f8532b28e5a78a88e4804428e2540af8e0a9ce38deaca978dc02dba8da81e1a8da60ed48da5b0ac8d19c221
  | 6, 0, 6 => 0xc10ab86cc067b91ec03bcc3ebf54b6c0bf490413bed2817ebe81ce9bbe394022be191be9bdd06960bdc229bcbda4891bbd613391bce46b56bc511ab3bbe0375ebb701514bb09a11bba48e9f5b92737afb71c1ef4b717fcbdb628dc0fb624dc05b52b01efb513b7c8b4723434b4662e61b406a8b1b39b4622b38f705db3607ac4b2e02de9b271b9f3b1b5aa96b136704eb0f58cd1b09709f0b04355cbb01a3295af6e323caef36f61aed9289eae699d16ae1a0ec3ad72cc64ad49241ead3bd93fad179c9cac635942ac5881dfac577ed7ab703b9fab02e83caab82d86aa50a62aaa41fd7da9fb22faa9a5e5daa92ddfcca851c261a82c0099a7ac679da6dd6dc1
  | 6, 0, 7 => 0xe1ce19d0e1add07de16eca24e16c06cee1304564dff064dedf42ee5adf029702de6aedc1de5e8784de468211dd8482efdc2cd964dc03c359dbceab4cdbc38cffd91c96c4d9077fefd8aacaead81378a1d7d8c1b3d612e1f9d5b8bfded5285f74d4af0cc0d4959d3ad3930a8ed35f860cd2a0299dd2609ae1d21014dbd209287fd1f40300d012f444cff0737ccfb164c7cfac69e5ceca10fbcd5f0adccd044eb9cc226ad9cad4dfb6ca9a9606ca821275ca776e98ca523a31ca07bc99c9466524c9134688c84ee748c7cf15e3c761be36c6e08168c52850afc477258cc465d378c3f4c9bdc3eb7dcac33ecbecc1f3e264c1d8ba39c1b43de4c18e2d88c17cc034
  | 6, 0, 8 => 0xffc6eca2ffba0a5affaeab33ff7e259cfeda50eefe074a36fe0656b8fda1d75afd27c376fcc604f9fca6e830fc9984e9fc923191fb66a249fa88c542fa678c16f99771b2f94a9d8af881b2d8f79a61eaf6dc3011f601e935f5d8446af590be1ff55fe35cf4ae917ef45ff599f30c9496f288dfa4f2817677f27c7308f1d77b86f1d50e18f0a576d1f0555f12f03926b7ef77c3c4ef3fa8f4ef3ceda3ef24701fee481924ee007329ec05d395eb2a7f7cea95c875ea3eef18e9b3a1e6e92c30d3e6c137cbe68ce093e646e967e623265ce5b9d8c6e59f181fe4cd7c13e439d64de4093c17e3bde0fee3b2c6f1e3a3afcce360d658e30548d4
  | 7, 0, 0 => 0x318e0def305d49fc303433f12eed0f752ee78f322ecbaac32d941eee2cb6862c2c8d00ac2c4c1d2f2bbfab1329b61909299c4de529709f21287cd49528757d5927ae0f352700e45026bf51e926506deb25a5ecf223fda0ef23a852bf2384beff2250207a21968fae211f47992026f2461fbcb3e71ee656961eae2a841e42ce3f1dd9d72a1dada6c31d81c09c1d333c701c0f6ef31897e66a17f03819173f0cf61669e9671637053e140537971325921212952c77128368b810a19d050ccce0150bf87f310a4ffcf70947403807da7454075ae04806a64df20699d8a4054094e0048802f503c2f10103b90c25029c1985029346610208af0901a6ec4200a2df94
  | 7, 0, 1 => 0x613f2d5f6110692460420a806014e86b600854cc5f9becd55e3eeada5ce70b8e5cc505325c85a75d5b4509f95b31a0b05a9cd76c5a3c999459f1050058b0ea6d581d902157c6e09a57337ec0571a1d5d551d22fe54e18df253f223aa536a08ff5339ee2b5306c3b7510cf6e751059fab4f1941904e44e0ac4db72b3f4d8af69a4d28248b4c03cb4d4c0187084b93a1b34b6984a248f2af6d4819fa9347ea03b5477678e84738bca6468397f746014734449cf582446f9198414280713ff2e15d3e5f53b13e5adcf23d9607563d7cec743d44e9883d2db29a3a1cd766383afbb437b4a01237afe00936e03f2e353e78a834a14ad7331f23bb3272af52319e4e6e
  | 7, 0, 2 => 0x9b9d40a29b878f569b2774c89afd4be89ab1092a99cfcb3d989cd37f975c37cf96046cd295d3a871948ca7689485502c91bc251e8c0b06438b1af36a8af6296989c7eb4788364953882cfe5b882c0f278755927a86c9158383302ebf82f4589382cb428882812752802fc19c7ff79b667e56b9aa7e440c037c4d27a07c1f95857ad4b5fa7a291fd17997f2e7780cd6bb76c489e376bd32a77586a61a750c699874e72f11743808b47429fc0073cbcde872a9ab777186c9bb7119b96070fc3d8170f4e6457044b55a702085616f8c5d176ee5d7756d2e0be46ace54226acd96546a7ce1ec6a064b1b68ce13d56765bf826758bc5466915e9e6533725d64e421e8
  | 7, 0, 3 => 0xca700942c8981af6c8223419c71cdefbc600d7d3c5e35331c58e12d9c54b4c76c540ba0ec44d7729c3f0e113c337acc5c2138336c1b39e59c1768f86c147fcb5c0f073f0bfec5a21bf321a50bce047d9bc31ad2dbbf794dabb76d5f0ba8a4beeba46046eb8218116b7e768c3b7ca80f4b6765d7bb6404da7b624a4b1b5ba08a3b5a572d6b434fa8ab41b8b04b3696604b33eadc5b19dd3f0afb951a6aedc5929aec6ec4dae34dc8cade3a223addc1890acd9f013a9953b69a98daa63a8cd7155a838ba4ea81b55c1a545d996a39cae42a388054da35e4f95a2706deca1ac2df0a19c0d08a164ef5e9f9aead19f11bbfd9df4abf79cf993519c5bf03a9c49dbc9
  | 7, 0, 4 => 0xffe5893efebfb693fe79fa2cfb6104a4fa33ca3efa1d3cdcf61f13e4f3ff6019f3763ff9f2f2172df299fa08f0b2566bf0977ef8f075d2d6ef90a1e8ef409956eedfe56aee344f39ed5bd2c6ecdd997beccc2386ec65a6bfec5e4f83ebeae1ccebc8451aeb33e216e9f34666e98d918ae73b1963e723b5ffe71c5ec3e5a3ed1de2cf28c0e1c6b3fae179b199e0961a68e06d9816dff4148fdfdba0bbded06ff9de150e96dd8d3800dd1275addc698583dc5600dedc3e14c9db28e9d3da6c6393da2df642d9eca111d9b8a152d9b50e98d894a45cd8520230d517009ed1effbaed02b649bcec2db6dce8c5438cd25a550cbdba5becbabbfa8cb1b4107
  | 8, 0, 0 => 0xf4e42e2aee003bd5eb3710c7d59329f2d0381e50ca6fd1eec99b710ac6ea3211c4493fcbb7b9d683b63ff0dbb0950906aa808b548e1c3680863171d5833104b281f069027f20d89b7f19815f758a5a9c5d3ddcaa45d93b2c40974a6c31ccedd91ec6381f1af17b2f1653dc46119515830ce451ad0841d7f6
  | 9, 0, 0 => 0xd8946d08
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0000000000000f000f00000000000f000f00000000000a0a0a0a000000000a0a0a0a000000000f0f0f0f0f0f0f0f00000000000000000f0f0f00000000000f000f00000000000f0f00000f0f00000f0f00000f0f00000c0c08080c0c00000808080800000000
  | 0, 1 => 0xc0c0c0c0c0c00000c0c0c0c0c0c00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0000000000000000000000000f0f0a0a0f0f00000f0f00000f0f00000c0c0c0c0c0c0c0c00000000000000000f0f0f0f000000000f0f0f0f000000000f0f0f0a0f0f0a0a00000000000000000f0f0f000f0f00000f000f0000000000
  | 0, 2 => 0xf0f0f0f0f0f00000f0f00000f0f00000f0f08080f0f080800000000000000000f0f0a0a0f0f00000a0a0a0a000000000f0f00000c0c00000f0f0000000000000f0c0f0c0f0c0f0c0f000f000f000f000f0f0000000000000f0f0000000000000f000f000f000f000f000f000f000f000f0f0f000f0f0f000f000f000f000f00
  | 0, 3 => 0xc0c0f0f0c0c0f0f00000f0f00000f0f0f0f00000f0f000000000000000000000c0c0c080c0c08080c080c08080808080c0c08080c0c080808080808080808080f0f0f0a000000000f0a0f0a000000000c0c0c0c0c0c00000c0c0c0c000000000f0f00000000000000000000000000000c0c08080c0c08080c0c08080c0c0808
  | 0, 4 => 0xf0f0f080f0f08080f000f00000000000f0f0f0f0c0c00000f0f0f0f000000000f0f08080f0f080808080808080808080f0c0f0c000000000f000f00000000000f0f0f0f0f0f000000000000000000000f0f0f08000000000f000f00000000000f0f0f0c0c0c0c0c00000000000000000f080f080f080f080f000f000f000f00
  | 0, 5 => 0xf0f00000f0f00000f0f00000f0f0f0f0f00000000000000000000000000080808080808080808080808080808080f0a0f0a000000000f0a0f0a000000000c0c08080c0c00000f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c00000000000000000f000f000f000f000f000000000000000f0f0808000000000000000000000000
  | 0, 6 => 0x3030303030303030f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f000000000f0f08080f0f08080f0f00000f0f00000f0800000f0800000f0000000f0000000f0000000f0000000f0000000f0000000c0c08080c0c00000c0c08080c0c00000f0f0f0f0c0c0c0c0f0f0f0f0000000008080808080808080000000000000000
  | 0, 7 => 0xf0f0f0f0f0f0f0f0c0c00000c0c000000000000000000000f0f0f0f000000000f0f0000000000000f0f0f0f0c0c00000c0c00000c0c00000c0c0c0c0c0c000000000000000000000f0f0808000000000f0f08080000000000000f0f00000f0f0f0f00000f0f00000a0a0a0a0a0a00000000000000000000
  | 0, 8 => 0xf0f0f0f000000000f000f00000000000c0c0c0c0c0c00000c0c0c000c0c00000f0f08080f0f08080f0f08080f0f08080c0c00000c0c00000c0c00000c0c00000f080f080000000000000000000000000f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0a0a0a0a0a0a0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f
  | 0, 9 => 0xf0a0f0a0f0a00000f000f000f0000000f0f0c0c000000000f0f0000000000000f0a0f0a0f000f000f000f000f000f00000f000f000f000f000f000f000f000f0c0c0c0c0c0c00000c0c00000c0c00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a000000000a0a0000000000000f0a0f0a0f0a0f000f000f000f000f00
  | 0, 10 => 0xf080f08000000000f080f08000000000f0f0f00000000000f0f0f00000000000f0f0a0a000000000f0f00000000000000000f0f0f0f000000000f0f0f0f0000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f000f000f000f000a0a0a0a0a0a0a0a00000000000000000f0a0f0a000000000f000f0000000000
  | 0, 11 => 0xf0f0f0f00000f0f0f0f0f0f0f0f00000f0f00000f0000000f0000000f0f0f000f0f00000f0f0f000f0f00000c0c08080c0c08080c0c00000c0c00000f000f000f0f0f0f0f000f0f0f0f0f0f0a0a0a0a0000000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f000000000000
  | 0, 12 => 0x7000700070007000f000f000f000f0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0000000000000f0f0a0a0f0f000000000000000000000c0c08080c0c000000000000000000000f0f0f000f000f000f000f000f000f000f0f0f0f0c0c0c0c00000000000000000f0f0c0c0f0f0c0c0f0f00000f0f0000
  | 0, 13 => 0xf000f000f0f0f0f0f0000000f0f00000c0c0c0c0c0c00000c0c0c0c0c00000000000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0f0c0f0c0c0c0c0c0f000f000f000f0000000000000000000f0f0f0f0f0f0f0f0f000000000000000f0f0f000f000f000f0f0f000f000f000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | 0, 14 => 0xf080f080f080f0800000000000000000f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0f000f000f0f0f0f0f000f000f0f0f0f0c0c00000c0c00000f0f0f0f0f0f0f0f0f0f0f080f0f0f080f000f000f000f000c0c0c0c000000000c0c0c0c000000000f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0f080f080f080f080f080f080f080f08
  | 0, 15 => 0xc0c08080c0c080800000000000000000f0f0f0f0f0f00000f0f0f0f000000000f0f0f0a0f0f0a0a0f0a0f0a0a0a0a0a0f000f000f0f0f0f0f0000000f0f0f0f00000f0f00000f0f00000f0f0f0f0f0f0f0a0f0a0f000f0000000000000000000a0a0808080808080a0a00000000000003030303030303030303030303030303
  | 1, 0 => 0xf0f00000f0f0f0f000000000f0f0f0f0f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c000000000f0f0f0f000000000f0f0f0f0f000f0000000f000f000f0000000f000f0f0a0a0f0f00000f0f0a0a0f0f00000f0f0f0c0c0c0c0c0f0f0f000000000000000f0000000f000f000f000f000f0000000a0a00000a0a0a0a0a0a0a0a0a0a
  | 1, 1 => 0xc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000f0f00000f0f000f0f0f000f0f0f000f000f00000000000f000f000000000c0c0c0c000000000c0c0000000000000f000f000f000f000f0000000f00000000000000000f000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f00
  | 1, 2 => 0xf0f0f0f00000f0f00000f0f00000f0f0f0a0f0a0f000f000f0a0f0a0f000f000f0c0f000f0c0f000c0c00000c0c00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0000000000000f0f0f0f000000000f0f0f0c0c0c0c0c0f0f0f0c0c0c0c0c00000a0a00000a0a00000a0a00000a0a0f0f0a0a0f0f0a0a0f0f00000f0f0000
  | 1, 3 => 0xf000f0a0f000f0a0f000f0a0f000f0a00000a0a0a0a0a0a00000a0a0a0a0a0a0f000000000000000f000000000000000f030f03030303030f030f03030303030f0f0c00000000000f0f0c00000000000c0c0c0c0c0c0c0c0c000c000c000c0000000f0f0f0f0f0f000000000000000000000f0f00000f0f0000000000000000
  | 1, 4 => 0xa0a0a0a0f0f0f0f000000000f0f0f0f00000f0f00000f0f00000f0f000000000f0f00000f0f0f0f0f0f00000f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c0c0c0c0c0c0c0c000000000000000f000f0f0f0f0f000f000f0f0f0f0f0f000f000f000f000f000f00000000000f080f08080808080f080f0808080808
  | 1, 5 => 0xf0c0f000f0c0f000f000f000f000f000f0f0f000f0f0f0000000000000000000a0a0a0a000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000c0c00000c0c0000000f0f0f0f0f0000000f0f0f0f0f0f0f00000f0000000f0f00000f0000000f0f0000000000000f000000000000000f0f0f00000000000f0f000000000000
  | 1, 6 => 0xf0f0f0f0f0f0f000f000f000f000f0000000c0c0c0c0c0c00000c0c0c0c0c0c000000000f0f00000f0f00000f0f00000c0c0c0c0c0c0c0c0c0c00000c0c00000000000f0000000f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f000000000f0f0f0f
  | 1, 7 => 0xf0000000f0000000f0000000f00000003030000030300000f0f00000f0f00000f0f0000000000000f0f000000000000000f00000f0f0000000f00000f0f000000000f0f0f0f000f000f0f0f0f0f000a000a000a000a000a000a000a000a0f0f0f000f000f000f0f0000000000000f0000000f0f0f0f0f0000000f0f0f0f
  | 1, 8 => 0xf0f0f0f00000f0f0f0f0f0f00000f0f0f0f00000f00000000000000000000000c0c00000c0c00000c0000000c00000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f000f0f0f00000f0f000f0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f00000f0f0f000f0f00000f000f0f0f000f0f0f000f0f0f000f0f
  | 1, 9 => 0xf000f000f00000000000000000000000c0c0c0c00000000000000000000000008080808080808080f0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f000f000f0000000f0f00000f0f00000f0000000f000f0f00000f0f0f0f00000000000000000f000f000f0000000f000f000f0000000f0f0f0f0f0f0f0f00000f0f00000f0f
  | 1, 10 => 0xc0c0c0c0c0c0c0c000000000c0c0c0c00000f0f000000000f0f0f0f000000000f0c00000f0c00000f0000000f0000000f000f000f0f0f0f000000000f0f0f0f0f0f0f0f0f000f000f0f0f0f0f000f000f0f0000000000000f0f0f0f0f0f0f0f0f0f0808080808080f0f0808080808080c0c0c0c000000000c000c0000000000
  | 1, 11 => 0xc0c00000c0c00000c0c00000c0c0f0f0f0f0f0f00000f0f0f0f0f0000000f0f0f0f0f0f00000f000f000f0000000f000f0f0f000f0f00000f0f00000f0f0f0c0f000c0c00000f0c0f000c0c00000f0f0f0f0f000f0000000000000000000f0f0f000f0f0f000f0f00000f0f00000f000f0f00000f0f0f000f0f00000f0f
  | 1, 12 => 0xf0f0f0f000000000f0f0f0f0f0f0f0f0f0f0c000f0f0c000f0f0c000f0f0c000c0c0000000000000c0c0000000000000c000c000c000c000c000c000c000c00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x30201004
  | 4, 0, 0 => 0x30a08011c5031b08010750302011a0e5030c1905075030a0801185170a100b0e50d02010b0e50d160105075030215010750d1413110e50d0c12110b5030a10010050302010f0e50d0c01050b50a09080107503060105045
  | 4, 0, 1 => 0x32610012d50306012c115030a01112b50a2a01290e503280105075030a270107503262501115031424110e5230201070e5032216010750a2102010e5030a01201f50d0c1e05075030a08011d5
  | 5, 0, 0 => 0x30d0c12110760d1e1211072d6002312110b0e5000d01050e375000111070e365030a351e110b6030a0120340b6030a011133326310d0113110e6030a01111f30600030a200b2f5030a1601110b6030a011e110060a2e01110b0e60a0d0c1e11076031e120507046
  | 5, 0, 1 => 0x30a451133446030a014311076030a0801072d60301190507046030a424101116002311070e405000a0111323f5030a2501113e6230a01113b386003d1e11072d5033c0105070e6002312113b0e5033a011105076000d01050b045000a11070e395230a01110b386
  | 5, 0, 2 => 0x23121107385030a10010f0e60302011e0704603170a10070e6000a4511443f50d101e12070e600030a01324c50d01050b0e2f6170a1e110b0e6030d0201070e6030d01054b0e6030a06014a116030a0614110e6003d1e1107495230a01481107603470111460e6
  | 5, 0, 3 => 0x230a015211076030a1413110e600030a45444c5230a01110b516030a10150107603011250110760d0124110b0e6030a011e200b600030a11322f5030a280111076030a014f11076003d101e070e50d1e1205070e60d011e0507046034e01050b0e60a0d014d110b6
  | 5, 0, 4 => 0xa0d10010b0e6001211070e5950d1e121107046170d01050b0e6005811070e535030a10013e2d6030a0601050e6030d0157110760d5601110b0e60003550105075230a01113b516030a160105076030d14110b0e6000311070e5450001050b0e5350d1e121107516
  | 5, 0, 5 => 0x34701110f0e6001e11070e5f5030a0812070e6030a08010704603310124110e6000d0601110e5030a060111516230a5e11070e6035d12050704600030a015c4c5003d1e1107045033d015b070e60d0112110b5a6000d0801070e5030a02010b0e60301125711076
  | 5, 0, 6 => 0x30a10011a0e60a0d62010b0e6610d01050b0e60a0d0c01110b6030a4201290e6030112050b046030a0601110e6030a0111323f60d0601110b0e6030d3a0111076030a061e110e6030a6014110e6030a06011104600030a115c2f50d02011e070e60023121107515
  | 5, 0, 7 => 0xd0114110b0e60d4e01110b0e60d2a0112110e60a215601110e6030a6c02010e60a6401116b076000d01050b5a56a0a6901070e6030a08680107600030a010b67503660201070e6650a2a01110e6030a640111636000d050b0e2f5030d450105076030a011e11326
  | 5, 0, 8 => 0x34e0105070e6030a087101076030a0170334460a0d1601110760a0d0801070e6030a01200b2f6230a1001070e60d6001050b0e6030a016f070e6030a6401110b603011905075a6030a550105076030a5e116e0e6003d11070e6d5000d5811075a5030a066801116
  | 5, 0, 9 => 0xd0112110b516030a067601116033d0175070e6030a0111742d6170d1e05070e66a0a4201110e6030d0601110e6030a73160107603261001070e603020107720e60326011e112d60d0112050b0e6030a1601114460d011e05075a600033a0105075030a01116b326
  | 5, 0, 10 => 0x30a017c070e60d0119050b0e6000d11070e7b50d0112110b0460a011e7a110760a0d01050b5a6002312070e4c5030a060111796030a0c1911076030a1025010760d1e1211075a6003d1e110e785030a015733076000a01200b3f50a011e7711076030a017711446
  | 5, 0, 11 => 0x30a8201110e6030a010781806030a01111f2d6030a5e110f0e60a1601116b076030a1601117f6037e0201070e6000d14110b0e5030d0c01050760d01050b0e5360d011e05072d623470111070e6030a0120770b60d1e12110b0e6030a7d08010760d421e12110e6
  | 6, 0, 0 => 0xa0111442d3f6000a110b0e2f3f6030a450111073f7030a4501121107700036612110b0e6037e0a1001070e700030a0e784c2f600030a14110b0e600030a86050e2f6030a011e05072d70001110704853f600030a0507512f6030a0184070e2f700030a8311072f6000301120507046030a1e12110b0e7
  | 6, 0, 1 => 0x30107514c856000a0d01110b5a6030a5e1211070e7033d0111078b0e700030a8a070e2f6000175070e853f600030a015711076030a0111070e897030a45011e11077030a0111070440700880a6b070e2f6000305070e2f856030a870111070e700030a7011072f600030a01055178600030a830111786
  | 6, 0, 2 => 0x8e0111070e536030a011e110f0e703170a1e11070e700030a11070e8d6030a060111070e70000030a01115c5033d011107720e700030a018a0e78600030a3501110b6000a01070e8c3f600030a10070e2f600880a016b0e786030a01110f0e3f700030a0507042f6230a011133070e7030a5811070e7b7
  | 6, 0, 3 => 0x3310a0113110e7030a01110b2d2f700030107044c856000a0175070e3f6030a011911075a7030a925601110e7000311072f91856030a0111070e597033d0111070e85700036611070e40688030a01110f0e7030a90011211077030d0105070e2f70d011e1211070e7000a118f0e2f3f600030a10010e786
  | 6, 0, 4 => 0xa0d6001110b0e700000d01050b0e5003d011e11070e6230a0111070e5970347011107720e700030a8301110b6030a01110f0e4c700030a01442d4c6030a019511070e794030a0175070e7030a0d014d1107700030a0b0e4c2f600031107512f856030a3d011107047030a019311070e7000a01072d4c3f6
  | 6, 0, 5 => 0x301050b0e856030a08011e070e700030a0170110b6030a0119110b0e7030a0105070e987030a1e1211072d700030a01050e37600940a1e110e78603470111070e857030a420119110e703970a0111070e700030111517885603310d01110b0e7000a019611073f6030a0111075a53700030a640111076
  | 6, 0, 6 => 0x3230a011107517000301119a0e856030a4e0111070e7030a0111070e997030a01110b0e53700030a11442d2f600030a10010b0e600030a01050b046030a060112110e7000a11072d2f3f6033d0111070e5f700000d5811070e5030a15011e11077030a0111070e5f700031107042f856030a01110b302f7
  | 6, 0, 7 => 0x23011211070e6000301110b51856030a5e1107440e7030a01110b0e6d700230a01070e4c600030a450105076030a011e113e2d700030a070e8c2f600030105070e5360a0d011e11075a7030a011107409e7030a4201119d0e700030a019c050e600030a3a0111076000375070e2f856030a9b0111070e7
  | 6, 0, 8 => 0x30aa1070e2f6030a830111073f70a0d011e110b0e700030a75070e2f603170d0105070e7030a10011e07517000301110e3785600030a01a005076030a4501116b077030a0d017011077000301521107856030d560111070e7030a600105070e70a0d0112110b0e700030a010e788c6030a019f11072f7
  | 6, 0, 9 => 0xd011e05070e600030a11a40e2f6030a01116b0f0e700033d01110e786000301110b04856030a011211a30e700030a070ea22f603660a01110b517030a83011e11077030a0d1001070e7030a4101121107765030a4201110e700030a072d4c2f6030a1001073e0e7030a0112050751700033d11070e2f6
  | 6, 0, 10 => 0x3310a6001110e700030a010e78a26030a10011e07047030a011911072d7030a01050b0e2f70003011107a7856008e0d11070e2f6030d011211075a700030a90010507603660a015211077000a01110b2d3f600030a11070ea66030aa51e11070e700030a9611072f600230a11070e2f6030a01127011077
  | 6, 0, 11 => 0x345011107856030a0111072d537030a011e0507047030a01119a0e2f7030a5e11070e8d7030a01aa110b0e7030a01a911070e7030a100112070e700034711070e2f6000301750b0e85600030a018a072d6170a0d1e11070e7030aa80111070e7030a101e12070e7030a011e7011077030a01128a070e7
  | 6, 0, 12 => 0x35e11070e85600b001110b0e856030a011eaf070e7030a01110b2f917000aae01110b0e6000a011107ad3f6030a0111ac0e2f700030a84070e2f6000a01110b303f6030d0112110b0e700034701110e786030a1e1205070e7030a5811070e2f7030d420112110e700030a010b0e8c6030a0111070eab7
  | 6, 0, 13 => 0x390011107856030a601e11070e7030a015211072f700940a1e11072d6000a01050e783f600030a010b2d4c6030112110507047030a0111072d6d70a0d0119110b0e7030a01110b512f7034701a911070e700030a01750b0e6030a0124110b0e700030ab1330e786008e0d0111075a6000a05070e2f3f6
  | 6, 0, 14 => 0x30a0112110eb67030a0d6201070e7030a1e121107517030a0d0c01110770a0d01110b0e537030a0111070eb5700030a11b40e2f6030a0111070eb370001070e4c853f603660a5e11070e70a0d011e11072d700030a0196110b600230a01110b0e6030a011e111a0e7030a01111f0b0e7030ab21211070e7
  | 6, 0, 15 => 0x30d01050e786000a1107512f3f600030a110b2d2f6030ab90111070e7000366121107516000a0d01050b0e600230a01113b0e6030a0111442d3f700030a010b304c6030a0111b8070e7000a0107044c3f6030a01110b042f7000a11072f913f600030d05070e2f6000d1e1211070e6b7230a0111070e7
  | 6, 1, 0 => 0x30a62011e070e700030111070ebb600030a0170330760011070e2f853f6030a1e121107047000a011151783f6030a0d01110b5a700003d1e11070e5030a620112070e7030a5d0105072d7030a100119070e7030a5601110b0e7030a011e11442d70a0dae0111070e7000301074cba856030a0105072d2f7
  | 6, 1, 1 => 0x30a0801070e603c1470111070e700030a110b302f600030d0105075a6030a100107440e7000a1107042f3f600030ac0070ebf60001110e78853f6030a01110b0ebe700030a017005076030d011211072d7030a011905070e7030a8301116b077030a01110b0ebd7030a018a07440e7030a0105070ebc7
  | 6, 1, 2 => 0x30a050e782f6030a0111070ec4700030a07514c2f600033d0111072d6030a0111070ec37030a011e75070e7000a0d01110b516030a0105070e537033d011211070e700030a074c2f916030ac20119110e700030a160111076000a011104783f6030a0175070e3f70d011211070b0e7030a5e11070e2f7
  | 6, 1, 3 => 0xa0d10011e070e70003070e4c2f856030a011e9611077230a011e11070e700030a0151784c6030a0152110785700940a101e070e6000d01110b0e85600030a01072da26030a5e1107c50e70a0db101110b0e7230a0111070e3f7030a01110b5185700030a0601110e6000a0d01110e376030a1001070e6d7
  | 6, 1, 4 => 0x1110b0e853f600030a07044c2f60003010e784c856030a45011133077033c0a0111070e7000a01110e373f6030a02011e070e700030a9f11072f600030105075185688230a0111070e7030a01c611070e70347011211070e7000a0d01110b046030a0105070e6d70000231211070e5030a01191107517
  | 6, 1, 5 => 0xa01110b043f60003018a070e85600030ac9070e2f600030a0104784c600c80a11070e986230a0111070e4c700033d011107496030a45011105077030a011107515370088016b070e85600030a11782f916030a620119070e70a0d011e05070e70003017011078560003c711070ebd600230a011107386
  | 6, 1, 6 => 0x1118f0e853f60003110e782f856030aca0111070e70000030a01200b500030a050b0e2f600030a018a07046000a0105072d3f603170a01110b0e700031001070e856030a0111330f0e700030a1151782f6030a01191107047030a0601110b0e7030a01110b0e40700030a017711076030a4201110e407
  | 6, 1, 7 => 0x30a5e11070e85700030a010e374c6000a01118f043f603660a1001070e700030a1104782f600030a119a0e2f600030a450111446030a011211b40e700030a11070ecb6030a0111076d807030a01116b442d7000a450111073f600030a017a11076030a5e1107720e7030a011107516d7030a01110704537
  | 6, 1, 8 => 0x30a0105072f917000a01110f0e3f6033d011107440e700030a110b2f9160a0d01110b0e2f700030d0105072d6030a011229070e7000a011107cd3f6cc0a0d01110b0e7030a0111070e7b700941e11070e85600030a11ac0e2f60003010b0e4c856030d011205070e70a0d011e1107517030a0d01114b0e7
  | 6, 1, 9 => 0x30a2a0112110e7030a01d211070e7030a010507512f7030a011e110b2d700030a110b512f6030ad101121107700170a1e11070e6000d0105070b0e600940a1e11070460326011e11070e7030a900111078570347011107d00e700030a010b044c6230a0111cf070e7030a011107046d7030d010507ce0e7
  | 6, 1, 10 => 0x30a1001070b0e70003d305070e2f600030a4501074c60347011107440e70003110b0e2f856030a017011072f7000111072d853f600030175075185600030a110e372f60a0d1e1211070e7030a0114110b0e7000a0111070e59600030a5211072f60a0d011e1107047030a4e01110b0e7030a0186050e2f7
  | 6, 1, 11 => 0x30a0111070ebb7000301070e8c856030a5d010507047000a3d1e11070e6030a560133070e700310d01110b0e6030a011107740e7030a1001070e2f7230a01116b070e7030a25011e11077030a011e110b307030a010507042f7030a0111072d40700030a110b042f6030a01d411070e7030d01121107517
  | 6, 1, 12 => 0x30a4511072f6030a1eaa11070e7030d0112110704700030111d70e856030a0d0105075a700661211070e3f60003171211070e6030a0111070ed67030a01d5110b0e7030a560105070e700030a010f0e4c600030a05072d2f6030a0111070e8d7030a5d1205070e7030a6001050b0e7030ab13307440e7
  | 6, 1, 13 => 0x3230a01113b0e7030aa501110b0e7000301070ea285603470111070ebb7030a3d0111072d700030a550111076030d1e1211070e7000301072d4c85600230a011107516030a83011133077030a0105070ebd7030a01d805070e7030d011905070e700030a9001074c6000a01110b0e53603230a01110b0e7
  | 6, 1, 14 => 0x30a9011072f60356011107720e7000d015811070e6030a10011e0b0e7030a01dc11070e700030a5e110e78600030a010704a26030a01db05070e7170a0d01110b0e700da0a01110b0e6030d010507440e7030ad91107440e7030d0105070e537030a01110b0e98700033d01110704600030a110f0e2f6
  | 6, 1, 15 => 0x30a100107720e7030a3d011107497000a010e784c3f60003b133070e856030a2e0111070e7030a5ea911070e70000030a0111325030a01111f070e700030111070e5f600030a900111786030a018a07720e7000a830111073f6000a070e4c2f3f600036612070e4c6000311072d2f856030a0112050b0e7
  | 6, 2, 0 => 0x30a5d1211070e7030a01070e6d817030a601e110b0e7030a1001070e85700030a074cba2f60aae0111070b0e700030a4501110b600030a017011446000105070e853f60366470111070e7000a017011073f600030a0201070e6030a0112119a0e7030a105e1e070e703dd0a0111070e7030a018a070e857
  | 6, 2, 1 => 0x30a015011076030a0d01110b0470003231211070e6000d0112110b0e600030111b40e856000a110e782f3f6030a0112110b51703170a0105070e7000a0d010b0e4c6030a01a1070e2f7030a42011211517030a0175070e2f7030a0105070e407000a1001070e3f6000a010507043f600940a11070e6d6
  | 6, 2, 2 => 0xda0a011e11070e76a0a011211070e700030a0120110b600030d0105070460001110751853f60000030a4511445030a69019d070e7030a019611072f703230a011107387030a011133442d7030a0111a40e2f7030d121107440e700030a8301074c60a0d0113110b0e7030a01125211077030a01d811070e7
  | 6, 2, 3 => 0x30a421e12110e7030a0111075140700030a05072f916030a011e110b04703de0a5e11070e7000a0d110b0e2f6030a0d450111077030a01110e40b67030a01db11070e7030a10011e072d703470111070e2f7610a0d01110b0e700030a11070e7b6030a0112110b047
  | 7, 0, 0 => 0xab10111070e3f78e030a0111070e2f800d30a0111070e3f700030a011e110b0e7030ab10111070e85800000a011107513f60000030a01110b2d603660a011133070e800030a0111050704700030a0112110b0e700030a0107440e4c7030ab1011107720e800030a420112110e700030a011107518570000030d0105070e6030a0111070b0e2f8
  | 7, 0, 1 => 0x30a01050e786030a011133070e2f80000030a0107514c6030a011e11073e0e8030a0d011211070e80000030a05070e2f600660a0111070e3f70003170a0111070e70094030a01110704700030a015e11070e700030a0111070e4070000030a01110b30600000a011107043f600030a1107440e2f70094030111070e85700000111070e853f6
  | 7, 0, 2 => 0x30a11072f916030a011107720e2f80003017511070e85700030a3d0111070e7030a011211070e3f8000a0d0111070b0e700000301070e4c85600030a01116b0e787030a011105070e2f8030a69011211070e8030a0d011107ce0e8030a0d011e11070e800030a1107e00e2f700030a0d0111072d700030a11070e2fdf700030a116b070e2f7
  | 7, 0, 3 => 0x30a011151786000a0111070e2f3f7000366011211070e70003d30a11070e2f70000030a01c9070e60003660a01070e4c7000a0111070b0e3f788030a011211070e800030a011e11072d70000030a1107512f6030a0111070e2f858030a011e1211070e8030a01121107e10e80000030a0107044c600030a0111072d3f700030a011211072d7
  | 7, 0, 4 => 0x30a5811070e6030a0d011911070e80003660a11070e2f70000030a0111047860003a50111070e8570000030a01119a0e600b0030111070e8570000030a1107042f600000301110e7885600030aae0111070e700030ab101110e7870000030a01050b0e6030a011211070e4c800030a470111070e700000311070e2f85600030ab111070e2f7
  | 7, 0, 5 => 0x30a01110e3760000030a015211076030a011e1911070e80003d30a01110b0e700030aa50111070e70000030a01110b516c8030a0111070e2f8030a01121911070e8030a0d011107440e800030a01070e4c2f7030a0d0111070e538030a011133070e8580003230a0111070e700030a01070b0e4c7030a01113307720e800030ac011070e2f7
  | 7, 0, 6 => 0x88030a011107440e894030a011107720e8030a0112119d070e800030a011205070e7030a011e1107440e80000030a01110b046000a011107720e3f700030a10011e070e700030a11070b0e2f7000003d30105070e6030a011107440e3f8030a01121107440e800000301110b0e85600030ab101110b0e700030a0111070e98700030a0d0105070e7
  | 7, 0, 7 => 0x30a0d0111075170000030a450111076030a011e11070e6d800030ae20111070e7030a011107440e4c800030a01116b072d7030a01121107e00e8008e030a11070e2f7030a0112116b070e894030a0111070e85800030a01110e782f700030a011e05070e700030a11070e2fbd70003660a01110b0e70000030a0105072d6000a0111070e853f7
  | 7, 0, 8 => 0x3011211070e85700030a1133070e2f7030ab1011211070e800030a01070e4c85700030a011e110751700030a0d01110704700030a0112110751700030a0107720e4c700030ab20111070e70000030a01110f0e60000030a5e11070e600030d0111070e85765030a011211070e8030a0db10111070e800940a011e11070e700030a600111070e7
  | 7, 0, 9 => 0x30a011e110704700030a0111050e78700030a1107720e2f70088030111070e85700030a011107043f700030a0112110704700030a0111330e7870003011e11070e85700030a1105070e2f7030ab1011e11070e800000a01070e4c3f60000030111072d85600030a01110b0e2f703d30a011e11070e80000030a90011107600030111070e853f7
  | 7, 0, 10 => 0x3cc0a0d0111070e800000a01110e783f6030a0d0111070b0e8030a01116b07440e803c70a0111070e2f80094030a11070e2f78803660a0111070e800000a11070e2f3f6000003661211070e600030a010507440e703660a011e11070e800030111070e4c85700030a11070e2f8570000030a01074cba600030a1e1211070e703660a0111070e3f8
  | 7, 0, 11 => 0x88030a0111070e2f8030ab1011107440e80000030a83011107600030a01110b0e85700c8030a11070e2f70000030a070e4c2f6030a011e11070e2f800030a0111072d2f700000a0d01110b0e6030a011e11070b0e8030a0111070e2f3f8030a011211070e2f8030a011211070b0e80094030a01110e78703660a0111070e4c8030a0d0111070e2f8
  | 7, 0, 12 => 0x30a010507046000301116b070e8570000030a018a070e600030a121107440e7030a0111070e4c2f80000880a016b070e60000030105070e8560000030a01701107600030ab10105070e700030a011911070e700000a01110b0e3f60000030a010e784c60000030a0186050e600030ab10133070e70003011107440e8570000030a010507516
  | 7, 0, 13 => 0x30a0111070e6d703170a0d0111070e80003da0a0111070e7030a01121105070e803660a01116b070e800030a011133072d7030a10011e11070e800030ad90111070e7030a01121133070e800000a01118f0e3f600030a01116b070470000030a110e782f6000ab20111070e3f70003011107e00e85700030a0111070e5370000030a1001070e6
  | 7, 0, 14 => 0x30a011e11070e858030a011107440e2f888030a011107720e8030a0111070e853f8030a011e1107720e8000a0d011e11070e70003b10111070e857030a011211070e40800030a0113110b0e7030a011107720e3f8000a0d0111070e3f70000940a1e11070e60000030a010b0e4c600030a011105072d70000030111075185600030a11070e2f987
  | 7, 0, 15 => 0x30175070e85600030a5d0105070e70094030a0111072d7030a011107720e4c800030a0105070e2f70000030a0111442d6000a011e11070e3f794030a011211070e80000030a110b0e2f600000a0111072d3f688030a0111070e85800030a0105070b0e70000030111070485600e30a0111070e3f7000a011211070e3f70003660a011107517
  | 7, 1, 0 => 0x33d0111070e6030a01113307440e80003c70a11070e2f70000030a01a1070e600030a011107512f70000030a0175070e600030a0112070e4c700030a0111072f9170003310a01110b0e700030d011211070e700030a0d01070e4c70000030a01070e8c6030a011107e00e2f8030a0111070e4c858030a01116b070e2f800030a01aa11070e7
  | 7, 1, 1 => 0x30a011107042f700030a0d01110e78700008e0d0111070e6037e0a011e11070e80000030a0196110760000230a0111070e60000030a0111a40e600030111070e2f857030a01110507440e80000030a01070ea2600030a0d11070e2f700030111070b0e85700030a011e070e4c703d30a0111070e2f8030ab10111070b0e80000030a01072d4c6
  | 7, 1, 2 => 0x30a01116b07720e800030a0d0111075a70088030a11070e2f7030a01c011070e2f8000a011107440e3f700030a11070e2fbf700030a01110e783f700030a0112110e78700030a560111070e700030a015811070e700030a1e11070e2f70000030a11072d2f600030a6001110b0e7000003470111070e600030a11070e2f3f700030a1211070e2f7
  | 7, 1, 3 => 0x30a011133070470003011105070e8570000030a0111b40e600030a01110e784c700030a0d01110b0e70003011133070e85700030a11070e4c2f7030a01116b070e8580088030a01110e78700000a0105070e3f600030a0111070ebd794030a011107440e800030a5d0111070e700030a011e110e7870000030ab133070e6
  | 8, 0, 0 => 0x88030a0111070e7030a011e11070e700030a0111072d6030a0111070e3f7030a011211070e7030a0d0111070e700030a01110b0e600030a01110e78600030a11070e2f600030a01070e4c694030a0111070e7000a0111070e3f6030a0111070e857030a011107720e7030a011105070e7030a011133070e7
  | 8, 0, 1 => 0x8e030a0111070e7030a0111070e2f7030a0111070b0e703660a0111070e700030a01110704600030111070e856030ab10111070e703d30a0111070e700030a011107516030a011107e00e7030a01116b070e700030a0105070e6030a011107440e7030a0111070e4c7
  | 9, 0, 0 => 0x30a0111070e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38003cfe1e1f300038003cffe0000000000000001fe0000007000019999000003fffffe000000000000000001fe00000003fc01fe00ff0000000001818100
  | 0, 1 => 0x3800001e1e1f3000073332d9999ca0003fc0000000000000073fc01fe00ff00038003ce0000000003fc0001ffff00000073ff2c000000000003fc0001fe00
  | 0, 2 => 0x3fffc01fe00ff000003ff0c000000000073fc019999000000000001fe0000000383c3fe01fefc0000000001fe0000000003c3f001fefc000003fff001fefc
  | 0, 3 => 0x3fc03fe01ff00000003fc00000000000000030d81e1c2000000030d8181c2000070000199ff000003800001e1e1000000000000000000000000030de181f3
  | 0, 4 => 0x3ff0c01fe000003fc0001ffff00000003ff0d8181c2000380000001fe000003fffc00000000000000000001fe0000038003ce000000000003c3fc01fefc
  | 0, 5 => 0x3fc03fe01ff000000000000000000000000030d8181c2000070000199ff000000000001ffffff00038003ce000000000003c3f00000000000000000000000
  | 0, 6 => 0x7ffc31ffffff000003ffffffff00000003ff0dfe00ff000003c0000000fc000003c0000000fc0000000001e181f30003fc03cfffff00000000030c000000
  | 0, 7 => 0x1ffffff00000000000000000003fc0001fe00000003fc0001e000f300038000000000000000000001ff81000003fc03fffe00ff0000733000000000
  | 0, 8 => 0x3fc000001fe000003800001e1e0f3000003ff0dff81ff0000000001e000f3000000000000000000038003cfffe1f3000073332dfe00000003fffffe01ffff
  | 0, 9 => 0x73f00001fefc0003800001fe0000000073c3f001fefc0003fc3c0ffe01030003800001e000f3000073f3fd99fffe0000700001980000000073f3f001fefc
  | 0, 10 => 0x181ff000000000001fffe000000700001fe00000003fffc0001ffff000003ffffffffff000073f3fc01fefc000073332c000000000070000001fe00
  | 0, 11 => 0x3fffe01ffff000003fc000000fc000003fc01fffeff000000030de000f3000003fffe01ffff000070000000000000000003ffffffff000003fc01fe0000
  | 0, 12 => 0x3fc3c03fe01030003fffc01ffffff0003fffffffe0000000073fc000000000000000000000000000003c3f001fefc0003fc03ce000000000383ffcffe00ff
  | 0, 13 => 0x3fffe0000ff0003800001e1e1f00003fc03ffffffff00038003cfe1fff3000003c3f00000000003fffffe000000000003c3f1fffefc000073ff2dff99ff
  | 0, 14 => 0x3c3fc000000000073332dff99ca000003fffe01feff0000000001ffffff000003fffc01fefc0003800001e1e100000073ff2d9999ca000003c3fd81fffe
  | 0, 15 => 0x30c0000000003fffc01ffff00000073ff2d99ffca000003fffe0000ff0003fc03fe01ffff000073c3f0000000000000030d98000000007ffc301e1e0c
  | 1, 0 => 0x3fffe0000ff00038003cfe1fff3000003fffe0000ff00000003f001fe00000073fc01ff99ff00038003cffffe0000000003f001fefc000070032d9999ca
  | 1, 1 => 0x38003cfffffff0003ffffffffff000003fc03ffffff030003fc0001fe01000003800001e00000000003c3f00000fc0000003c0fffffff0003fffffe01fefc
  | 1, 2 => 0x3fc03fe01ff00000073c3f199fffc000003c3f1e000f30003fffffffe00ff0000000001ffff0000038003cffffff3000070032c019900000073ff2dfe00ff
  | 1, 3 => 0x73c3fc01fffc000073332c0199ca000000000000000000007ffc301ffe0c0000000001ffe00000038003ce01e0f00003fffffe0000000003fc03fe000000
  | 1, 4 => 0x73fffe0000ff0003fc03fe01ff00000003fffffe00ff00038003cfe1e10000038003cfe000000003fffffffe01ff000003c3f001fe00000000030d81ffc2
  | 1, 5 => 0x3c3f001fefc000003fff00000000000700001ffffff00038003ce01e1000003fffffe0001ff000003c001fe00fc00000000000000000000000001fe0000
  | 1, 6 => 0x3fffff001fefc00038003ce01e1f3000003fc01fe00ff00038003cfe000f30003fc000fffffff000003fc01ffffff000003fff1fffeff0003fffffe0000ff
  | 1, 7 => 0x3f001fe0000007c003001ff000003fc000001ff000003fc03fe000100000003fffffe01ff000070300d980102000003c3f1fe0000000003fffe0000ff
  | 1, 8 => 0x3fc03ffffff00000003c00000000000000000000000f00003ffffffffffff0003fc3ffe01ff0300038003cfe1e1f30003fffc01fffeff0003ffc3fe01fffc
  | 1, 9 => 0x3c0000000000003800000000000000000030dffffff0003ffc3f001fefc0003fc03fe01fe00000003fffe000000000003c00001fefc0003fffffe01ff00
  | 1, 10 => 0x38003ce0000f30003fc0001ffff00000003c0000000fc000003fffe0000ff0003ffc3f1fffffc0000000001ffffff000000030dff81c2000380000001e000
  | 1, 11 => 0x38003ce01e1000003fffc01fffffc0003fffc0001fefc0003ffc3fe01ff000000000001e1fef30003ffc3f0000000000003fff1fe00ff0003fc03fe01ff00
  | 1, 12 => 0x3fc0001ffffff000003ffc1ffe0ff0000000001e0000000000003c001e0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39157cfe1e1f30003dbffcfffebff00012682b0abfe5c0000f222299999480003ffffff5555a300036eaab1fffe5c00024bfd47feaaff000291574fc181e3
  | 0, 1 => 0x39157cfe1e1f30000f3332d9999ca0003feaab95555000002fbff6fffbbff00039157cf4141a30003feaab9ffff5c0003ffffff5555a300036ffff7fffeff
  | 0, 2 => 0x3ffffffffffff0002dbff4f5501a30002fbff6fdd99eb00024bfd47feaaff0003b7d7ffebffff00024aa801feaa5c000127c3f0abfefc00036ffff7fffeff
  | 0, 3 => 0x3b557ff4155a300024bfd475400a300039157cfe1e1f3000291574fc181e30003feaab9ffff5c00039157cfe1e1f300024aa801540000000291574fe1a1f3
  | 0, 4 => 0x3ffffffffffff0003ffffffffffff0002dbff4fd581e30003b682b9ebff5c0003ffffff5555a30003feaab9ffff5c0003ffffff5555a30001b7d3fdabfffe
  | 0, 5 => 0x1b402b801550000036eaab1555400000091130d8181c20001f6a2b9bbff5c000291574febabff0003dbffcf5541a3000127c3f0abfefc0002daaa09550100
  | 0, 6 => 0x6ea830bebe5c0000015546aaaaff0002dbff4fffabff000003d145aaaafe000003c140aaaafc000291574fe1a1f30003ffffffffffff000091130d010182
  | 0, 7 => 0xaaaa5c00020155474000a30003feaab9ffff5c0003fffffff5f5f300039157cf4141a30002daaa09ffab5c0001b402b8abff5c0000f3332d111182
  | 0, 8 => 0x3feaab9ffff5c00039157cfe1e1f30002dbff4fffabff0002015547e0a0f30001b682b90155000003dbffcfffebff0002fbbb2dffbbde0001b557fe0155a3
  | 0, 9 => 0x1f7f3fdbbfffe0003daaa89ffeb5c0001f7e3f9bbfffc0002d83c0f54010300039157cfe1e1f30001f7f3fdbbfffe0000f222299999480001f7f3fdbbfffe
  | 0, 10 => 0x1b682b9abff5c00036eaab1fffe5c0002faaa29ffbb5c0001b557fe0155a30000015546aaaaff0001f7f3fdbbfffe0000f3332d1111820001f6a2b9bbff5c
  | 0, 11 => 0x155460000a300024bfd47feaaff00036ffff7fffeff000291574fe1a1f3000127d7f6abfeff0000f222291111000000000000aaaa5c00024bfd47feaaff
  | 0, 12 => 0x2482c025400010003ffffffffffff0003ffffffffffff0002fbff6f5511a3000291574f4101a300036febf1fffefc0003ffffff5555a30003dbffcfffebff
  | 0, 13 => 0x127d7f6abfeff00039157cfe1e1f30001b402b8abff5c0003ffffffffffff000127c3f00154a00003ffffffffffff00036febf1fffefc0002fbff6fffbbff
  | 0, 14 => 0x1b7d3fd0155a20002fbbb2dffbbde000127d7f6abfeff0002015547eaaaff0003ffffffffffff0003900289e1e1500002fbff6fdd99eb0001b7d3fdabfffe
  | 0, 15 => 0x291574f4101a30003ffffffffffff0003ffffffffffff000127d7f6abfeff0001b402b80155000001f7e3f91155a00000d3330d9989ca00006ea8301e1e0c
  | 1, 0 => 0x24bfd475400a30003b7d7ffebffff00000155460000a300012682b0abfe5c0002fbff6fffbbff0003ffffffffffff00012402b0abfe5c0000b00228899948
  | 1, 1 => 0x39157cfebebff0003ffffffffffff0001b402b80155000002d828095401000003900289e1e150000127c3f0abfefc0000001406aaaa5f0003ffffffffffff
  | 1, 2 => 0x3feaab95555000001f7e3f9bbfffc000327d7f7e1f4f30003ffffffffffff00024aa801feaa5c0003ffffffffffff0000b002280111000002fbff6fffbbff
  | 1, 3 => 0x1b7c3f8abfffc0000b1132c0111820000028000aaaa5c00016eaab0bffe5c00034aaa81ffea5c00039157cfe1e1f30001b557fe0155a30001b402b8015500
  | 1, 4 => 0xf3776f1111a30001b402b801550000024bfd47feaaff00039157cfe1e1f300039157cfe1e1f30002d97d4f5401a3000127c3f0abfefc0001b793bdabffde
  | 1, 5 => 0x327d7f7ebfeff00036ffff75554a30000f22229bbbb5c00039157cf4141a3000091554e0001a300024be941feaafc00024aa801feaa5c00036eaab1fffe5c
  | 1, 6 => 0x3ffffffffffff00019157ce0141a30000015546aaaaff00039157cfe1e1f30000900008aaab5c00024bfd47feaaff00036ffff7fffeff0003ffffff5555a3
  | 1, 7 => 0x12402b001540000002400300014000001b402b8015500000090000800010000000155460000a30000d0300d10010200036febf1fffefc000003d546aaaaff
  | 1, 8 => 0x3feaab9ffff5c00024be9415400a00002015547e0a0f30001b557feabffff0001b416be0155030003dbffcff5e1f30003ffffffffffff0001b7c3f8abfffc
  | 1, 9 => 0x127c3f00154a00003900289414100000091130dababde0003ffebf9fffffc0001b402b801550000024bfd475400a3000127c3f0abfefc0003ffffff5555a3
  | 1, 10 => 0x39157cf4141a30001b402b8abff5c000203d547eaaaff000127d7f60154a30003ffebf9fffffc00024aa801feaa5c0002dbbb0dffabde0003900289e1e150
  | 1, 11 => 0x19002880141000003ffffffffffff0003ffffffffffff0001b7c3f80155a0000327d7f7ebfeff0003ffebf95555a000036ffff7fffeff0001b682b8abff5c
  | 1, 12 => 0x3feaab9ffff5c00034bffc7ffeaff0002000001e0a05000010143c0a1e0f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 228 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wd_0 : ∀ i, 0 ≤ i → i < 128 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 128 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wd_128 : ∀ i, 128 ≤ i → i < 228 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 100 128 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 228 → wireDOK i = true := (range_split wd_0 wd_128)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 228 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) hi
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 228 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 3 => 12
  | 4 => 154
  | 5 => 1151
  | 6 => 3183
  | 7 => 1206
  | 8 => 20
  | _ => 0
def CH : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xf78eecafdc238ac7d88c0f48989b42ed8da2d7da87e5980783d6428b777fbbfd615dc47c42a14a52356ea9a4277484f8
  | 4, 0, 0 => 0x6d4153696c1e76956a241c9e6515b3c96408687a63b8cb6a62e9ce195f257f2b5c91a398588990bd581a48e2552f3ad054d96b2c52dc8e71518c8b274ce16e154c599e264ace4b204989ed8748464592445b9c92434eb1ac43120172421f070c4056066d3cb87c343c0904783b3f952e38169ff737a131db2bfb28382ace9c542a122db224a7bd0a245c54eb22bf27162220fe7820ace1241ff3f98219a2a49918ab35ae154402401505ad4f14f4976e1426f790136f697d119be02b112f617410ef461310b0e5cd0fcf7f510cdcc2180ac619210a388fb10937c34108b6d021088588d40821e91205cf8d2804f3d01e04d32c71047a683602982c3900d7b5ff
  | 4, 0, 1 => 0xdfa09b5edf901243df42ee5ada26916ad9862de0d6a938ccd53c6f37d13e3b60cda908dacb1c736dc9820a3ec580c328c56ba4b4c52d95ecc42e44d3c39b4686c275a592bef320bdbcf16eb4bb4a54eeba07c2edb8e03d0cb88c0670b43fb925b29c9a2fafeb4923af7bf2a7ad30f515ac68a78dac3f8df7ac04e4fbaa9cfa94aa1c14f7aa03b2b1a9d37e03a50998fea414a5d6a1d5eedfa0c0520a9f8c9c7c9dad07839d48290b9c2ee0d19b7689469b57f352992cba759730da4496f3bcbb934580d38f8b50568f7d87ee8bb82f6c89008e07886755ee8775d29e872a3c0484b272397e9cf74f7e51d75a7c7e3cf77a6898c376cd0cc875f7aaea73f81561
  | 4, 0, 2 => 0xfe91452afdf0e4adfd138914fbc90661fb6037b0f8ab0a6df81a1c0af7b9b0e5f63f233af3ebc89bf3d40064f3a45f3deee87352ecc63736ec726e5deb632a57e904b45ae79b4931e767c4afe4b40638e49ba79fe4965e11e363da43e2cad6d0e208a1a3e08b6a72
  | 5, 0, 0 => 0xffba9970fd057640f7fa9dd0f794ea20f59f7a00f2c54870e9857fe0e792b920e6052ac0e558e610e11a7a70dd781ad0dd5d13b0d1101dd0d0630b70cd4e85c0cacf4e30c5b19920c1b2b050c18573a0c17fddd0be0bde80adddd0d0aba2df30aa6d7dd0a894c620a150a2e09e7802d09cd9ab509b28d8809a044c6098017500973cb17094c92ce08c5e70c0871cf2f0833023f070942cb0699d8a406375ae305ff3906054ace630500a6f104e71ca504bf8d2b04ba950e04766d7f04648b2c0433192f040ca6ed03cac62003bedc4d036ebeb002f57c9201c52e8601a7191301a6ec420185ee39016df88e00f8df7400cf247400be4fe200af52fc0030738c
  | 5, 0, 1 => 0x1f0e74e91ef1d90a1eb763541ead798a1e9b64641e9a5a6e1e8068ee1e2d5ae21de7b5021d76e2aa1d5f00b91d4ddb551d1a30f71d025d981cb80a621c553d711c53f85e1bd44a511b8ef2421afebd201a7335c71979238319657975195d8419195c6242192bb3ba18ed075818be7dce189eb9691896e866188a8b531881ed4c1726c96e170a32cb16dd1b1b16c166b4169c5085168cafd6165fefaf15707fd2157052e71528a3b41509550814ee8e8014d0815114c4e8ea13d013fc1392d2ff137f07ac1337c0651328027a1325c96613259212130610b311fa480f11c7425a11c616fe11383bca1130ec0a111f75ae10b7db99106e2667106699fc1011595b
  | 5, 0, 2 => 0x2ce4b6402c675bdf2c4736572c46205d2c3e6bfb2bcfc4332bc4a4942b9226e52b9133882b8814862b622e0f2b41d9812a1426742998e0992997ddeb296fbd6328db384a28bf9e98286b94032862f68c284db92b2841c7312823277f27a30afe275cf130270e7caf2680a4d92675c2a02670a813264526de2576187a2574b971252703032525f2f2251a923f24dbbaa124b95a5b24adea1824a7bd0a2444776323ecbe3823ce5ffd23bcda1723bab6f4237dca27233406ff223a5fdb2222fc23220f16ed21eaa35621d320e021a496f221a2729b2192fa80218438ae21051a322060295c204d1f0520401fee2031d9801fdbf4371fc3a0cb1f1fbb621f118049
  | 5, 0, 3 => 0x3d2db29a3d17a3b63ca84b983c73f0963c1dbd9f3c1592633be727b33b1deb8b3aa7260b3a7c95e53a5c1f603a4f214c3a3e169f3a24106839f6e61c3946848d39110446390739283891402f38772ac138280c4c37a433533779c694374a60c93720a9d63701aca636ecd4453679f84f365e8f233604130b360304f935cc1fad3573c971353e78a8351e3656351065df34488cc73417a1de33c8f943339dcfa232cbad7a325f9d6f325e01da31496d713108236430d4dd0e30449a7b302a8e3d2ff42ff52fbf2a9f2fac57de2f9649832f89d8f52f7c360c2f1871e32ee78f322e89b92a2e6ad6252ddab6632dd8d17c2dc1d5b22d68df0b2d64ea652d5ac1b8
  | 5, 0, 4 => 0x4e0c58054cec54da4cd60d6b4cc928164c0402a14c03cb4d4bec223a4bd57bd14bd11e5a4ba4645f4b7148664b586a184b425bef4b26f8874b1abb2a4ae52dd84a8ca7264960060548f2e6c148f2af6d48f1f11148dd160848707794483f125b47c9540b47bf4e224732d3f6472102b64680b149464dfb9f45c5419245b8276f458cc395455185214521a9ba4506dda844db55fe44b87c3a4454a17343d4949e43cd3d6243c4e2b1439c98a4438e5644431cd46b42c7a23a42839a0f4260959f425e1fd0415c8b4a412b02684095ce4c3fd8c3f23fd116083fcfd2f33f90a9b53f40746c3eece3043e8663ee3e5f53b13e212d693dcc2d013d8e3b8d3d402608
  | 5, 0, 5 => 0x5c0e320a5bc8fb8b5bbf71fd5ba6ecf75b7eb78b5b2d8efe59f1050059c5a11659c322e459b9db9359a13494599a75f4597cefb159762e8f595471f9590c75b858e2d15c58df277f5897749258954d845806a33757f51f7857bbb78857b745dd5747489d5726bbe556b9847d56ae452a5674f06a566bd5a85652fa92561cf9fe55cc77a455b03e9c54e1c54654e18df254e0d06854869ef45470577953f3816d53e277bf53c1ee615373809d5326087c52de4d7152cff28352305d68522d929b51b90ff651a04d4951592c94512ed8bb50b8cc1750447f73502f3ad24feece614fe4d89e4fcda3874fbcfa944fa104084eff90324ef075004e9e14e04e700c15
  | 5, 0, 6 => 0x69a982fc697749ad694aa4cd690134f768d84af768ce4b2968ce13d568bb84b6689de79f6897b15b685c1a0168553e4367f3980367da879567d8e156670c6cdf66e0c8826670239c6601e7fd65fa08a165f8692765eb7a8665c43e1065a8ba18656856dc651d435a651707b86414557163de0110637b7fad62e85faf62da24bc62cbe1ac6289241a622111a7621793276211974861b25bc661106924610727e260db4e3a60b6498460b22ee05fe06db65f1c2dba5f15d3355eb526bd5e332aa65e29f6ff5e25a17e5e22e5195e13d4e45e139e0e5de628955dde9f8c5dad5b8c5da221485d9416cb5d4d38d55d3e13fe5d1c46225ce822b45cbab9005c4c9189
  | 5, 0, 7 => 0x767b9a937631b803762ab7517613f8677607484975da09cf75bb6012758e7d4675469b3a7537648874ee021074e1c72a74c734aa74ba36e6748b470c7483b4ef73d8ae3473b8580473b0f9737370ac6872fcd6a872c7235072c5327872b554ee723df6787202c25f71e5323d713ee15e7119f0b47119b96070728bc270715d537060b7497022bb4b6fab24ba6f580d9d6f113e206f01da336eaeaea96e0564fb6dca62236dc7a9156dc4a5946d196cc56c625fab6c5b086f6bd805b96bd7ce656bd2e8036bcee39c6ba70aed6ba3a34f6b8d08c56b6079156b4af6ec6b461cd16b1394ad6b08ab036abb60ac6ab4de656a73555f6a2f67a86a2519e26a064b1b
  | 5, 0, 8 => 0x847a5a52846af487843b861083f0e8ad83c85f8d8396b0e18367d55e833d0afb82df149e82d1b33982c71f48825fd32981dbbb49818fe1fd811884ae81027ffb80fc05ce80f705b180e65c16803dad038036711b7fe4c38d7f29263c7e59d1787e1f231d7df40d2c7de8c0907d96f6837d5ce4bc7d4196ce7d2a26d87d1b319b7d03ef517caf72037cabb52b7c9b418f7c38dbee7c25b4d27be5d9337b8410ad7b612faa7afc77107af3acde7aee2b8e7a02903b79e3de5579e116ad79d7d1357969399878f6254778f2e46e78d73e7878d1cee6785edf7b78292a98780c9e0478035d6e77bc5e9677a359b87778bee8776c99107733da7a7725e2aa77258c59
  | 5, 0, 9 => 0x8f9c02bc8f871bae8f7fee3e8f7d87ee8f7136ed8f352d448f238df18eec2b138ed7734e8e4f2d0d8e0bfff48df96ca38de51c648dd25c258da5b0ac8d8bba9b8d8612f38d3270ec8d19dcf88cdff3278c2fa3888c077a278be5922a8bb520608b9dee148b74bd248b6ecaa18b41edea8ac509ec8a7d52a28a0537c189ea86f889cfbbf089c99410896838058967695c8915251a8900475988dc7b35886daa39886518d78833235a882129708802fb8087e16f8c87b8568d87342e6387158f9186dfc50086c9e31786a3215486896b288653894f8640e8d886310dd185c802b1858f200f8520b144851a720e850b70c084fa50dc84e8010784b1749d848b9dd3
  | 5, 0, 10 => 0x9c49dbc99c464ab29c420e3b9c37a0369bf8288e9be95bc09bcd3d989bbae0e39b854af19b84d01e9b2774c89ac4967a9a8526119a46e5f59a31a8c99a2c389a9a1d311f9a0172cb99db5fc69992d9a299871043988ad1c09886a7a598628b2d982f4af797dd415897dc635d97abcdcf97aa88bc9760b3059752af5496d31d7c96b2db35966ad51596554d7e961c577e9604a42696046cd295c9c62594f6692f94cab7d294990b2594904f7e93f1cf9a93627c7d92fd6c6692e545d392db56b89294bfbf92646fe8923190f5920e81b991d9c0ea91a8e6fe916f518a915feb3c9120c3f890d8f56b90c49aa7905418fb8ff0ac468fe4361e8fc184518fb6143e
  | 5, 0, 11 => 0xaa10cc86aa10b0d9aa091b5aa8d371bba8cd7155a8be38ada88e860fa8690f61a86649b9a838ba4ea8330d73a7bde3dda75c6fc8a713efc9a6abe776a68d2c39a662fb03a6411632a5ae89d4a58045e4a545d996a53bea00a53766b7a4b499cea4ab192da42306d7a41f6d6fa384247ba38177eba3342503a31e1756a2a8ca86a272fdf5a256ed77a1ac2df0a18700faa04445e9a003b43a9ffb8c099fde96929fd514ab9fc44c009fa925969f45d1979f316fe79f284ab69ef839ca9eb20aae9eb156da9e99f9799e430fef9e1f76419e15b7749e061a329df4abf79dd690169d79d5869d67ed709d581f479cff6b539ce3e5969cb24fb09c6df8b69c58969c
  | 5, 0, 12 => 0xb7b158feb78ea1aab7438a58b73a9df3b735eb48b7322006b72a2729b727cc99b7222349b6f56fccb6df66a9b6be1d67b69cf391b684438db67d6945b67632c6b62f2696b626b3c2b6027566b5f887f9b5bd323fb57726ffb431608cb3f65293b3b475e5b2aa16acb29c9a2fb26cff91b235bc84b223a9a8b19d6ec0b12f0ca6b10487e8b0cff83eb0cf1eb5b0bf3114b09bea8eb087b9a7b0655711af230388aefbd97dae940376ae746da6ae411fe9ade5df8eadb53191ad2ef6a4acb63c9cacb608a7aca17260ac963938ac4a34a5abe68232abad81bfab84a035ab55c83cab4393afaade4611aab109deaaa26137aa9446d7aa875441aa70b068aa4e5474
  | 5, 0, 13 => 0xc5e67f34c5e35331c5c06e11c56ff981c56272a8c560b471c557dd23c53f3deec53e8dc7c4c1e485c449771fc439f402c4066f80c38838acc3843420c3297c78c308c353c259b7c6c258aa74c250c49ac2310ccbc1d918b3c1aece40c18e948ac1820825c10c6e4ac0cf661bc0228b16bfb5da85bfab6925bf2135ffbef94249bef320bdbed2817ebea055bebe0c0127bddbbbc0bdba74c4bdb0a8cabdb087c4bd9fb41dbd7a2225bd5c423cbd566f77bd14c7cdbcf0f833bcb047cdbc5834ccbc233636bc15ce83bb76a60ab9fbd510b9f47dd4b9d4be13b9b9d581b9a9146bb997ea2db8d8596db8b3a448b8978fefb86e3414b8570b2cb80991e2b7d39628
  | 5, 0, 14 => 0xd31a2dc0d2f929ebd2c9fc48d28100aad2203da0d21014dbd1b0fdd4d1a0a7e7d1980db0d195c47cd11e5340d110d0e6d0bf6f1fd0a0ad1fd0750836d049f25ccf9afde8cf7d904fcf72b3c1cf47c7cecf43bb1ccef0c480cee4c197ce857119ce51de2ccdca4a25cdc91ac5cdc3c500cdb5eb75cdaf2e5fcd98b363cd85f5d4cd421b14cd37980eccf593f9ccbd9622cca92d39cca6a842cc85e014cc3bb6e8cc394e82cc226ad9cc1f091dcc1a6186cbfdb73ccb85cb30cb7cfa72cb11df8bcabead2acabbccc0ca7d0f06ca471292ca032e28c912a92ac90c003ac8f732f5c8478c00c7fa41f7c7bb49bcc70ad958c6bffccbc646f093c6213656c5f40ff9
  | 5, 0, 15 => 0xe06d9816dff4148fdfd2fa2adfce74f8dfc5ae6adf754e28df09dec9ded0ff7edebd8169debb3b0dde816074dd75a960dd3ebd26dcf09130dcdf8811dcb012d9dc82990edc41ab44db619246db5578a3db079849da6e6bc4da6c6393da2c778bd9d75f71d9c90fbed9b8a152d950a876d8f92223d894a45cd8946d08d85f1148d83eb3f0d82ea877d813e6b5d811495ed808b3e0d7f0d53dd7c24256d7a009d4d787bd13d6e2ad62d6d2dcf1d6936778d67a962ad61b5ddad617da05d60eb933d5c1001dd5865950d54f530ad4d12076d4a710b8d49dd57bd49868a5d489ff8cd457b75fd43961bad4312f2ad41ec3c7d3f415d0d37630add36eb6acd34b4532
  | 5, 1, 0 => 0xf3343a38f2be158ef28065a9f25ba5fef25217a9f245b4caf11aed50f0bf19ccf08b2751f084e317f039673ef036d397ef9bd18aef826a89eef5d26beec24de9ee503a4aee388e41edcbdf7decddf15eec726e5dec47d8d7ebd66455eb70057beb44dc98eb346db4eab07b22ea7c67c5e9be7d7be975c6d0e95ba106e8c7258fe8bdb10be7bb4fabe75308a1e73b50b7e73b1963e6af75f6e6aa407be5cfec90e55b87c9e5557af2e4c67de6e48a2e26e41c1e8ce3bde0fee3b41dd8e379f422e375b91fe35e965fe34d0199e30b230fe2d79b2de2a8e1c6e274f351e26e10f3e25dabdae251befce1e81c2be1de68b6e1d6eb03e0c6830ae0961a68e091d17a
  | 5, 1, 1 => 0xfffd35a2ffeb114cffde24bcffa5e6b2ff57a450ff15121cfed1be45fed0178dfeb7a7e1feacf413fe7a3180fe79fa2cfe563990fde9221cfd797fa5fce3fc61fc9301d7fc65ce38fc4ac448fc222e8afbecc420fbc9ea4afbb37d5bfb92af7cfb5940f8fb0daa5efaea7ed0fac9604afab8c361fa99c1c8fa65001bfa5050cffa3d7264fa3afbd9fa369da5fa25d8bdfa2584d9f9f1e7e6f9e1d2d3f9b3bfd9f93f50eef8d8149bf895e093f7d73a9ff7d18068f7cffdc8f7c5d1edf7914d94f769ccf6f74ea30bf70aa392f6413228f6026992f5aa069bf5835f06f4e7e5fff4aebd27f4937e62f48b9b19f45533e6f453ca81f40d1cc4f4096dca
  | 6, 0, 0 => 0x654ca1c065425ca0651bd15064a3f0f0647de420645078a060a94120609a33a0604a46e05dd6d7505c40169056a2e04055a78b905411756051cb9fc0516f4690500f6f804f19c7e04ece60f04eb30f304aac4a0045c364d04562dd8044e8c85042c9614041bd34f03ca483d03a2c26f0398958e038ada8503651e130345bb9a0341035f030fd9f302f3dfb902ed7ba502baf13e02b9f4c9029d9096029c44a8029a9d9d027e92bf023345a70208e65d0208af0902083ff801f4382a01f1110f01ebd80101d90a3801c873c001c04da50195223d018b94c5017b571b015e5bff00d3ad7e007d709300767aef00761957002fa6f5002a45de002a154f00018729
  | 6, 0, 1 => 0xae81bd90adae1770ad4304c0acce6900abe8b380ab68bd60aaec7c40a69576a0a414f5e0a3e432f0a2f8f130a19ce810a133cad0a11f5990a08a4830a07eb400a006ac609eebe3509ebd76009e7802d09e0b64609ab36d7099af95c09978fa809785caa09775e4f0972b5c40970e465096e9ea10926c444091161ae090860f008d2c9a7089c9446088d5927088bf5ad0884a3470842cf7708420f4a0841d7f60834cfef082e63e907f7952707f181cd07e8e45607e843ed07cea9cc07c8336207c0a93007aeb123078e09cd076d5d5d0761cf4a075230e30747c404073da91a072a96f406fc38af06d599cc06d0638006aac9b40696b1e10690fe90066c7953
  | 6, 0, 2 => 0xfde5c410fb53c100fb273b20fb07c070fa52abd0fa17f7d0f7ed4250f78ce780f5a7f680f552d6d0f545b140f19d0e60efea0370ef2461e0ef0fc140ee2be3e0eddf4790eddb5ed0edcacdb0ed0f78b0ebc48380ead6df10e89b7a00e8003960e4796880e401de20e381d670e1fab490e0fa6f40e0885f70df78d8e0ddab6860dda51fa0dbb001b0d7655f40d5876090d40b9780d3727890ce489010ce451ad0c9a9fb00c99eb5e0c9313050c8fbfc90c697b3c0c65e4d30c5ccb1e0c1b2b050c178a8c0c151e480be0630a0bcc0e270bb5bc4c0bb053650b88e32e0b7bf62f0b64594d0b3f9c8c0b32b1c80b2b04840b1fbfb90b0e02500aebff2b0aea5b8c
  | 6, 0, 3 => 0x14d0f92a14c639ce14c5259514c4934314bd7cbb14a3db631497f6a4146ee7b614555e4c144990011443f934143d209b143af8cb141bf2d71405379713efef0a13e5c8f913e4346313e34dd113dff5c413d8dde613bfec4a13aa2d0e13a712c413a1c105139d8fa8138e10ff136aab7f1333d1b6132f7efb132592121321bf8f12c5a62212c0376d12b949cd12b3df5c128e2e621288d6ac1264f33b126439f8125ce2bc122a0fcf120540ae11e58b3911d6584211bda42a1195fb8211954cd711951583115f7b07111c9deb110301c510e5e17410a22ebd108b5f721084f5c9104b71fd104a119810462df2104385561028b8921027c51410244efc0fe0477b
  | 6, 0, 4 => 0x19c4f08f19a9fe3219a97d701996c2e31982e91a196e40911956a66d1949fea019396b55191703811910e2c518f4bd0a18e3b2a218dd728218d38d2018be7dce18baa4b71885f9c2187898531870fdf71841dff2183e2552182675b6182601aa1825ca5617e56fc517e3e1ce17dd075b17a624f317a2b2d7179b1edf17961f2917781090174dc27c173f0cf61734428d172d1471170f984916e8845116e715f716e6f01816dcce8b16ae961e1698329c168ee8b8168cafd6166b18a2165fefaf1654139a1653dc46161db5cd15f4dd2b15e47ced15b27db215a71efc15894b06157fb64d157d887215742d531571451f15707fd21533ca5f152e4e9814e5ff0d
  | 6, 0, 5 => 0x1e784dfc1e77b5311e6c0f601e62fe891e55dd4d1e5589a61e4a7f581e477f5a1e2d07541e2801411e1f8a001df6ad641defe9991dec3e731db497441db383cd1da71b331d9e19241d84bd2c1d6172f71d5c8eeb1d1462e41cedbbe11cde030e1cd0a8dd1cc971ba1cb6e0151caeec081ca04e2f1c9d91801c6517f91c647f871c6313a21c531c151c2d731c1c2a11bc1c21d10c1c1f84781c15af791c0ad7841bf2a0c01bb6510a1ba95a351ba152371b8afe081b6dbb881b5075b11b45bfa71b0372621af17b2f1ad9366d1ac9bb4e1aa5a4dd1a9f53071a9c61f51a992b271a7915d11a4b14b81a1e6cbb1a014c7d19fdc0e119f6bd1e19d86b1119cb3325
  | 6, 0, 6 => 0x2404674b23d6162223bf9fbf23ab845b23943db12391915c2384142c2374cda0236a20a02364b2cc235bbf97235646c622ec081122e999c62291ecb222787e152277f9c6225f05c9225122b6220a481c21ca437021c63cec21abba7b21a302f321967a5c21875f1b217308912166ac7421508b8f2149cf5a212fdbd820f34b6b20f1834820c2f418209e2eaa2098bfc620794eaf20721cbd206c687820435df1203812d120311550202777b61ffef5641ffa12131fea6c691fe56bd71fcd3cb01fcaab301fb016201f5703d21f5156d11f1be03e1f19ce081f1838041f16977f1efe3a941eec596f1ed3f67e1ec662361ec6381f1eb6be2d1ea8f9031e99a4eb
  | 6, 0, 7 => 0x291179862911670b290c7bcc28e2855d28d9d60a28b28c2c289c42b1289b8894287cd495287b64e6287a1fd3285660cb28461de4281fb6a6280df26427edfb8127d7e53927d5946c27d513d727cf761c27ada58927ab2c0627953c22275d65d6271e5ebb2716734426edab3b26e56f1226cc76b126c7e57f26b9ceeb26b8c1c026a182d8269f632d269e8ea6269e334026995d3c268b407a267e20f82667f45626506deb26457caa262e0087262736032625dfa625df9fb925954f45258a8be42563498e2551db2f2547280a253634952533eb65250b8b3224d772eb24ce3ec324cd1e5024c166b124824ec4246edce3246d775124538b242431f1ff2421928c
  | 6, 0, 8 => 0x2e6c16692e64eb912e57fd892e4de44e2e34b69c2e2bbcad2e2a4c9b2e27651a2e25421c2e21fb332dfa50562df6ed5d2db921f52da8670c2d889bb02d8555ff2d715a9f2d6ce47a2d5f6b152d5b09742d265c722ceffff52cb518ba2c7335882c6339ac2c4a71db2c3a79862c3a36192c35782c2c2cfe2d2c273e822bed003c2be64c1c2bdd234c2bc7d7ca2b8377a32b7f4e0d2b7210042b2934c82b20c1182b0171162ade72292adbd4332aca848e2ac2d5032ab738c02ab3b2b02a8700e82a7cf7a52a5363a42a51dd0e2a39a4142a2591732a1426742a1294f02a0ddc772a0a221c29ef493829ea93d429e4a36129af4f202998278a296eade22963d31f
  | 6, 0, 9 => 0x33f6454333e71cce33d71d3433cd5ea033c4a51933a4e46433a0a01b339948df3397f6623385c8cb3381665b32fc877032fa0f1c32c9ded132ae2bc632a58d31328d11c5327fe87d326e5e60326d0593323d3592320b0261320aa5953208088531edb00f31ccedd931c5f4fb31c35fc331b54f2731aae4293192454d318931a1318622953177fa0a316e70523140b9b430ffd7e330d2605430849d57307ed224307c7ae93047ba01303ab897302bc4d43006a4902ffa97b92ff93cdd2fb9b48e2fae635e2f957ba92f804c162f7553342f753f172f6657b32f58515a2f5391512f4787b82f3953882f26f1d22ee78f322eb386462e952c742e80cb372e740cd5
  | 6, 0, 10 => 0x39c94edc39b9b5dd399d55f2397cb7d5396bfe02393fc95d392c95603918ba1a39166e7b3907182238dcf74e38c4faa63897d76538409d57383cbd86381d625c3815846937dcc7a037cb644837b4d76637b0cc3237afe00937a4c14a37a30f18379c88d337875718377aa2a73778327a374b853637487476371e5765370dd39136dd19ef36aa33063651812f3647fdfa36474392363f6fa3363c18ce363432f4360304f935f1c37235eed19f35cf2a4335cd79b03586dbb535842b7e35648f5f3557da0b351065df35088e03350136c734f09b1034ef248634e3ed0334d163e234cdf00834c211223498155b348430ac342ab8ab34195083340ece08340ccf46
  | 6, 0, 11 => 0x3f1548323ef975e53ef54de53ecfc5a83ebb967a3eb644fd3eafa1153e7fa83f3e7f48293e6ec7023e6185f13e5f53b13e54d8653e4564fb3e40bb213e3c0e5f3dcdbe993dc3ecb13db918703d99c2ae3d8b95d03d3d88fb3d389df23d0efff23d0acf4f3d0832c83cda28563cc59dd03cc44cec3cc3f7453c90d8653c73f0963c4f768b3c4588cf3c40a6ca3c39696a3bf269673bd27f533ba23f9a3b89eeba3b890e333b5e109b3b54bcc23b339b853aff34cb3aea998b3aea65243ae9bd493ab37ab23ab139553aa879ae3aa794bd3aa4484d3a7b61573a7759ff3a64573d3a5990563a4a13ee3a49aaa03a2c6f843a2911dc39f9b36f39da061b39ce9b39
  | 6, 0, 12 => 0x4436bb804403fa694400857b43dadd0a43d5510143c55cbc43a18c9143a1719f439e1c5e43497c54433752fb432b3628430d35ea4305d7ac42f313b442f0fbd842e1b7c942d6475c42d2fd0042b9821142b61d1a42ac4a25429bfe004290c43e427d7dea423bc72a4206e71941e53b1e41adb87f41ac891f41a939b141a5986d41a540b3419959cf418a32f14189d77141586a4f413849904109fec54106c94e410571cf40eea25f40d7085340d2f12240ceafd340974a6c40930ff740739a34407061f9406666a8404ebe3140381caa4035d29f400b46553fe31f173fc359b73f725c383f665b803f6068cc3f60017b3f5295ab3f4a57c63f2c089e3f29851f
  | 6, 0, 13 => 0x49ab07ac4948783d4930f64148d815cc48c479954892201b489143a1487b393348728992486db7f74846ca09484172804838998347f37d5047d8b75947c304cd47919aa3477576b74750a7f14741cd8e471dac2c4719320a4703833c46fd6f7646fb26a946eaa12246e6737346cb15ba46bc727f469e1fc9467997a8465bbec046558f4b4639eb7346074f26460736ac45febee645e891f445d9728045d93b2c45b4da53457d179f4578865d45709f1e456625c4455adc874557d0bf452ea7e2451bc8c245167cb544e0ec8c44cbd5d344abc543449cf92e449cf58244841b794481178a4479c04e4470d760445947e24454a17344535dff443f6870443d88aa
  | 6, 0, 14 => 0x4df4d10d4de996f04ddae88c4dd02fff4db72b3f4db2663a4d5f64c74d5125234d418a984d3b04074d31a4c94d28248b4d15360c4d05c33f4cf8aa3c4ccbb59b4ccba3bb4cba4b8f4c97a6c24c8418914c81d3774c745a9e4c573a6f4c1d94e34c1cf8064bee04134bec223a4be9373b4be3fe024bd443974bd245294bcc69e64bc9bb2e4bc32a0f4ba5b0b04b90f55e4b8c364a4b7f9b0d4b6984a24b6137b94b49c2b54b3bbeb24b3750544b1b754d4af809024aecb3b94aebd8d24ac471ff4ab28fde4aafd5034aaa74ff4a9740c44a912f6f4a52b2514a4932b94a414e764a3ed0b849fecc3449fc12c249fb485f49fa8a5449f5335a49ea5fab49c5a0ee
  | 6, 0, 15 => 0x52ee903852cdaff452c272d852b9dac852ae23e55282c472526ca2ec52503e67523d0a5752296d4f5217a41252176d26520a256a51e9f7d651e04adc518e39ca516a557551577700513ea79951345a995101f77050e8452050e5015050e042f350cf3b4b50c389e050b1098650af3e405098f4ab504fe60c503f22db503785ff502a40e85022c6e2500ae0875004ec774fe271404fd056594fcf0d364fc1d7db4f7fa0ba4f734a0f4f6951b74f662e2d4f59dce84f4932bd4f3d82234f1bc4944f0b821e4efdbfc94ee8b4c04ee4d3144ec53d334ec525e14ebdcea54eb24b094eac14e94eaaef854ea422a04e70be1e4e6f9d9e4e5880064e276f414e1141cd
  | 6, 1, 0 => 0x577e8ad35775885057754c735772ffab576e79925750163e574d1ffc573f54b15738148a5733f7685723d8de57217499571d6a0c571951cc56f0cd6d56efc1ea56ee916956e6e582566a76225644e00c563d0b2c5631b4af5603380e55f43aab55d5bf1b55bb1dde5599e6315593b92e5564b7a2555ff799553e6c0f553a1ede5534d773552f0741552e7e44552ddfb055261b5355190e3654c06e8854a633935482e69854809e9e54753fd4547018cf545d9837545d358654533b585419cc3e53f43bc953f3816d53ea729c53cf283553c5883d53b1e352539db6845395a72d5374d577536a08ff5358bc82531b76e75317d1525317cf7a5315a06f53121755
  | 6, 1, 1 => 0x5c2b1a3f5c29f6035c1d13685c0f6b415c0694395be1b0015bdff7415bcefeee5b9896de5b94a62a5b6fd4dd5b25d6285b17d58c5b0d4f1d5addca2a5add1f8f5acbde865ac6d0ea5ac1fed15aaf14d35a7f4c7f5a7d2d0a5a7703035a557f345a0a666359fef4f359e624b459d7f0d259d5b06d59d517d759d3772e59cac518597d73bc597cec7159575d29594c3f255948cdda59331846591e3d87590ff5aa5900887658f9f7c758c83a3a58c6bdad58c0ab4458bedc0d588b8f6e587e5782586eff5158647d8c585c1024584b1d195844b60758385523582768695812d4d05806a33757f745cf57e4cd4557b899b357b27afd579e779a5790d886578ed573
  | 6, 1, 2 => 0x61a9fc63619263db61905ffd6160f4a4614646b7612e24fb6107ecbb60fafbd860e3b6b2608130a36071c51d602df16e6007491a5fe58aef5fdecec35fd413585fcac84a5fbc5ee55fb393af5fa397555f6f7e695f5f7e765f399e605f15d3355f06afd75ed214475ea66f0c5e94fa205e6210f45e4b77895e4761fc5e3da6a25e0f260e5e0c33ad5e0466975dcb83af5dc083c65db3334b5da510e75da121795d9e96705d97e5295d7786fe5d708d695d4655855d3ddcaa5d37e2a25d2d822b5d1b5dcb5cfdefd05cf201f05cede6465ce0685a5cc9e2205cb9d5c75ca11f655c99739b5c97795d5c87d3305c787e695c5fe1495c4e6b655c4cc7e95c31a2f5
  | 6, 1, 3 => 0x680853b667f6bfef67f3980367f08b1e67e837ad679868bb6762fe8f6755c6a36705080566de2d0c66c64e1a66ad39e7667cbe6e6670239c666e2b04664fd0e166379d64663046286627888165eb7a8665eac6b265e6d84f65b5cd526594d7a96583a3c36542708f6514d08664a012b7648c9b95648be493645772a7640c16166408c8a263bf833d63a20068637f9762637b7fad6376d677636b54d5633773d76335889d633234976322decb63226e09630c489162ea377062dfabf262d940c562cafa7062c1467362be7e3862b4cf2f628ed157624d0d1262342ea6622be9b16220bd6262209334621be9ea6218f3556215c4a2620ec7b661d96a1d61c8b2de
  | 6, 1, 4 => 0x6d8b115b6d48369e6d3eea156d3c22776d1abb686d16f3c66d1393146cf9e6036cdb1d886cc959206ca6fe706c93a8bf6c7924506c6867886c6241bc6c6233b26c57bba16c27a6436c150bc26bfaf22b6bf4f83c6bedb5046be489056be00aeb6bd7ce656bb2c7b46ba1fdee6b74bbee6b6742cf6b58dd476b4a1aaa6b3b0e2a6b1953a26b0f1b856ae244ec6ad83c1b6ad5ab5e6abfb85b6a7ce1ec6a5cf6646a47c97b6a3a560e6a2fa3f769e11c5c69cb5124699f0b5d699c9ef5698d74f5698b258b694ab9626947c20e6943b94369199c326913224368e0e07568d68b4f68bb84b668b145e768a953e96897548f686a73ac68675cee68538c6f680e7357
  | 6, 1, 5 => 0x724792dc7216906171ea5db271e9c3ad71ccad9171c4466271a1abb4717f2d9d717d973f717b6d55717a00d77150581271449d597136a4e971314f147121f873711a208f71173fce70ed258970ec196770e18def70db9a5470c76b2f70c5d73f70bedab470bc7b3370b6db47707e18e57071b4bc70661fb7703e765d702db9d66ff9b0316ff8818e6fecb1856fe0ca436fde2cc86fb3c98a6fae61c26f9d897f6f9840dd6f6a0bb96f500bf36f3ff0366f3cbad06f06f2a86f06e3626efbbf116ecc0c516ecb6a7b6ebd6b9c6eb0d5c96ea0aa216e78ec806e7365e56e5eec7f6e4d5fa16e3f21236e35fa156e3308b66e18764a6e0cbe9f6e04ca1f6dfcd139
  | 6, 1, 6 => 0x77e8503277c9cac477c85a3177bc5e96779b86cf77872ada77625127775ffc2c7731cfa17725e3d97723ef2c76fa417a76f3271876ebaa9c76c489e376bc14e876ae8ee6767c37f176678d3d7640c622762e5b1576255096761ac63a7610dd23760ea958758a91f0758a5a9c7540ee9a75350d577532fb497529d64d75195a49750f085d7509dc4774de8b7774d8d19274d8c45e74cfd5f674ca34ed74773d017463d92a74540529743a118a7413096a73cc053c73b30ce373aff0a5739f0aeb73984c3c73836cf7738057fe7372466f736e8e71733c9833732810c6731a4c4e72fde7e672dbf87d72b52c9f72af578272af385672aab1b872a9ab777296a4c6
  | 6, 1, 7 => 0x7e0a4cc97df878887df0b0ff7dc4fffb7d90cf8f7d8c07fc7d6385aa7d602a467d4294127d1051857cffc3507cea02237ce364e67c6cf76a7c44444e7c1ec2ef7bf5c5277bf2d4be7bdb44267bcd0b4d7bcc387c7bbb61cf7bb1363b7b9e63a57b9d4a407b8dc5b77b70e4a17b70b7947b7043bf7b6b1ca97b4bf7a87b2801a87b206f4a7b117b577afe64067aed21d87ae438e07acfbea97abaead67aaaeefa7a9974207a6ef3d07a4cde437a24d89a79f5623a79d10943799e1d92798d9dcc79770d1f791f622d790a5c1b78f4389f78e1b84078d338cf78cbe19378a01a5b788e1e45788b17c1788ae6c278815962780c2cd877f181b377f0154777ecb124
  | 6, 1, 8 => 0x83a55b39839571ed835f7db1833104b28317398e83149d4c830fc2e1830aae4082f15d6982e392a582da4f6882ca084782a2482b82a210d7829439788286a64d827d492e823a7b70821ef84881f0a05681f0690281d0a77d81cb3931819762c48189b90e81569abb814bfff381439d328141c46a811d876a80f8cf2680d1976b80c15b3280bc61d880af5ae080915eed8086c947805787568053aff28052b7af80450ce5803db5a9802a51f78026772c7ffbc6477fbb1b8a7f9162757f8ac0c17f8326727f7219e87f5b616d7f57b1c37f5690327f32d8877f20d89b7f19b8b37f19815f7ef062337eef996e7ec40cc47e70471f7e6397017e2b561c7e1b388a
  | 6, 1, 9 => 0x87d79a2187b662ab87ac004c87932ce9877db3ec876e8e3b875e23c9872285fb871d09ac871b2ebf8714530386f2ac6d86ed428b86df6aa886dcf52786ce78da86b05f1a86a0a419868852a58685882d86808022867e2b65867928e68678fc2986560c3d86505be4863dbf128639dc7b863917948635788a8631a929863171d5860d3774860cd6b886014e3485fd16aa85eebd2085e43e2185e2aca885bfe7c885bb6db28593960785808730856f96dc85568cb68524e392851dd4f78508fb3d85056cf7850473c884c9462284911ec8848ef8e0847bed82845a6e5a845a31db845538fc8436e888843106f784295a05841c776a8416df918405fd8483bc5d1f
  | 6, 1, 10 => 0x8d1b5e0c8d1adde58d0e68968d02d9ae8c732e498c5837aa8c2e78ca8c1c27028c0e6bf78bbb9cf88bafc69a8b95289b8b94fb638b94e8708b913cfd8b7adf5a8b5239f58b4fbd948b36d7d98b338b9b8b3198998b22aff48b0bac938ac9af0c8aaff4fb8aa46d968a90ac398a7ff8ed8a475db78a246bad8a1eedd98a1a34a189cfbbf089c9941089c6299e89c592f989a97eba899e6fee89921a4c898a09908983bf83897d39d189674ecb896058a68948ffbc8933f75c89317297891a66758908d3fa88fd9c2f88ec123a88db57da88cffd4288af066788ae66148892c23c8839a03d883968e988384ff9882cf97c8809686087f220f587eefd2b87d7b116
  | 6, 1, 11 => 0x914f6d4a914c054f91426f1391063ac090faac5990df025490c6e34590ae214e90a8a7439097155d909497c4906a82e1905e16af905a2a4c9059c3079001f2f98ff42d0b8feebbf68fd010dd8fcb1cf28fc3df1a8fc1a7dd8fad76588fa9fbec8fa967148f84f4068f83b7ca8f7136ed8f5181058f494c9b8f3a5a748f247a848f14f30f8f03041c8efbaff98eed46bd8eec5bc98ee03a8f8eaeacbe8eabe91e8e9813ec8e73c3368e6d85a08e6cbb4d8e60d9748e5c9c7d8e331f358e1d489a8e1c6dd48e1c36808e02465b8df96ca38de13c058dd4673b8dc784f68d9665238d94616c8d91195c8d697a828d6787db8d50dfcb8d3481fc8d282d638d1ca75c
  | 6, 1, 12 => 0x96a62020968e7f579674dadc9666336b9665770996527553962df9ad9620ae8d961de3e09610ae6d95c6127595bac80a9599e8b395985d3f9588054c957bde07957912b39563d1de955660c99546ddc6954358bc9542e7a8952e656b9524411494d81e3094d3a0a794c9979d94b36953949d4499948c2f95948244189481a0c19461e2b99447719c944705fd944397b69424657d93f1cf9a93ebc42f93afa98293a95b64939073d19367fb4b93636221930329bc92f1ad7b92e98d8492dbed4492b331f292a0fd30927049189265e0a9925059569246a06c923e81bb92359664922a92aa91da139091d7b10d91c1eb969197501d9196cb57916d2041915c0774
  | 6, 1, 13 => 0x9af368e19ae074e09ad4b0a39aced15b9ac042bc9a912bec9a85497c9a8526119a6726bf9a35da5e9a2d39929a279a849a141f349a11119f9a01401499fd3f3099f37af299e9af4f99e75d4799e67f4599d475579982624e997136d4996a372f995e6308994898b3993fbe50993e4560992cdf30990679f498ec9de298d443fb9891587298833f1f987b7ec3982631b2981bc2ed9813ad3c97e0b44a97e02e4597dcf8f697c8495497c2126497bfd59997b0743e97abcdcf97aa88bc9797d4829793406a97900078978bb5ad9789e7059787de0a976918fb975c37cf975a136f972a0eb79723365e97177559970e62dd9700bb3596f390f496db94ef96c91cb9
  | 6, 1, 14 => 0xa0313ee2a0298eb7a022d0179fd78bc59fd05dc79fc2f0bb9fbfc4de9fac43f29f929cd29f7822ea9f7546f29f4791b69f4063979f2b00a29f24f05b9f07b47e9ed09b4c9ecfd8629eaaeada9e9cd6219e8a97329e8156439e6b40319e586f489e562fc09e3acde99e288ab79e10508f9de3ef2f9de3c8319dd447e29dc211e99da05f159d56b5a49d532bbd9d1df87a9d05945e9cef2daa9cea30319cc2e2db9ca800989c6e27e59c633d2c9c3f364a9c3852d99c2c5d569c2938059bf5f6029bd179529b6fe7c09b6a9f029b4a93ba9b405f8a9b38585a9b3261479b2e11b19b19b0509b1359099b0dda469b0200dd9aff50239afee9bc9afd833c9afd4be8
  | 6, 1, 15 => 0xa53c4c1ea5377738a509042ea50665bfa4f750a3a4eb91bea4d876e0a4c181d1a471581ca4636f27a42f2771a40b7396a3e7f13da3d36387a39ff098a38fc638a37f53b7a379b7dda376bc8fa36fa7c1a3620ce3a32cfe7ca31bdd05a3083850a306f396a300a629a2f9a6e6a2b620c2a2ab0767a28b6734a2800355a2797fd7a2601fe3a2449680a23ffd21a22b303ea21f2b14a20ea7a6a205fe8da1e56bd2a1d69739a1bc6f93a1689d9aa164ef5ea15f84c8a155e7bea14858bfa10ce20da109c01da104ec14a10094cca0c7244ea0babab6a0a8517fa0a47023a0a34e02a0a1c672a09c1062a08d6139a08b2802a083dbd7a07b5a18a071229da035762d
  | 6, 2, 0 => 0xab1493eeaaf9dd8daaf11e37aaeec099aaebcfebaac006c5aa89261eaa80c2a8aa808b54aa6febf7aa528031aa47693aaa41ba8aaa1ace0daa1a61dba9f097aca9e079dca9ca9d33a9acef2ca9973da3a98e14e5a98daa63a94ef207a91691d6a90c8212a9099436a8e6f31aa8d70c17a8cd7155a8ac9e72a8a04ca5a85f7123a8521bb1a8442cc9a83357d5a81cf00ca80629fea7f81182a7d5f626a7c5ba59a7b4c493a7933741a742343ba6f9bda6a6800a71a67af3f4a676b613a66efdaea65ee1f5a658e21da60a430ea5fad731a5f9fb31a5e660e3a5d49e1fa5b0ee0da599a156a594bcaca58daf23a58b0b60a581ea18a5699e05a545d996a53e7ecd
  | 6, 2, 1 => 0xb071476cb04b7bf2b0472b6eb042ca14b0381632b0269ae9b01b7fa6aff2510faff09ff7afb70da5af63c4e2af616711af35e348aeffdeecaefbfc02aeec7f88aedc5929aed17a31aecdb598aea2c521ae820fbdae7ab881ae78b5f6ae76b24aae4efe68ae34dc8cae341a42ae00f6daade77c03ade210aaadca1887adb62dcdad93c5f0ad71240aad27c9d0ad264437ad1eecfbacf9a8d3acc347b9ac887ac0ac870112ac512423ac4383ecac23f424ac16fef9ac0fff6aabef425babdb2db5abd30b47abc62badabbf3c4cabb2aa0caba4bf9eaba421d5aba0c382ab88af14ab8441fdab6bf90cab6b5dfeab5d34eeab2b21fcab2278a7ab1da8b8ab156619
  | 6, 2, 2 => 0xb53d7d3eb53a8622b525d5f0b504aa09b4f129a3b47b5ee7b44ed1afb44cedb9b43e8b35b439183ab436dd71b401c3a4b3d85cffb3b71cf4b3b48462b390fed4b38f7bb2b37b4835b376c787b374180fb361c019b33f1278b321f4a6b3088335b2bbaafbb2b6aad2b295d403b2923bd4b285b49fb2838605b28238b4b27585c3b26cff91b25ddc33b259b662b2542df4b22ec5a1b21220b2b204fbf0b1fc6925b1f2113bb1e9eafab1e9b5b6b1e25e74b1c2e282b18696b7b179e9e5b166cd5eb15495dab14083b4b10265c0b0e9a8fbb0d9a29ab0c3671eb0be4832b0ba405ab0ae6a69b0ab16aeb0974fb6b0950906b0934395b08fbbbeb07beae3b0759977
  | 6, 2, 3 => 0xba79e9f8ba641fa3ba446d19ba4126fbba038e85b9f4dae8b9f4598eb9ecd53ab9e72dd0b9c74ff8b9b21c74b9b1fda5b9aaa669b9a5ebfdb9a2777fb991cd0eb98d5ca5b98d26e1b9489971b8dd897bb8dad01fb8bbfbeab8ad6378b89b8bf1b8999cebb896b666b8775945b86e3414b86e14bbb86db3f6b86c5c0fb817e766b80839a9b807a491b7f4b08db7e87d55b7cf74dfb7cdcc56b7cd9502b7c8935db7beb817b7b9d683b77fe2cdb77f5240b77735eab7642525b75ad791b7579b68b74b8477b6ea5733b6e43cb3b6d013cab6b7c2afb6ab4d20b6a79a01b67c7219b640282fb63ff0dbb611bd60b5f7bde7b5a572d6b592a8f7b56f7debb546b2db
  | 6, 2, 4 => 0xbfa60b78bf9a8bbdbf930191bf930138bf87420cbf804ef5bf7e5a37bf5cb300bf521356bf4c2498bf4b9c34bf3bb561bf355560bf3482a8bf2ec5fabf1506eebf06c8c2beff761fbef94249bee5b2bfbed7d129bebd306dbeba7f0fbeb009a3be709cddbe6647e1be419e3bbe298d5ebe074e3ebdfbef12bdb1c107bda4ce71bd9f9862bd9c3bf9bd97c141bd91a9fbbd84df64bd7d6da2bd6b95fbbd4b0261bd4643b7bd43745fbd0f265abcf7e73ebcc1d38dbcc19f76bc7a7a85bc594fabbc21a21cbbfceb65bbf66c0fbbc0ef35bbc035f2bbb853acbba4c387bba4a9dfbb868991bb6f7f44bb183d86bae3bd8bbadb5e0dbaba2aebbab1a863baa9aae1
  | 6, 2, 5 => 0xc438ba4bc41b91e9c4110f6ec3f5a13fc3d2f4c1c3d1618ac3c8e118c3a4d6bcc3a47432c387a3eac3855e8bc3843420c3654ddcc34a3527c331c549c308c353c2fba6e9c2f5f126c2f2ee76c2eb6243c2e2101bc2dfe0d7c2cc0715c2c8d679c2bef24fc2b584d3c2ab9e88c2a8aa95c294e973c29110d9c2698239c244a6e8c2310ccbc213ba8ac2080225c20694a6c1d7d91fc1cf6efac1b618dbc1aaf281c1959ab8c187b882c185a7c0c16f0d72c164192dc14cc5d2c1200a1dc10e6725c1007ea9c0d3a7fdc0c296dfc0b1ee5ec0a11a2ac09ec14ec09b08f0c091b793c04b91dbc020857cc00edf25bfe7d2d7bfe136bfbfbb83e3bfafd840bfab31d1
  | 6, 2, 6 => 0xcabd8109caa82e88ca9f8108ca94a781ca700942ca6fd1eeca6d24b3ca6ae775ca650d6bca5f7d1aca545177ca545027ca3668ecca25ce5cc9fa2aa4c9c9e159c99ba85ec99b710ac993acf6c98f83fec97aab0bc92127c3c91a4702c8e2b30fc8cc3a88c8c2289cc8ad5b8ac8981af6c81c4434c810936ac7d6df16c7bbf857c773b6cbc73dc1f3c735d324c727aeb8c6ea3211c6d29c10c6c84338c680ba45c67d88e5c66082dec63d1c92c6300580c6213656c600d7d3c5ee9120c5dffcf6c5d5f418c5b1d7c0c5a0faf9c59ebf38c58ab1bac57c60c4c56dbcbdc56d7415c555da5ac545f8c4c51d3277c4ff1092c4e69d36c4887b70c449771fc4493fcb
  | 6, 2, 7 => 0xd03855a4d0381e50d02fffe3d01b1128cfecbe67cfbd89a7cf9e74d0cf93b541cf77596dcf7142afcf6fe6f6cf4926a0cf40b066cf14abe4cf05154dceebdf71ced1ae22cec35d1fceaf2fbace8c5438ce6e61b0ce5f9ac5ce553748ce49d998ce3b653cce244052ce027d30cdd8af7ccdd62814cdc7dbebcda30e66cd8d1325cd7c70accd7b86bdcd76f874cd600679cd599ce9cd364fc1cd237988cceae222ccc0e5d3cca904dccc8c70b9cc7deab3cc6e2b75cc5f377dcc3b91aecc0b3454cbe4f41ccbdd7cc6cbc7474acbb784f2cba8e752cb940638cb909f89cb8c3020cb85cb30cb762091cb74b187cb74855ccb736795cb1b4107cacec1c2caca8bc6
  | 6, 2, 8 => 0xd590de6cd57a9884d573fac5d56ca389d56116ded54a8444d549dc0ed542644dd524388ad517009ed4f6a393d4f34484d4d18a07d4aded87d49b2cccd48b0d11d455b659d4508825d4468d68d4281d43d426750bd406873cd3daabc9d3d2a69dd3cce6ebd3c3dc10d3634ce5d3558a66d345ff9fd2fde564d2efec26d2cc18aed2b28dc9d274d7cad2717f4ed26f0c9fd24dd590d248fcfcd234663cd21a7ea6d2065373d1fde985d1f141ccd1eda575d1cf7975d1cba294d1b25cc5d1a0f2a9d19d1e6ad1809e8dd1749c18d170e6ded15c529ad15998ded12f7fd3d109a183d1071eb7d0fb1891d0f935f0d0d93097d0ad3aefd0895a31d06641eed0661878
  | 6, 2, 9 => 0xda0c8fbada094b07d9f79a31d9e55657d9c0e9a3d9b50e98d9b0bed1d9a7ace3d9a7ac6ad989bb04d987c0ced98426dcd9794de7d96a6542d93fe7b6d91e64b2d915b088d9118545d903ebead903d74ed8e6e406d894a45cd8946d08d88ad28bd886d076d8594362d8468f70d8438b2cd8421d65d825abd1d814e030d811495ed7f61bfed7f003f9d7e6253cd7dd1302d7d364e3d7c347ded7b03359d7a009d4d79fb48fd797c5d7d77d17ddd77bacaad77750d8d76b207dd74bbfb7d733c33bd6b75e3cd6936778d67cc66cd67a962ad626d7dfd6170248d5fc1295d5bc38ead5ba3aafd5ae8284d5ac0f92d5aa65d4d5a68cd3d595ca20d5936146d59329f2
  | 6, 2, 10 => 0xde9a74a2de81ce1cde5d2e0ade4ecccbde1a84b3de150e96de138333de095d2bddfeeb22ddcf84ffddb00e18dd94d752dd6c5500dd673dd9dd516a8edd2d6f2edcf2d179dcbbb951dcbb7a44dcae5b13dc922ba6dc8493ffdc7b1fb5dc6f60d5dc4c51bbdc3637e9dc33cf77dc257dffdc0e5888dc0a27c0dbfaf2f3dbdb3917dbd507d2dbd41ca9dbcae43bdbc4ca2fdbb41b35dbb1b54edbab9a57db836982db7f6c1adb5fdec6db5578a3db554145db4f21fedb4574abdb396b25db0d3499dafa27b3dadd8025dacd110bdacba9d9dab8d216daacd66bdaa3079eda953805da93e25fda9354aada6c6393da5d4035da49bc8bda2545a7da23a02eda239ab1
  | 6, 2, 11 => 0xe2f90466e2f4e72be2f4ac7ae2f0d19ee2eae844e2e789eae2c844d0e29fa48be29186d0e289eb1ce27ba6e0e2791ba4e274e0f6e26541fee248831de2331453e20e3eb0e20ae82be20106c4e1eb5c52e1ab176fe180a09de176ff1ce16ae4c6e1593fdfe13d8b3ee13962c9e135bb26e13142d2e1109c0ce10bdc03e1071d16e1028af4e100e7cbe0e7c455e0d5f53ce0d365a5e0d0d9a8e0cb3629e0bb86a8e0b8ea21e096f3f1e06d9816e051ba1ee0436b75e03915e9dff68499dff64028dfe57429dfdb1052dfbf3bfadf91b1b6df716ca7df6b9d2edf37dbb6df2ee664df29a551df21874bdedecaabded6ddcfdec26655debff79cdeb2382fdea6e9f0
  | 6, 2, 12 => 0xe83b3040e82020d2e820048ae7ddf907e7cc7220e7ca4a44e7ca179ce7bb4fabe7b4a341e7b3a8b4e7b29c09e7a2e7bde777ebe2e7345330e6fa33ade68ab4f5e670098be67000dfe665abe3e64cb559e64bc066e6483286e6398ccde619d54de609b5f5e5fd76c7e5f8298ce5e89d01e5a3ed1de5a127fde556bb4be5527dafe510d207e4ebbf44e4e46808e4e2a0f2e4d736e4e4be580de49849e7e4905bc7e48dc5b1e47d65f2e4783415e475aefbe46f58aae46d6d70e455d498e4455c77e426770ee4153285e3ff758ae3c05337e3be274fe3ba1e2de3b451fbe3b0ef63e38e9314e36bf662e35573f3e350b3eae33b7bf7e339b7a4e31b55f5e3012848
  | 6, 2, 13 => 0xed9ccb72ed8818e5ed87ba48ed778377ed76afa1ed5bbf05ed1e2bd4ed0f0752ecdf0258ecd1fdb3eccfbf35ecc15b71ecb7e2f9ec8f5ed2ec8d56b1ec81ff7dec5b4511ec3c6bc8ec32e2adebfc587eebeae1ccebc8451aebad6141eba42b85eb88da27eb861d07eb77a4adeb66abb2eb37481beb3710c7eb262e10ead1c97beacab767eab43a95ea86eb98ea813b13ea650152ea63cad7ea586a91ea547bf0ea4c13dfea3dab50ea37755eea2eccefea2a4f01ea002792e9dce1ffe98d918ae9850bc2e9355435e92a5b69e9265b81e91c65f1e8fbeb5be8f9b8e1e8ce867be8cb5897e8ad4dace8a96c3fe86f4fd2e861fddce85ecea3e852d1fae84e21ea
  | 6, 2, 14 => 0xf2a98592f299fa08f296b84ef29036e0f279937af2581954f202922af1e7a5e6f174b3caf1415c34f12a50faf116bc43f10ef983f10cd143f0d963ebf0d31c82f0d18cbff0d115e5f0cb9e8af0a3aa6ff0977ef8f05c3756f0550d8cf03dc963f02711b4f01206ebf01010acf00ff76cefde26a0efd83260efa0133eef9e6deaef80fe2eef806461ef7f1b00ef589cbfef520d60ef3fd147ef34b60cef26518eef13e665ef068f33eeff3c6ceeeeaddfeee3c5b0eedfe56aeec1cb5eeeb24251ee9b1ac6ee72a404ee6fbab7ee6c6275ee6a8565ee547844ee4ebb23ee37a13cee07c13dee003bd5edf8f17cede15024eddb7c2bedb2d269edaf205fedaebdaf
  | 6, 2, 15 => 0xf7132739f70a5883f6f7a97ef6e6f294f6dc56b4f6d68f4bf6bc24b5f6bb6864f6ba5dc9f6a062f7f693334ff68fbb1bf68fb43af6842085f67effd4f644bbecf63b0092f63ac93ef63632ecf61dab74f610fdaef6086274f6044f99f5fa0bf1f5f7434cf5d966e3f5c63c86f5c32902f5bb328ef56fa9cef566685af54bab5ff51711ecf50e6af9f4ef9dadf4e4657ef4e42e2af4e18e33f4dbacd1f4c5809cf4879c6af46957b9f441b07ff4076e9af3fb1676f3fa7a5ef3e71d29f3e4aea3f3dcb6e0f3d2352ef38f4717f373e95ef3675171f34926eef3411f6df338be27f337ca03f328e230f3103bd5f30eb3f8f2f9ea16f2e33a50f2b57c12f2adf044
  | 6, 3, 0 => 0xfc05eb3efbfe3cedfbecc380fbc52626fbbdd9b1fb9b5925fb78b716fb78aa0efb6e1aaefb6df985fb5c5b95fb4c5c10fb375b3cfb1b273dfae4aec1facec038fac1a5e6fabb7182faba1571faad5171fa9e374ffa45b903fa36f7a9fa3337d6fa245732f9e5b48df9ddbd22f9d10910f9c2fc94f9b061d6f9a0d01af99057d7f98bd80ef957ff20f9521164f938d385f92f6b3af9041f9ef8fca82cf8d36ba2f8c8f86cf8abda4cf879bac3f8766369f8753d8af86f0c2df85b5e18f848bc92f847b7cdf81ef46af81c7b23f7fb6d34f7dd51a1f7dc0ed0f7a0dca6f78014c9f768b8e2f7684c55f7514984f7502d6ef74c5585f7401468f7347594f7284c8f
  | 6, 3, 1 => 0xffe73057ffd689bfffc4962cffbaeaf9ff8d02b3ff76cb8aff54aafdff315e49ff2c99a4ff0adce0fea5a92cfe8b4059fe7a78e5fe79fa2cfe7224aafe6cfbccfe5109e9fe1dafa6fe19c5fefdff129ffde90648fddd4353fddd36abfdaba285fda42c1ffd99ebfffd893265fd85cf30fd7ee4d3fd7588a6fd6aa10ffd56de54fd494010fd4697a2fd192f7ffce5db8afce4ee83fcc06b44fcbd5938fc91b52cfc868f80fc7cf88cfc62bfb1fc5f9898fc43d5b1fc34c6bffc28745e
  | 7, 0, 0 => 0xc55389a0c0ca7d30bc067500bbd8b510bb053650ba44d110b6fe7120b008c4a0aea25070adae1770aa0a05a0a90ead20a7b0ae20a64a6000a012f3c09e30e97096a56730954e07d0938c6cb092cce5808e7285708deb08b08d2c9a708a6bc040886cc65082253ee0818063c0805c8d507f5a42a07aec808079420fa078dad01078cc9be0786d1e907409d4006e03ce606b19c31067b8f5f064c861e060bdc020601ecbb05757e37051cb9fc051686d204a9a14f04a60469049b64ff045f64580402b35503ead7a003da9d1903ca483d03c7041b037fda3703707a69035a9d0902b5dbaf019a4a560195223d018dbf5b012ade660115c52200e94fcf0014eeeb
  | 7, 0, 1 => 0x1c0483b61bf9de601bc4f5091ae92d301ae8d57a1ae47bb51ad6451a1ac3fcc41a8ba4991a64618b1a5b4bd51a043a6017c55978177fc8631766e4cd16c12f60168f7edf166b18a21654139a1653dc46162f7d701625814416076f6515d7dae915877ce7153deda515248740139beb44138938a113792d2a136e073d1352993012c8f4d012c5a62212a81e0a129445ba12809f151264f33b126439f8125e2b0e1253d967120394ea1191de871134b83711094d7f10f25754101c86300fcd3c210fc97b9e0fbebd030f7871ac0f296ff30f13a31a0ed395850ebee1f70ea4ba340e93d26d0df78d8e0df75a340dba28b00d59afdd0d4dd7520d1bfd280cd317c4
  | 7, 0, 2 => 0x2adb9cdf2ac86e152ac1ac7c2aba55402a94693d2a70a6cd2a53fcea29bd7045293412cf28f6800528e4809e28b6e40b285660cb282bcee627fd47f327ada58927a77bbf276a13ad2704f52e2683624b25f1ef8625e2fbc525b183332562a3d8250b8b3224fea4a724e7639d24df87e524a1b68c249199182479b9b62437b942241915c3240a0943239abd2723275f6922d3f1db22b123f2228abeac22350989221a6a22220574eb21c597b121b08ea8218990f0212b2e7d20d87a7620b5300c209e2eaa207909782022b2e21ffcb99f1fd940a61f86f56c1f4bb9871ee6e2c31e4a36ad1e03f1131de3cb9f1d7412601d5c8eeb1d028f931c62bb221c16c62f
  | 7, 0, 3 => 0x34e3ed0334b1207c34a8a21334758b78343e405d343206ec342f00353403f3d633d5c2d033c4a51933c38783339eebd633583b2b332a688632f3d3b332dff66032c45ab532ae2bc632a39d68324860a231ee5d4631d245b631b0b3593168dbde31684dbe315499223107c4f230ce097f30940d9c308ff4443057ce08302bc4d42fd8f9c32fbdc85f2fb9b48e2fa2537f2f8d6dcf2f452d132f29faf62f18b68d2f0fc13b2f04c0c02ed1d8932e4455a92e38348b2e30dd4f2de4d6a52ddb3b7f2daabe522da087422d9930062d9199232d407b582d1972e02d0af01a2cbddd682cace8f42c47a1f12c404ab52bede0142be64c1c2b9316b02b5dac0b2b122414
  | 7, 0, 4 => 0x44abc5434482c312436e9beb435dcf8e431288b542d7f81642958bd3426d6b074250cfc9421ed39641aa52f3419bb26c40dcd68440d2f122402d1ee23f3a51e63ebb55d73eb3393a3d3392703cc59dd03ca8f7393c9be5273c91bc9b3c764faf3c6346253c35e35c3c2e10a93bd54cad3bb93b4d3b8d75013b8c79613b42ffd63b3ef8103b34f7e43b15f9413b0be2973ae9607d3ab3435e3a64573d3a61fce23a3c0e9139dee27a39bd0a61392e00d93917cec83908516538b8ce2a38a192bf3861266c377e38273778327a37413c51372da38136dd19ef36747f33361f0f4b3607e9f935e8c2af35d1e50435cda95735cd654d359c94cc3581543a3548cdc5
  | 7, 0, 5 => 0x54afc41753ed441653dc874e53d9f2f35335de6f53161cc45300d51852e31a4d52c4473e52a920745257ab1b522d5e21521793cc52149636520eb96951e9f7d6516af910512672d15110cb0d507f6f57507ac8e84fdff5664f7d05694f5d7a704f5484c14f415fd44f3c99164e73a30d4e6889474e1caefb4e05807b4d468c0c4d3686824ccd5a274c75fd8f4c75aefb4bfded2c4bdfea8f4bc0a8944aa3c0eb4a9ee61d4a78742e4a75b08b4a3e47354954bca5492f3fda48417280483f388b480e936447d3354447c6ed54477a8723476719cc470fe4be46f43bc846ec43b346cb15ba461fdae445f6116645e4fa2845d69b624519fad744df3ad944b242ee
  | 7, 0, 6 => 0x62566e2d622afb456228fc4e61eb79bd61e0c4bc61a7c29b61809d09617a58c7612346466115d27d60dc888560400159603a204760393150603548aa5fe92fcb5fcac84a5fac64f65f671f7c5f5b96f85f14b7ad5e57956d5e50e5315e4761fc5e4642165e43ad455e3ed3a55e320dd35e06f5a95e0672515df634e95dbbd25c5d7070f25d6919b65d64cf0e5ccc5c6e5cc175245c35dce75c18b4855c0e320a5b7a82375b6f2b775b36a3175aaf14d35a82d87d5997e744598d12c9590039fb58f1cb30587bdeeb5803cbb957a754aa5761e627572174995719f91056e4741a56b2ea4856215f3555e5399455a013685587ffb2553fb600551d0e40550357da
  | 7, 0, 7 => 0x7288d2fb72774099720b3a3171e9c3ad71e64498718d364c71689804715e4b2770c85cdd70462e0b7027dc9d6f1982736f122b376f105bba6eca79bc6eb43be26e3d58d16ded48ac6ddf70a06d769da46d6f46686d6d9b486d5e397a6d419ffb6ceabc956c8239026c6bced76bf880ea6bd7ce656bc7ba536b6897496b62ebc16ad5ab5e6ab1598d6a84a5af690962c768aed485688608be68466bba67bb7aa16705080566d132736639852a661cd27e65e697b565a2a43d6583047465574ccb6556db5065279f9a64e09fd964bf9f82649526c664810a2c63fe10af63e01fa563dcf5a8638952bc6366ba31635aaa646322fa0c631d646462a161276295b0ab
  | 7, 0, 8 => 0x7ed9e3a77e6f06f37e14e0587df2d5067dd5231d7d5776897d2e6b437d27c31d7d07b5647c7e403b7c71fb897c183e497b96344e7b117b577afcc0e57af191f07aedf43a7ac2dd7d7aad87e77a5edadc7a5783a079d1094379c35b07798d9dcc79872dde78ef809578c3eb8478b2ccfa78854966781b1fb177feb8f077f48f9577969b447786c5a7777f04bc773875d77710c84d76c23a60769d632376738434763e4aa6763dfa22762a1bad761201e07610a5cf76018e0175f6ed4d75dff7217569e0b8753c44eb748736de7410fb6773aa5926738d0bad73609bbb7351fd927329ae8a7310beca72f76d0472a35c417296a4c67293c836728b05f272891786
  | 7, 0, 9 => 0x8c732e498b36d7d98b34ec9f8a9733548a3d09ce8a2787e989a5f4cf899e13228968bb87895a38c18928f3e088e6acdb88d023ab88af0667883d28bb883594c387f739a087447a5c870a605586974db6866466f58600e1be85bfe7c88564331085394885853746a48512986c84c9462284c641d084aa85e284440d3984295a0584141db08412d8998398aa6a83900550836f1cbe83253a2a8317398e83073db282b9f3488249a6248236038e8211555681f2655f81d886f3816f74168133fdd380dda81a806b314d8033e122802c89e68028a7ba7faf7c817f9a5fce7f7263ad7f6c097e7f5690327f4f7a407f3cd0ce7f3875377f233a827f20d89b7eef25ec
  | 7, 0, 10 => 0x9a79352c9a4e6cb79a3514ef9a085de299c30e1399b6bf6e99ae47a299a10fb6997e919f98d6505d98d4159498c53b41985dda1d9805203c97b1096e9775e50997696fbb975b2b3e96d7e4a896d183d296cbfdc49675d278963e852596355e17961bd4ba96096eda95fc353b95ac80a895655a5695579a0c952efb6f94d81e3094b67dbd94930cc1948f893293b75a8b9367fb4b93497eac933a722c92fa05d992df18e692d8462091e40bbd91df505491da1bbe91d09ce191c37c5a918dc14f90b52055908c7a7e907a88e08fba72818f2f3f078f09a98f8ee4a15d8e7c22708e408cd98e1c36808e197f5d8d1434888ceb47988cd582558c8b48958c87dcfc
  | 7, 0, 11 => 0xa6389ab3a60f9b8ca5be8d95a5862cc2a5402f0ba539ca68a537c58aa495b5e4a43d9e54a400a382a3fb8a1aa3f52929a3e18965a3ae315ca3a11d12a36fa7c1a36ea946a364c38ea363dcd1a31a5e61a298d822a28132f7a271500da2243c9ca2105f49a20af780a1f4c39ea11ec62fa0e11c42a0beda3fa0a0afefa08db2dea08a7bc3a085020ba05d6e159fbbd6cd9f80c5d49f2dec549eeace0f9ed2bc689ec724a59e402a249df8a08e9db6929b9d5d5e459d1797c59d0ba4689cf2fa2e9cddef799cd0f02b9ccf39f89cc998ef9c9083d89c892c9c9c7fea7c9c6049219c1e0cdf9b7099bd9b6942819b4aa1f99b3bfc359b2ba3c09b27052b9b0a258c
  | 7, 0, 12 => 0xb6df9e91b6c1869db6ab4d20b61cac9cb5dedcc3b5db2249b59a567cb592ff40b568a14cb55043cdb51bb7eab4b8936db4579bacb3e2c249b3e2abd7b370bd40b349c9dab2f7d8c4b2de6fa0b29f04d4b2430936b226ebebb1fac594b1a8118db17df31cb0dabbdcb0ae6a69afb5edadaf5d87cbaf560c5eaece4389aeafc31cae8b0317ae87b6a7ae7dea22ae5157b3ae2cbc21add226aaad93c5f0ad7feb32ac23f424ac03d87dabdb2db5abd46f54abd30b47abcc4e10ab9393dbab8be1bdaa821fcbaa6bf7a2aa41ba8aa9da3f41a9ca9d33a9bbd380a8c0da85a8bf6a45a825db2ea7eb0961a7b2805ba790c677a77f483ea746f4dda739807ea6d695c4
  | 7, 0, 13 => 0xc1e6c149c181c650c15dc70ac13f2252c0fb061ac0d3a7fdc0bb2c97c0ac7173c08d5f76c05d04e6c02852c5c0282519c014c42abff13573bfafd840bfab31d1bfa16faabf87420cbebbded9beb235e9beaadeadbe8de359be10126fbdc9a16ebdc7e9d5bd5c97c3bd35e964bd2a0280bd232f13bd1bb446bcd8f09dbcaaefb6bc51573bbc17e209bbfbad9dbbbc25b3bb914393bb89ec57bb640054baf1117dba81567aba687bc6ba403638ba0b1b03b9d6389db9b417b5b9aa8293b9a8dd17b9941ae2b9710610b94c6bacb9451470b8ccdf0ab8c596f7b885258eb87da64cb869e6e3b81ea8fdb81a29dab7f13613b780e957b75933e6b752f962b6e2dbe9
  | 7, 0, 14 => 0xcbed0175cb82da75cb762091cb6170e5cb5fa461cb26e6b7caae7991ca9f9460ca8ca178ca670c00ca5c7a42ca08d71fc986a91ec97129d6c962cfc9c93908c9c90a92cbc8e2949ac8df103fc8a7b581c88e7ffcc8883527c873b546c847c991c830a2e4c8184485c7fd3a98c7f03691c7daa8efc7d6efc7c7b7dff0c7b12c49c76e8ed8c73fc799c6d04c76c69cfc64c69a2df4c6924f10c6434417c614dd03c5f40ff9c5c2cf23c5add42fc59fc317c58bd3cac56b3836c5578c27c552a3b2c4d9734bc4d38aedc495b461c43b918fc3e8eefbc3d40a0bc37aa59cc33ab641c2c26200c2b7bcd6c2a1dccdc26c1b25c25da506c237e4d5c2283452c1f4b027
  | 7, 0, 15 => 0xdbd7c101db2fba9fdb2158a8dab60ed4da9354aada5d4035da4ac3b4da333f3bd9ef2578d9e1c276d9c24684d98cd5d0d9693e6ed8946d08d859596cd7f003f9d7b671a7d6ebe38ad6b83067d6ac53f7d6a63279d63a979dd6334061d569ee13d52981c0d4508825d44e0197d40997a5d3f0086bd3e21fccd3db43f8d3d26f49d3c58fafd3af9c18d333c681d2ee6aadd2a4f960d28fb1fdd246cd3cd1d28dbcd19b706ad0d12c33d08ebe23d07944a7cff10805cfb42895ceaf4ce0cead2923ce6e61b0ce4c838bce452096ce04b443cddd940fcdad93cecd814e1acd45e6c6cd36db3acce4ca28ccc0e5d3cca4199ecc9537f7cc633ceccc4fd42ccc171bed
  | 7, 1, 0 => 0xea076627e9b57cdde99a9cf3e995b181e93e3e16e83ffa92e835cdb1e81fe97ee7df7d2be7d9e951e7674171e74b889ae70e86e7e70b1c47e6f0f64ce6bf9310e6af6da5e691704de676d090e6751308e665abe3e5ed5bc9e5eb322ce5cdcc0ce5b12509e535f582e5275636e4fe4f0ee4dcd802e4ac1e65e49a49a1e459dd4ee3c9bd3ae3c265fee385c77ce38133cfe339f333e2fdb1c9e2dac20fe2b98eede2b0c020e1d59c9fe1d361c6e0fa0935e0e449c9e0da3421e0bc2888e09900ede0636657e05bd557e04c9c80e04273f4dfd7fb62df69f2a6df073fd7def3b72fde7424c1ddf8e5addd6dc1badd6c5500dd4b30d7dcf1e5cedcc88621dc48d369
  | 7, 1, 1 => 0xf458e9d3f42a417bf3f6aab9f3747622f3434182f302d52ff3000482f2e33a50f2c51b1ff2b05bd3f20ec476f1e56994f1e2eb14f17a0f0df178b4a9f1476f17f104dfc1f0cb9e8af0ba7efef06b83ecf0266654f022306bf00ff76cefe4addaefb45431efaea65cef9b9a36ef644a0bef5cf2cfef50ed8cef353726ef16f913ef13445ceec34454ee547844ee335464ee003bd5edeefe8eededf522edeb318cedc3fc67edbe13c2ed9e233aed6d20bfed233defed0573feecd1fdb3ecb96ebcec87df72ec4a194eec381e4dec09bb28ebdedf6aeb77a4adeb4df9adeb33ea04eb17d125eafef8bfeada5674eacab767eac09c17ea8fd580ea21fad9ea11e8a2
  | 7, 1, 2 => 0xfffd7a03ffeada8cffb56e8cffad983cfe5fa7f0fe3be377fe2dd091fdfda2fbfdeba19afdeb55affd7588a6fd6fa028fd63aff2fd49e846fd15d076fcdcfb85fc9dff37fc71bbf2fc43d5b1fc05eb3efbd17ab0fbad62b7fba54275fb9deb39fb3a16b6fac2bdacfab1f1cbfa449cf3fa43f49efa16e4aafa10c679f9d10282f948dbf8f9411386f92f6b3af89cff02f8992470f83a81cef7ff7f38f78813ddf74b33d1f7401468f6d0f2b2f6c6d41df6979cfff674e345f63ac93ef6086274f5f736b1f5d14e29f57945c1f4fe3c22f4a3749df4949bf9
  | 8, 0, 0 => 0xf6448498f6041845d9a7758fd8946d08d3d26f49c88d16e0b6e4055f87abc8f887141baf85bb365e843540e96107b5675518d6e248d7de783d3d51a72fae2c0a1825ca561504d80012c000190f0deae9
  | _, _, _ => 0
def CV : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x414c020f0018c5150830200000000c010d00000430c820700000414c020f00000424c02090010c3110030000000430c42070018c51508302000004308120a000005350820300000424c020f
  | 4, 0, 0 => 0x18c515003010000054080202001894008030000000001041080010c31100300000000000000b0000053041201000002108020c000000000001100000000c010d0000043100200000005350820300000000c010a000005010920000000000c010f0018c51508302000004308120d0000000000012000000000000a0000000104108000005244020300000524402030010c31100302000000000000f0018c51508302000000000001100000000c010f000000000000f00000000401050000000000008000000000000b0000053105201
  | 4, 0, 1 => 0x32084210000004210420600000000c010f000000008011500000000c010500000000c410100000000c01050018c42508300001854008030000000414c020f0000043081205000000000000b001885350030200000430c4207000002108020c00000001081030018c51508302000004308120a000000008110a00000430812050000053041201000000000000b00190324c43010018c204c43010000000000012000003208020c00000000c010500000310c0201000000000000b000000000000b000000000000b0000000104104
  | 4, 0, 2 => 0xb000005310920100000430c820700000000c010f000000000000b00185540c030000000414c020f00000000c010f001905244130000000515002000000000000008000c44010c30000000424c020f000003208020c000000000000b000003110020000000431042060010c311003020018c515083000000000000001000000000000b000003208020c00000000c410000000430c4200000003110c2010010c31100300000000000000b0000052440203000003208420c0010c31100300000004310420600000430c8207
  | 4, 0, 3 => 0x32084210000004308120500000500c9200000000008410800190534853000010c31100302000000000000800000430c42010010c3110030000000000c01050000000084108000004308120500000001081030010c311003020018c54485300000005041220000000414c020f000000010010000190300c43010018853500302000000000001100000000000120000000000008000003110020000190500c93007210d43100400000000004010a00000000000110018c5150830200000515082000018c204c4301000000000000b
  | 4, 0, 4 => 0xc9320c4300000000000000b001885350030200189540c0301000000000000b000000000001173109421004000000043100200000000004010a000000010410400189540c0300000000000001100000430c42000018c425083020000054080202000000010c1070010c31100302000000000000f000000000001100000000c010f00000000c01050018c1048430100000310c02010010c3110030000000000841080018c52441300
  | 5, 0, 0 => 0x5000000000000e00000001001000000000040103000000001210000000001041040000000100100000005310920000000000c010f000000000000b00000525002000000000100100001884350c3000000000000011000000004010a00000000c010f00184544c830000000430c4201001902150030000000000c010600000431002020000052440204000000004010a000000004010500000430c420000000000c010a0018c5150830000000000000020000000000005000000004110100000000000010000052440203
  | 5, 0, 1 => 0x1854210030000000514c0200000000000000800000000c9103000004010c20000000430c420100000000c9103000000010010200000000000020010c3210030000000000c010a0018c54481300000000000000500000000c41000000000000011000005210520000000000c910300190504c8300001840590830000000000000050000000100100000000000000500000000c010a00000000401060018854441300000000008110900000430c4201001805250c300000005310920000185540c8300000000000000b0000000000004
  | 5, 0, 2 => 0x10000005244020300180058c8300000005140e2000000053105200001893108430000188434c430000000534122000018503900300000003208420c000000000000600000535082030010c420c830000000000c411200000504c4201000000000000f00000000c9103000000000000f000000000000500000000c010a00000001001000000053105200000000000000700000000000000000000100102000005304120100000000c41000000000000009001903250030000000000000110000000000003000000000000b
  | 5, 0, 3 => 0x6100000002148420000000000000070000000000002000005110920200000540c9200000000000000b00000001041080000000100100000000004010600000430c42010000052105202000000004010500000510c120400000504c8200000003110020200000000c010a000000000000f00000000c0105000000000000b0000000100103000005150820200000000c010f000000010c100000005308520200000000c910300000000c010f000005400a20000000515002000000000000007000000000000b0000000000000
  | 5, 0, 4 => 0x8000000004110100000000c010a00000540c920200000000c010f000003208020c00000000000070000050105202000000000000b0000000000012000000000000200000000c010500000000000110010c3110030000000431042060000051508202000000000a1000018c51508300000004310420600000430c42020000000000000000000010010300000000411010019052441300000000000000f0018c51508300000000000000000185540c83000000000000012000003110020100000001041040018c42508300
  | 5, 0, 5 => 0x540c920200000001081030000051508201000c44010c30000000504c420000000000c41000000000000000000000000000500000540c920000000000000050000043104206001884350c300000005210d200000000000000e0000000000007000003208021000000000000110000051109201000004310020200000000c010d00000531092020000000000010000000010010000189540c43000000000000009000000000000700000000c0105000000000000200000204c4201000005140a200000005210d2020000000000011
  | 5, 0, 6 => 0x500000311002000000000000001000000000000000000000000070000000100103000000000000500000540c920000000001041040000000000003000000000000b000000000000a00000430c420000000540c020100000500c92000000000000005000000000001300000510c1203000000004010500000000c4100000000000000b000000000000e000005310920000000510c9200000000000001200000524c02010000000000000000000000a1000000000000011000000000000800000000c4100000000000000b
  | 5, 0, 7 => 0x5010520000000001041040000000000007001094210030000000310c0201000000000000b00000531052000018853500302000005350820100000000c41070018c544853000000053109201000000000000b0000000000005000000000000700190324c83000000043100202000000000000200000000c0105000000000000100000000c811000000000c4101000003208020c0000000000007000000010c10600000000000090000000084108000000008110500000000000050000000000002000005210d20000000000c4100
  | 5, 0, 8 => 0x30010c32100300000000010c101000000000000b000000000000a0000000000008000004000a2000000052440203000000000000b0000053105201000000000000800000000c0105000004108120500000000000130018d54080300000000000000000145431003000000000000007001805440a300000000000000700000000000080010c3110030000000001041040010c31100300000000010010000000000000070000000085112000005210d2000010c311003000000000000011000000010c10600000000c0105
  | 5, 0, 9 => 0x18c5444130000000001001000000054085202000000000000700000000000080000000105100000004310020000000000401030000000100102000000010810600000000000050000000100101000000000000b001854210030000000500c92000000052440203000004310020200000310c020100000000c010a0000000100100001884350c300000000000000700000001001000000000000008000005344020400000410812050000000000005000000000000b0000000100104000000008110500000001041040000000000013
  | 5, 0, 10 => 0x120000000104104000000010410400000001001000000000000007000005308520200000000000030018d200c4300001915308430000000531092020000000000012000005010920000000000000020000000104108000000000000700000000000080000000000008000000000000c00000324c4200000000000000b000000000000b000000000001400000000c010d00000000c0105000005210520200000000c010a00000000c410200000000000050000000000014000000000000200000104c42010000000081101
  | 5, 0, 11 => 0x504c820000000000401050000000000008000000000000b000000000000f000005110920200000000c4100000005110920200000540c9202000000000000500000501092000000000000008000000008010200000430c42010018c52441300000000000000200000000c010d00184544c830000000000c010f000003208420c000005440e2000000000000008000000000000f000000000000b00000000c01010000000000013000000010010300000431002000000000000011000004310020200000430c4200000000004010a
  | 5, 0, 12 => 0x10c10000000000000030000000000011000000000000b000000000000b00000430c4201000000008110000190504c83000000000000001000000000000700000000000050000000104104000000000000b0018c42500300000005150820200000001041040000000000001000000000000500000430c420000000001041040000000000008000005310920100000000000080000000100102000005210d2020000010484201000005150820200185039003000000053041201000004310020200000001041040010c31100300
  | 5, 0, 13 => 0x1001040000051508200000000010410200000000000080010c311003000000000000008000005210520000191039003000000000104104000000004010500000000c0105000000004010600000504122000000000000005000000000001100000104c420100000001041040010d4310030000000430c420700000000c4107000000010410800190500c93000010c420c43000000000104104000000010410400000000c410200190325003000010c420c43000000000000007000005041220000000000000110000000000006
  | 5, 0, 14 => 0x1001020000000000001000000000000a000003110c20100000430c420200000001001000018c4250830100000510c120300000000c010500000310c020100000001041040000000000007000000001210000000000c8100000005140e20100000504122000000000104104000000004010500000414c020f00185421003000000000000007000000000000a000000000000300000000000050000000000001000000000000a000000000000300000531052010014d431003000000000000011000000000000500000500c9200
  | 5, 0, 15 => 0xb0000000000005000000000001100000000c010500000000c0105001902150030000000000000070000000104108000000010910100000540c92000000051500200000000000000d0000000000008000000010c107000000000000b0018c4250830000000000c010500000000c910300000540c92010018c425083000019021500300000000008410c0000043108206000000000000700000000401050000000000000000000000000800000000c4100000000000000a000000010910000000001081000000000040105
  | 5, 1, 0 => 0xb000000000000f00000000000050000000000000000000000000f0000000000005000000000001100000000000020000051109201000003110c20000000000401050018503900300000000000000100000504c8202000000000000b00000000c010500000000c410700000104802000000000000011000000000000f0000000000008000005150820100181540c8300000000000000a0000000000007000005300a200000005244020300000000c41020000000000007000000000000d00000000c010500000000c4112
  | 5, 1, 1 => 0x5000000000000500000000c4112000004310420600000531092000000000000002000000000000000000000000100000053081201000000000000b0019032500300001885350030000000540c9201000005150c200000000000000b000000000000e00000000401030000000000007001890590530000000001001000019031500300000000000001100000000000050000000100102000000000000500000000c010500000000000050000000000001000005210520200000000c010f00000504c82020000043100202
  | 5, 1, 2 => 0x540c920000000540c9200000005408520200000204c420100000001041060000000104104000000000000e0000000000013000005244020400000000000070000000000000000000000000700000431042060000051508201000000000000800000000c81070010c420c83000010c311003000000000108100000000004010500000000000090010c420c43000000053500202000000000000f000000000000800000430c4201001845348030000000504c420200000531052020018c51500301000000004010600000320c4202
  | 5, 1, 3 => 0x53041201000000000000b00000000c4101000000000000a001884350c30000000504c4201000000000000b000005310920200000000000110000000104108000005310520100000540802000000000104104000005250020000190324c830000000504c8200000000008410c0000000000007000000000000a000000004010a00185540c8300001815308530000000000c41000010c31100300000000010410800000000c010f00000000000080000053105200000000010010400000000c010a0010c311003000000031100200
  | 5, 1, 4 => 0xc0105000000000001300000540c9202000000004010a0000000104104000004310020000000531092000000000000008000000004010a0000052105200000000000000b0000053109200000000000000f0000000100103000000000000e0000051508200000000000000e0010c3110030000000000000080000053105200000005010520000000540c9200000000000000b00000000801020018c425083000000000080113000000010410600000531092020000000040105000005150820200000000000050000000000013
  | 5, 1, 5 => 0xc41000010c3210030000000000000020000000000013000000000000e000000010010600000000000000000053105202001884350c300000000008010c00000000c910000000431082060000052100200000000000000b000000008010c00000000811050000000100103000000000000b00000000000070000052105202000000010410400000000c0105000000000000900000430c4201000005210520000000000000130000000000003000003100a2000000053085200000005150820200000000c41000000000104104
  | 5, 1, 6 => 0x4010a000000010010600000000411000000000000007000000010410400000540c92020000000104104000000000000b0000000000007001905348530000180544c83000000000000005000005304120100000000c4102000005110920100000001041040000043100202000005210520200000000c0100000000000000b000000000000800000000c010f00000504c420000000000c410000000430c42010000000100102000000000000500000000000110000000000007000000000000000000000811050000000000012
  | 5, 1, 7 => 0x700000000c0105000000010510100000320c42020000051508200000000000001200191530843000000000104104000000010010200000000c410000000500c920000000000000090010c420c8300000000000001200000540c9200000000000000b000000010410600000521052010000000000001000000000000800000511092000000000000008000000004010a000000010410800000000000030000000100104000004310020000000000401050000000104100000000010010100000000000050000031100202
  | 5, 1, 8 => 0xc410200000515082000000000000008000000000000500000000c810c0000053109201000000000001200000000c01010000000000008000003110020200000500c9202000000000000f000000000000c000000000000700000430c420000000531092000018c5150830000000000000090000000104104000000008010c00000000000130000000000000000000000000b00190324c830000000000c010d0000000000000000000008410c00000000c01050010c3110030000000000c81100000000000014000000000000b
  | 5, 1, 9 => 0xe10000000430c4202000000000000f000000000000d0000043081205000000000000b0000000000005000000000000000000204c4200001905348030000000000c010500000320c420000000000c0106000000010010200000500c9202000000010410400000430c420200000430c4202000005308120100000504c820000000000c0106000000004010600000000841080000052105200000000008110500000000c010f00000000000070018c424c43000000000000000000000000000a0018c425083000000000080102
  | 5, 1, 10 => 0x1001000014d43100300000000000000700000000000120010c420c8300000000000000b000000010010200000000c9103000000000000b000005210520000000515082020000053105201000000000000000000000c8107000000000000b0000000000011000003208020c000000000000400000000c010500000510c1203000000000000b000000000000c0000000100100000005140e20000000524402030000000000013000000010810600000000c410000190324c4300000004310420600000000c410000000000c4100
  | 5, 1, 11 => 0x8110a00000000801000000000000002000000008410c000000004010500000104842010000052105201000000000000700000001001040000000104108000005140e200000000000000f000000000001100000000401050000000000007000000000000d00188435003000000053440204000000000000400000430c420000180058c8300000005210d2010000000000000000000000000200000540c920000000510c1203000005110d202000000008110100000320c4202000005140e20200000001081060000000000006
  | 5, 1, 12 => 0x800000000000050000000040105000000000000500000000000050018c5150030100000000000070000000000002000000010410400000540c920000000000000110010c31100300000000000001200185540c8300000000000000b00190300c43010000000040105001912110030000000000c4102000005250c20000000104c4201000000000000b00188544c5300000004108120500000001041080000053500202000000000000e000005010d202000000010c107000000000000b000005310920000000504c4200
  | 5, 1, 13 => 0x10410600000000c010600000000c410200000000000050000000000011000005310920000000000c410200000000c010500000000401050000000100100000000000000f0000051109200000000010c1000010c311003000000054081201000000004010a000000000000b0000051500201000000000000a0010c3110030000000001001030010c31100300000000000001300000510c120400000531052020010c31100300000000000000f0000000081105000003208020c000000000001100000510c120400000000c4102
  | 5, 1, 14 => 0x205002000000051508200000000000000700000540c9200000000000000b000000008011300000430c42010018c425083000000000100102001884350c30000000000c010a000004010c20000180424c430000000320c42000010c31100300000000000000b0000051500200001805440e300000000000001600000000c0105000005110920000000000000090000051508200000000004010a000000000001300000000000080000043100200000005310920100000001001000000000100100000000008010c0000000040103
  | 5, 1, 15 => 0x540c9200000005010d200000000000000000000310c020100000001001030000000104104000000010410400000000c410100000000c8100000000000000b00000000000030000000000010000003208420c0000000000000000000004010a00000000000120014d4310030000000500c9200000000000000a0018453109300000000000000b000004210420600000531092000000000000008000005310520200000000c4101000005110d20000000001091010000000000015000005140e2000000000000000000000000000f
  | 5, 2, 0 => 0x430c4202000005210d20000000000000000000000000008000005310520000190324c830000000000c010500000000401030000000080102000000000000f00000000c4102000000008110100000000000030018c515083000018c425083000000052440203000000010410400000000c010a00000000000100010c3110030000000000000010000000040106000000010010000000000c0105000000000000700190324c8300000000008010c00000000000080000000000007000003110020000000000c510000000430c4201
  | 5, 2, 1 => 0x800000000841100000043100200000000004010300000000000110019031500300000004108120500000000c4102000000000000b00000000c010000000000000090000000000012000005140e2020000000000008000000000000b000000000000e0000000000001001845340a3000018554080300000000000000300000000000070000052105201000000000000b000000000000b000000000000800000000801130000043100200000000000000b0000052440203000000000000b00000000000060000054041201
  | 5, 2, 2 => 0x51500200001890590d3000000043104206000000000000700000000c41000000053041201000005110920000000524c020000000000401050000000000005000000000000e000000010c101000000000000200000000c010f000000010010600000000c01050000000108103000000000000e0018053508300000000000000100000540c9202000000004010500000000000040000000084100000000010410800000000000110000052500201000000010c10000180544c83000000000081101000003208020c0000000000000
  | 5, 2, 3 => 0x70000000000005000000000000100000000c0105000000000000b0000000000007000000000000d00000500c920000000000000100000000104104000000000000b0000050109200000000004010500190324c83000000051508200000000000000b0000000000005000000010010200000000c810c0000031100202000000000000200000531052020010c400c430000000510c12040000000000000000000010c10000000000000090000000000002000000000000f00000000000070000000000008
  | 6, 0, 0 => 0x21020000000000007000000000000e000000000000500000320c420000000430c420000000504c420000000400c92000000000012101000000010010300000000000050000000100104000000000e1000000000012102000000008410100000000000010000000000003000000000a1020000000000001000000010c1060000051109200000000010010600000000c010a000000000610100000000000090000000040105000000000000c00000000000090000000000002000000010c10200000000c91030000000000000
  | 6, 0, 1 => 0xd0000000000002000005010d2000000000000001000004310020000000000000090000000000009000000590c2000000053500200000003250020000000000000030000000000001000005308420000000000c4100000005150820000000000c5100000000000000b000000010010200000000061020000053105200000005310520000000000000070000000000006000000008410200000000c010a0000000100102000004001220000000000000090000000000009000000000000300000001041040000000000003
  | 6, 0, 2 => 0x53100200000000000e100000000000a102000005300a20000000000000070000000000001000000000000d0000000084100000000000000400000001081020000000000003000000010c102000000000000d00000000061010000000100102000000008510000000000000070000000000003000000004010500000000000050000000000003000000004010500000525042000000052500200000000008010c0000000000004000000000a1000000000000001000000010810100000000c410100000000c81010000052105200
  | 6, 0, 3 => 0x10c106000004150020000000000000040000000000007000000000000e0000000104104000000010810300000000c01050000000000003000000010010200000001001020000000000005000000180a200000000000001300000000c01060000000100103000000000a10000000511092000000000109100000000000000c0000000104104000000010510100000530852000000051500200000005210d200000000000000300000001041060000000085101000000000000f0000000000007000000010010400000000c4101
  | 6, 0, 4 => 0x6000000000000700000515082000000000104106000002148420000000510c9201000000000000400000000c4100000000008010200000000000040000000000006000000000000000000000000050000000040100000000000000500000000000060000000002100000000000000e0000000000005000003110c2000000052440200000000000a10000000000000070000000000008000000000000a00000000c0101000000008010200000001081030000000000005000000000000500000001041000000000100100
  | 6, 0, 5 => 0x40012200000000000000900000000c8110000000000000500000000000060000000000005000003108020000000000401060000000000003000000080620000000000801020000000000007000000004010400000310122000000000041101000000000000e000000000e1020000000000004000000000000200000400c42000000000000005000000000000a0000000000009000000004010300000524c4200000000010910100000504c420000000000c410100000000000120000000000004000000000e100000000000000a
  | 6, 0, 6 => 0x40006200000005140e2000000000000004000003100e2000000000000005000004310020000000058c4200000005041220000000000c8101000000000000a00000000000030000000000003000000000000100000001001020000000006101000000000000400000000c010000000001001020000000000003000000000000500000531092010000031012200000000000000400000525002000000000000009000005300a200000000000000d00000000c0106000000000a1010000000081101000000000000b0000000104106
  | 6, 0, 7 => 0x700000000c4102000005110d200000000004010500000000000040000000012101000005310920000000521052000000000000004000000000000500000000000040000000000004000000000000d000000000a10000000058c82000000000000006000000000000e000005110d20000000000c81000000000000008000000000000e00000000c9100000000000000500000000000010000041504200000000010010300000000c410100000000000030000000000013000000000000200000001001000000052101200
  | 6, 0, 8 => 0x40000052105200000005250c200000000000a10100000500c920000000514c0201000000010c10600000540c9201000000000e10200000531092000000000000004000000000000a0000000000007000000000000600000521052000000000000004000005140e200000000000e100000005241220000000521052000000000000005000000000000700000500c9200000005110920000000544c8200000000000000900000000c9102000000000a102000000000000f0000000000001000000000000500000000c0106
  | 6, 0, 9 => 0x1800000000000050000000000003000000000000f00000000000000000000000004000000000a101000005110d2010000000041100000000000000e000005150820000000000000040000000006102000000000000d00000000c41020000000000002000000000000400000500c920000000001091010000000000006000000010010300000000000000000000040106000005140e201000000008110000000521052010000043100200000005210d20000000000c110300000311002010000000100104000000000a102
  | 6, 0, 10 => 0x80000000104106000000000000000000501092000000051508200000000000000d000000000000300000000000030000000108101000000000001200000000c81020000000000009000000010c106000000000a100000000010010100000000401040000000000008000000001210000000000000030000000000003000000010010200000540c9200000000000000500000540c920000000504c42000000000000001000000000000800000000c9102000005310920100000515082000000000100100000000000a100
  | 6, 0, 11 => 0x50412200000004310020000000504c4200000000000000300000001081060000000081104000004000a200000000008510000000000000040000000100100000000080a20000000000000040000000000010000005250c2000000053105201000000000000400000430c420000000000000070000000000005000000000a10000000058c9200000000000000100000000c510000000540c92000000000084102000000000000300000000c8102000005210d201000000000000400000000000040000000000002000005010d200
  | 6, 0, 12 => 0x600000000000040000053109200000000000000d00000000000070000000000005000000010510000000504c82000000000000003000005250020100000514c020100000540c920100000000c0106000000000000300000001001020000000000002000000008010200000000c010000000430c42000000000100103000000000e100000000008010c000000000000e00000430c4200000000000000c000005310920100000000000030000000000000000000010910000000000c11030000000080102000000000a102
  | 6, 0, 13 => 0x5000000008010200000000000040000053105200000000010410400000310c020100000000000030000000000003000000000000400000000000050000000000005000000000000800000000000060000000040103000000010010400000540c920000000000000040000000000002000000000000300000000c9102000005110920000000000c4100000000000a1000000000000005000005140e2000000000000001000003210020000000531052000000000104101000005150820000000310c82000000000000005
  | 6, 0, 14 => 0x81105000000000000e0000000000003000000000000300000531092000000000000004000000000000400000504c42000000053109200000000000000500000515002010000000000002000000000000300000000000090000000000005000004210020000000000000040000051508200000000000000400000000c81010000000100102000000000610000000430c8200000000000000d000000008010000000531092000000000041101000000000e100000000000000d000005308520000000000c010d0000000100102
  | 6, 0, 15 => 0x5000003110820000000000121000000000000003000000000a102000000004010400000000c010200000000000090000000012100000003100a20000000530852000000005884200000000008410c00000000c9103000004250820000000420c82000000000000004000000000000e00000000000080000000100103000000590920000000510c920000000000000080000000000004000000000000900000000c8101000000000210000000000c4102000005310520100000000c010500000400062000000000000005
  | 6, 1, 0 => 0x510c920000000000c4101000000000001000000000000080000000006101000000010c1020000000100106000000000000600000000c4101000000000000500000000000080000000000003000000000000a00000000000060000000000007000000590c200000000381220000000515002010000000100103000000004010300000510c92010000000000003000000010c1020000000000000000000010c102000000000000300000000c4102000005240e2000000000100106000000000000300000000401060000000100100
  | 6, 1, 1 => 0x324c82000000000000007000005210d200000000000000200000000000080000000000007000000000a1020000000000005000000004010600000310802000000000000001000000000a101000005110920000000000801020000000000009000000010c10100000000c010600000000000030000000000003000000000e10200000501052000000000002102000000000000400000000c810100000000000010000000000003000000000000500000001001000000000000007000000000a10000000000000090000000000000
  | 6, 1, 2 => 0x53109200000000000000c000000000000700000515082000000000000000000005110d2000000000104104000000000000800000000c410100000525002000000000000004000005201220000000000c810c00000510c920000000000000040000053484200000005140e200000000010410200000000121020000000040103000000000000400000000000050000000000009000000000000a000000000000d0000000000003000000000000500000510c92000000031080200000000281220000000000000040000000100102
  | 6, 1, 3 => 0x30000052105200000000081220000000000c010100000058c52000000000000005000000001210200000000c8102000000000000300000000000050000000000007000000008110100000000401060000000000005000005440a200000000000000f00000000c01050000000100106000000000a102000000001210100000001041040000000040106000000000000600000000c0106000000000000500000000061000000000080102000002148420000000058c8200000000000000300000000121010000000000014
  | 6, 1, 4 => 0x5350820000000540c82000000031100200000003100a200000000004010500000000c41020000000000004000000010c1000000000000004000000010c1020000051508200000000010910100000000000040000000000003000004000a200000000000000500000001041060000000000000000000001210200000000c81020000000104106000005250c200000005140e200000000000000a000000000001100000000c4102000003100a200000000000000f000000000000600000000c410100000000c41010000000084100
  | 6, 1, 5 => 0x524c42000000000104101000005210d2010000000000005000000000000e00000000000050000000000005000000010810200000000c4101000000000000d00000000000100000000000005000000381220000000000c410100000000c4102000000000000f0000000000006000000000000c000000008010c00000000000090000000108102000005408520000000000000060000000084100000000004010600000540c920000000000000070000000006100000005210d2010000000000005000000000000e000005010d200
  | 6, 1, 6 => 0x10010300000000c41000000000000004000000000000b000000000000700000430c42000000000000005000003100220000000001001020000000000004000000000000700000000000010000000000005000000000000500000501092000000000040105000005140e20000000001051020000000000008000000000000900000310c02010000000000003000000000a10200000058c420000000000000080000000000005000000000a101000000000000b0000000000004000000000000500000310022000000000000008
  | 6, 1, 7 => 0x5310920000000000c910300000540c020100000530062000000000000005000000000000400000000000050000000104106000000010910200000000c0106000005110d200000005210d200000005310520000000000000000000050105200000000000000500000000000130000000000001000000000000400000000000040000000000001000005140e200000000000000d000000001210200000000000080000000000008000000000000300000001081000000000000012000000004010300000000000030000000000003
  | 6, 1, 8 => 0x4310020000000000c810c000000000000500000504c8200000000180e20000000430c420100000000c4102000000000a10200000000000000000000000000000000000000300000000c81000000000000005000000000a1000000000000008000000000000500000000000060000000000006000000010010200000000000050000000081101000000000000e000000010010000000000c8100000005210d2000000000000004000000000000b000000008110100000000000060000000080100000005110920000000540c1200
  | 6, 1, 9 => 0x9000000000000500000531092000000000108100000000000000c000000000e102000000000000e00000000000030000000000008000005150820000000001041040000043100200000000000000400000000000100000000000007000000008510200000000000000000000108103000000004010500000001001000000000000003000000000a1000000000006102000000000000800000000000050000000000003000000000000400000000000050000043100200000000000000f0000053105200000000000000c
  | 6, 1, 10 => 0xa000000000000100000000000070000042100200000000000000200000000c010a00000000000090000000002100000000008410100000000000030000000000001000000180a2000000000000006000000000000e00000000c81000000000000004000000010c10100000540c9200000000000000600000000000100000050109200000005010d20000000540c9200000004310020000000000000050000000000009000000000000000000000000090000000100102000000000000e000000000000400000000c8102
  | 6, 1, 11 => 0x5000000000610100000000c010d000005140e200000000000000a000000000000e00000000000050000000000007000000000000000000000061010000000040104000005440e20000000000401050000000108106000000010810300000001001010000000000004000000004010500000000c41010000051500201000005210520100000000000070000000104106000000000000900000000000090000000000006000000000000500000540c42000000000012100000004000e20000000000000030000000006102
  | 6, 1, 12 => 0x50000000000013000000010c10100000000c01010000000000005000000000000c000005240e200000003110020100000000000010000040012200000000000000400000504c4200000000000000a000004000e200000000000000e00000504c4200000000080620000000531092000000000000004000000008010c000000010910000000000121000000000000001000000000000300000524c020100000000c8100000005110d20000000431002000000000000002000000000000300000000000040000000000000
  | 6, 1, 13 => 0x4000000000e10100000000000140000000000005000005400a2000000000000009000000010810200000001001000000000000005000000000000e00000001001020000005900200000000008510100000540c820000000000c810100000000000090000000040103000000000000a00000510c92000000000104106000000000000000000504c420000000510c9200000000000000c00000000c81010000000100104000000000000b00000001001020000053105200000000000001300000000000030000000000009
  | 6, 1, 14 => 0x7000000280e2000000000100102000005408520000000000000030000000000003000003208020000000000c010000000000c4100000000180e2000000052500201000000000000a00000000c9103000000000000800000320802000000000000005000000000000900000000c010d00000000c91020000000000002000000008110500000000c01050000000000004000000000a100000000000000500000000c810100000000000090000000000006000000000000d00000058c42000000000109100000003100e200
  | 6, 1, 15 => 0x3110020000000001041040000000108101000000010010400000311002000000054085200000005110920000000000000030000000000000000000000000a000000000000e000000000000a000004350c200000000010c10000000001041040000000104104000000000000700000001001040000031100200000000000000900000000000030000000000003000000000000b00000000000170000053105200000000004110100000540c9200000000000000a000000000001000000531052000000000081105000005010d200
  | 6, 2, 0 => 0xc810100000000c4101000000590c2000000000000000000000000a102000005140e200000000000000300000000000040000000000003000000000e100000000010c101000000000a10200000000000010000051109201000005408520000000314c42000000000002100000000000000400000000061020000000000000000005110920000000000c010100000000401030000000006102000000000000c000005150820000000001041040000000100102000000010010200000000000010000000000003000000000000d
  | 6, 2, 1 => 0x531052000000000104106000000000000300000000c4102000000000000c00000310c0201000005150820000000504c8200000000000a10100000000401060000000000008000003101220000000001081030000000000013000005310920000000000401040000043100200000000000000000000000c91030000000104104000005110d200000000000000300000000c0102000005150820000000000c0105000000000001000000000c01050000050109200000000080e200000005408520000000018122000000051109200
  | 6, 2, 2 => 0x3000000080a2000000000040103000000000000d0000000000004000000010010200000000121000000000000003000000000001600000000c010d0000000000006000005210520000000430c4200000005310920000000400c5200000000000a10200000321002000000000012101000000000000400000000000050000000000013000000000000e0000000000006000000000a10100000000000120000005908200000005150820100000000000100000000000005000000000a10200000000121010000000000001
  | 6, 2, 3 => 0x7000000000000900000000c4100000005210d200000000000000c00000000000040000000012100000005210d20000000000000080000000100102000000000000700000000c41020000000000009000000000000e0000050105200000000000000e0000000000004000005210d200000000000e102000005210d2000000000100106000005250420000000000000030000000000001000000004010600000500c920000000000c410200000000000030000050412200000000000000800000510c92000000000000007
  | 6, 2, 4 => 0x8110900000000c010200000000c8101000000000000000000000c0106000000000e101000000000000500000510c920100000001001040000000006100000000000000a0000000000005000000000000400000001001000000000000004000005240e2000000000000000000000000000800000540c92000000000084100000000000210200000000000060000000104102000000010c10200000000c010d000000000a1000000000000010000005010d2000000021500200000000008110100000001051010000000000005
  | 6, 2, 5 => 0x400000000c410100000000c4100000000000000500000059082000000000006100000005140e200000000000000800000531052000000000100102000000000000a00000000c8100000000000a101000000000000700000000000050000021484200000000590020000000540c520000000001001000000000000001000000000000a0000000100102000000000e100000000000000300000001001020000050109200000000000000500000000000060000000000003000000000000c000000000a100000000280e200
  | 6, 2, 6 => 0x281220000000531052000000000000007000000080e20000000000c0101000000010c10600000425082000000000000004000003101220000000000c41010000050109200000000000000400000000c010500000001041040000053109200000000000000b000000000e10200000000000060000000000005000000000a102000000000000900000540c92000000000000001000005110d200000000000000a000000000000e00000001081010000051508201000000010410400000540c8200000000000210000000524c4200
  | 6, 2, 7 => 0xa1020000000002102000000000001300000000c810c00000000000040000043108200000004010c200000000000a10200000500c92000000000000013000000000000d000000000000800000000c4102000000000000300000000c010600000430c4200000000001210200000000c8102000000000000a000000000000c00000001001020000051500200000000010810000000000000060000000100102000000000000300000000c410200000000c4101000000010010200000000c4100000000000000e0000052105201
  | 6, 2, 8 => 0x500c920000000000000010000000104104000000590020000000000121000000000104102000005241220000000000c91000000000108102000000000000c00000000401030000052105200000000000a10100000000000040000041504200000000000000400000430c4200000000081220000000000000010000031500200000005240e20000000510c920000000540c920000000000c9101000000000000300000058c8200000000004010400000000000030000000000006000005010d20000000000811030000000000008
  | 6, 2, 9 => 0x52105200000000010510200000001081000000000000007000000008110000000515082010000000000010000000000000e0000000104106000004000e200000000000000400000000c410100000000c8101000000000000b000000000a1000000000000006000005250020100000001041020000021484200000000000000d0000021500200000000000a101000000000000300000000000110000050412200000000008410c00000000000040000000000003000005400a2000000000100100000003100220000000430c4200
  | 6, 2, 10 => 0x6100000000000a100000000000000900000000c4101000000000000c00000000000040000053105200000000001210000000000c0106000003110020000000000000010000000006101000000010c10100000314c4200000000000000f0000000000001000000000000c000000010410400000501092000000000000001000000000000400000510c920100000000000120000000100102000000000001200000000000090000000080110000005010920000000000000110000000000005000000000a10000000000c4102
  | 6, 2, 11 => 0x100102000000000000300000430c4200000005340a20000000001001020000000108102000003100a20000000000c410000000001041060000000000005000000000a101000000010010200000000000050000000040106000000010410400000530852000000051508200000005110d201000000000000c0000000100104000004000a2000000000000006000000010010100000000c41000000000080100000000000000800000314c420000000001001060000000000003000000000000700000000000080000000000007
  | 6, 2, 12 => 0x4000005350820000000000c4101000005210d201000000000000800000000c410100000320c4200000000000000a0000000100106000000010c10100000000000050000000000001000000000000900000000811010000000000005000000000000e0000000041101000000000a102000000004010a0000000109100000000000000600000000c4102000000000000f00000320c420000000001041040000000000006000000000000d000000000000200000000000040000000000008000004000a2000000054080200
  | 6, 2, 13 => 0xa000005150820000000000000070000000000002000000000000500000504c42000000000000003000000000000400000420c420000000000000040000050105200000000000000400000000000030000000100106000000001210000000520c520000000000000040000000000011000000000000c000000004010400000000000070000000000007000000000000f000005140e20000000000000060000000000004000000010c1000000000000005000000000000b000000000610200000000000050000000000005
  | 6, 2, 14 => 0xc810000000514c82000000050109200000000000000b000004000e200000005210d200000000000000900000000c0101000003110020100000000000040000000000010000000000000900000520c520000000000061000000050105200000004350020000000524c020100000000c410700000000c4102000000000000600000420c4200000000001210100000000c81010000000000005000000000000700000000c4102000005210d200000000010010300000000000060000052412200000000010c1010000032500200
  | 6, 2, 15 => 0xa101000000010c101000005210d20100000524402000000053500200000000000000f000000000000400000000811090000000000005000000381220000000430c42010000000000004000000010810100000000c010600000000c410100000000000040000031100200000000000000d000000000000f000000000000900000430c820000000001041040000000100106000000000000100000000000090000000000006000000000a10200000000000030000000108103000000004010a00000000000070000000000000
  | 6, 3, 0 => 0xa1020000000000003000004001220000000000000010000000000006000000000e102000000010010600000000c010600000000000030000000000004000000000000200000000c41010000000041101000000000000f00000000c410000000000000030000000085102000000000000e00000001001020000000040106000005341220000000000061020000000012100000000000000400000000c81000000000104104000000000e102000000000a1000000000000005000000000000500000430c42000000000085102
  | 6, 3, 1 => 0x10c10000000511092010000000000003000000010810000000530802000000000000009000000010c1010000000104104000000000000300000000000040000000000008000000000a100000005140e200000000000e10000000525002000000000000007000005150020100000000000060000000104104000000000000a0000000000000000000010010100000000c4100000000008410200000000000080000000000005000000000000d000000000a10100000000c0106000000000000800000000000030000000041101
  | 6, 3, 2 => 0x53109200000000000000400000510c92000000043100200000000010410200000000c010600000001081060000000006100000005140e2000000000081101000000008010c00000000121020000000000007000000080e20000000000000030000000000003000000000a1020000000000010000005100a200000000000000300000000c010500000000000030000021484200000000010410400000000000030000000000000000000000000300000540c02000000000000000000000000000c00000000021000000000000012
  | 6, 3, 3 => 0xe10200000500c9200000005140e2010000053109200000000000000e000000000000000000000c010600000000c01050000051508201000000000000f000005140e20000000000000040000050109200000005110d200000000000000600000000c910200000000c4101000000000000400000310c02010000000000011000000000000300000521052000000000000004000000000610000000000000040000000000005000005210520000000000c41020000000000008000000000000500000000000080000000105100
  | 6, 3, 4 => 0x200000000000090000000000005000000000000e000000000000500000000401060000000000004000000000000a000005310920100000000c1104000000010910100000000000050000000000007000000004010500000000c0105000000000a101000000010010000000000c91030000053109200000003100a200000005110d20100000520c42000000000000005000000010010100000000000080000000000008000005110d20000000524122000000000000003000000004010600000000000040000000000007
  | 6, 3, 5 => 0xe000005010d200000000000a102000000000000f00000501092000000031100200000000000000a000000000000400000540c92000000000084101000000000000800000515002010000000080100000005010d200000005010d20000000000c91020000051508200000000000000300000510c9200000000010810000000000c410100000000000090000000100103000000000000c00000000000080000000000004000000000000300000058c820000000000021020000052105200000000000000500000430c4200
  | 6, 3, 6 => 0x514c020100000000c4101000000000000600000540c9200000005110920100000000c41020000000000003000000008010c0000000000007000005010d2000000000012101000000000610000000000000050000000000008000000000000800000310022000000000000008000000000610000000000000010000000000007000000000001100000000000020000000000003000000000a10000000540c9200000000000000300000000c1103000004350c200000000000000500000000c8100000000000a1020000000000002
  | 6, 3, 7 => 0x5140e2000000000108100000000010c101000000000000500000000000030000051500201000005140e200000000000e1000000000000007000000000000a000000000000e00000000c410100000000c41010000000000006000004000a200000000000000800000000000050000000000008000000000000900000000000050000000000006000000000000100000514c02010000000100100000000000e10200000540c9201000000010410400000000000030000000084110000005041220000000001001000000000000003
  | 6, 3, 8 => 0x5310520000000501052000000000012102000000000000f000000000000e0000000000002000000180e200000000001210200000320c420000000510c920000000544c42000000000000001000000010410400000000c410100000000000070000053105200000000000000800000001041040000000084102000000000e102000000000210200000000000050000000000006000000008110300000000000080000001812200000000000000300000000000110000000080102000005150820000000000000010000000000004
  | 6, 3, 9 => 0x5210520000000000000040000000000001000000000000500000524c02010000053105201000000000000d00000000c810200000000c010600000000c41000000000100104000005310520000000001001020000000000009000000010c1020000000000005000005210d20000000000000050000000000008000000000000a000000000a1000000000000002000005250020000000000000090000053105200000000004010300000000000010000052500201000000000000a0000000000003000000000000a00000000c0101
  | 6, 3, 10 => 0xc810c0000000000008000000010810600000000c91000000000109102000000000000500000000000070000000000001000000010c106000000000001200000000801000000000108102000000004010400000000c4102000000000000a000000000000500000000000030000000100104000005308520000000000811010000031100201000005210d200000000000a10000000000000040000000100102000000000000800000431002000000000104106000000000000a00000310c020100000510c92000000000040103
  | 6, 3, 11 => 0x851040000000000003000000001210100000000000070000000105102000000000000500000000021000000000000007000005150020000000000000080000000000005000000008410100000000000040000000081101000000000e10100000420c8200000000000000e000000000000300000311002000000000000003000000000000800000000c4101000000000000e000000000001300000420c42000000000100104000000000000a000000000000000000000851010000000000004000000000000a0000000108103
  | 6, 3, 12 => 0xc4101000000010410200000000c81100000000108106000000000000e00000000c81020000000041101000000010c106000000000000400000000000090000000100106000000004010400000524c420000000000000090000040085200000000000000e00000000c9100000000000000300000001001000000052504200000000000000900000000000070000000108103000000004010600000000c810000000001001030000053500200000000000000a000000000000400000001041060000000104104000004000e200
  | 6, 3, 13 => 0x31080200000004010c2000000000040105000000000000400000000000050000000000007000000010010000000540c520000000000c910300000000000020000000000007000005210520100000000c410200000510c9200000000000001200000504c4200000000004010200000000811090000000041109000000000000e00000501052000000031080200000000001210100000000000040000000000004000005300a20000000000000090000021484200000000000000b000000001210200000000000080000000000010
  | 6, 3, 14 => 0xc000000000000e000000010910100000000000050000000012102000000000000300000001041040000000100103000005010520000000000c8101000000000000700000540c820000000000c010100000000000080000000000000000000000000600000000c4102000000000000200000000000090000000081105000000000000100000000c410200000028122000000000000003000000008110000000000000070000051081200000000000e101000005110920100000324c8200000000000000a00000000c8102
  | 6, 3, 15 => 0x8000000000000400000000c810100000000000030000000000004000000010c1000000000000001000000008010c0000041504200000000000000500000000000050000051508201000000000a102000000000001300000000c4101000000000000b0000000000003000000000000000000310c0201000004250020000000000c410200000000000010000000000004000005210d200000000000000400000000000060000052105200000000280e20000000000061020000000040103000000000a1020000000000003
  | 6, 4, 0 => 0xc01060000000100102000000010810300000000000020000000100104000000080e2000000000000007000000000000400000000c4101000005250020100000000000110000000000004000000000000e000000010410400000500c920000000000c410200000000c010000000511092000000000000007000000000000500000000000070000000812200000004310020000000000000030000000000006000005110d20000000524c420000000001001060000031100200000000008110500000511092000000052105200
  | 6, 4, 1 => 0x2148420000000000000030000000040106000000000000d0000000012100000000000000600000000c41010000000000009000000008010000000000c8101000000000000000000000c41010000054484200000005010920000000000000100000000104104000005150820000000000c41000000000000014000000000e101000005400a200000000590c20000000000811090000000000003000000000000600000000401060000000108101000000000000c0000051508200000005210d20000000520c12000000052105201
  | 6, 4, 2 => 0x324c4200000005010520000000000000070000000040103000000000000b00000501092000000000000006000000000000300000000c8100000000000000d0000000000005000000590d2000000000000003000000000000500000000c8101000005200e200000003100220000000320c42000000000000004000000000000700000000000090000000000009000005010920000000000c0106000000000e10000000510c9200000005241220000000000c810c00000000000030000000006102000000000e100000000000a102
  | 6, 4, 3 => 0x10000000590020000000000000060000000000004000000000000e00000430c4200000000000000b0000000104101000000000000d00000214c42000000032100200000005310520100000000841020000000000003000000010810000000000000050000052504200000000004010500000430c4200000005210d200000000001210000000000c8100000000000000d00000430c4200000000000000c000005041220000000504c820000000000c51020000000000006000000010810600000000000100000000000003
  | 6, 4, 4 => 0x500000000c410200000000000090000000104104000000000000700000000000000000000000003000000010510000000000c0106000000010010000000000c010a00000310802000000031100200000000000e10200000000c0106000000008110100000001001010000000000006000000010010200000000401030000000000002000005408020000000430c420100000504c82000000053084200000005250020100000000c410100000000c41000000000000011000000010410400000000000030000000000005
  | 6, 4, 5 => 0x10010200000001091010000000000007000000000000a0000052500200000000000000300000000411010000000000005000000000a100000000004010a0000000040103000000000000500000000c4102000000010c10000000431002000000000000005000000010010600000421002000000000000012000004310020000000001041040000000000000000000008010c0000042508201000000000000800000000c410200000000c41000000000108100000000000000700000000c810100000000000100000000104104
  | 6, 4, 6 => 0x5110d201000000010010200000000000040000000000003000000000e101000000000000800000000000030000000000003000000000000b0000000040100000000180a200000000000000100000000c1104000000000000300000510c920000000000000030000000109100000000004010a000005140e201000000000000a0000000000005000005000a20000000000c91000000000000006000000000000d0000000104100000000010410400000000000060000005908200000000010510000000000000060000000006101
  | 6, 4, 7 => 0x420c820000000001001040000000085104000000000000a000000000000100000504c42000000000108106000000000a1020000000006100000000000000400000501052000000000040103000000000000b00000000000060000000000003000000000000500000000c010d00000415042000000000000014000004250820000000000c41020000053109201000004000e20000000000801000000000100104000000000000f000000010010300000000000040000000104104000000381220000000000c41000000000000003
  | 6, 4, 8 => 0x300000214c420000000000c0101000000000a101000000000000400000000061000000005900200000004001220000000000c810000000000c010100000000000040000000000001000000080620000000000841020000000108103000000000000500000000401050000000100103000000001210200000000401060000000012101000000000000500000504c420000000000000030000000104104000000000000600000540c9200000005210d2000000000000009000003110c200000000000000e0000021484200
  | 6, 4, 9 => 0x58c820000000000000010000000000009000000000000a0000000002100000000000000a00000000c0106000004000e200000000000000000000214c420000000001001030000000000005000000000000a00000500c9200000000000210200000540c8200000000000000a000000000000b000000000000600000514c0201000000000000500000540c9201000000000000700000000c4100000003100e20000000000c410100000000c010600000000841020000000000003000000004010500000311002000000000000010
  | 6, 4, 10 => 0xc000000000000400000000c410100000000000050000052105200000000000000000000000c41020000000000007000000000000300000000801020000000000006000000010010200000000c4102000003208020000000500c92000000041504200000000000000d00000544c8200000000004010300000000000030000000000005000000000000f000000000000e000005210d2000000000000009000003100e20000000000000060000052105200000000000000400000000c0106000000000e100000000000a100
  | 6, 4, 11 => 0x3100a200000000000a101000000000a1010000000000006000000000000100000000000000000000000004000000000000d000000010510100000000c8102000000000a102000000000000c000000008010200000314c4200000000000000300000000000030000000000004000005110920000000000c010d00000001041040000000000009000005250c20000000000c41020000000000005000000000000400000511092000000000000003000000000000100000000c810000000430c4200000000000000f0000000000012
  | 6, 4, 12 => 0x540c9201000000590c20000000000c4101000000000000200000000c5100000005210d200000004000e20000000000801000000051508200000000010c1060000051508200000000000000a0000000000003000003100a20000000000c4102000000000000000000000000000000000000005000005010520000000000c410200000531052010000000100102000000010810300000000000030000000040103000005210d20000000000c9103000000000a10200000000000030000000000004000000000000a0000000000000
  | 6, 4, 13 => 0x12000000010010200000000000030000000000004000005140e200000000000e100000000000000300000000c41010000053109200000000000000200000000000050000000000008000000010c1000000000000008000000004010300000000000050000000000008000000008510000000001041040000000040104000003100220000000001001040000000100100000000000000700000000000060000000000005000000004010500000524c4200000000000000700000000c4101000000000000d0000000100102
  | 6, 4, 14 => 0x5000a201000000000000300000521052000000000000005000000010c101000000000000e00000000000010000000000003000005008520000000504c82000000052504200000000010c10100000000000080000000000008000000000e102000000001210100000504122000000000000004000000000000e00000000000040000000000003000000000000400000000c8102000000080a200000000000000d000000000210000000000000060000000104106000000000000500000520c520000000001041020000000000004
  | 6, 4, 15 => 0x40000000000000000004310020000000000c4101000005010d20000000514c82000000043100200000000000000d000000000000f00000000121020000041504201000000180e200000000008010c000000000a100000000000000900000000c51000000000000003000000000000400000500c92000000053006200000000010c10000000314c420100000000811010000000000004000003100e2000000000000004000000000000700000400c82000000000000001000000000000700000000c410100000524c4200
  | 6, 5, 0 => 0xc41020000043100200000000000000f00000000801020000000100102000000000000400000000000050000000100101000000010c100000000000000000000531092000000000080100000000000000400000540c5200000000004010600000524c020100000000000080000000000001000000000000e000000000000400000000000040000000040106000005110d20000000000401030000000080102000000000000500000420c820000000000121020000000000005000000010410600000540c92000000000000007
  | 6, 5, 1 => 0x8000004250820000000000000050000000000004000000000a10000000000c010900000000c41010000000000010000004000a200000000000a100000005110d201000000000000600000000000060000000109102000000000e102000000000e10200000001041040000005885200000000000000f000000000000f00000400062000000031012200000000000a101000005140e20100000000121000000000104104000000000000100000059082000000000109102000003208020000000000000030000000000006
  | 6, 5, 2 => 0x51500200000005140a20000000000c0106000000010810000000000c0100000005308020000000000000050000000000003000000000000a0000000000004000000000000300000000c010500000324c8200000000000000e00000000c010500000531052000000000000004000000010010200000000000060000000000005000000000000700000000000060000000040106000000010010100000401082000000000000005000005408120000000531092010000000812200000000010c101000000000000400000000c9100
  | 6, 5, 3 => 0x8110500000001001040000000000004000000010c107000000010c106000000000a1000000000000011000005140e200000004310820000000000000040000000040103000000000000500000000c010600000000000040000000000006000000000000400000000401040000052105200000000000000200000000c810000000000c1104000005140e2000000000000000000000000e10000000000000050000000012100000000000000600000000000090000000000008000000004110000000000000090000000000004
  | 6, 5, 4 => 0x324c820000000514c0201000000010810300000001001010000000085104000000000001300000540c920100000521052010000053109200000000000a10100000000000060000000000004000000000000e000000000000500000430c4200000000000000800000540c120000000001051000000000000001000005110d20000000524c0201000000004110100000000021000000000000000000000000000900000000061000000053109200000000010c10000000500c9200000000000000900000000000030000000109102
  | 6, 5, 5 => 0xb00000000000000000000084101000000000000e000000000000700000058c4200000000280e20000000000c010100000510c920100000000000030000000000003000000008110400000540c920000000510c9200000000000000000000000000050000000000004000004310020000000521052000000052440200000000000e1000000000000006000000000000a000000000000800000000000050000000000003000000000e100000000000000300000510c92000000000040103000000010d1020000031100201
  | 6, 5, 6 => 0x1000000000000300000311002000000000000004000000008010c000000000000100000000000030000000000008000000000000d000000000000000000540c9200000000000000500000000c4101000000004010400000430c420100000000c410000000000000020000000000005000000000a10200000540c8200000005110920000000000411090000031100200000000008010200000000401060000000081100000000000000a00000000000060000000000006000005310520000000310c02010000000000005
  | 6, 5, 7 => 0x51508200000000000000c000000010c102000004000a200000000000000400000000121020000000006100000000000000500000000c4100000000000000100000001081030000053105201000000000000800000311002000000000000002000000000000900000311002000000000104100000003100a200000000000e10100000000c010100000540c9200000000000e1020000000100102000000000001100000000411010000000000004000000000000b0000000000010000000000e101000000000000a000005010d200
  | 6, 5, 8 => 0x1001030000000000003000000000000400000001041040000051109201000000000000500000524c420000000000c4100000000000000200000000801020000000000006000000000000d0000000000006000000181220000000000c4101000000004010500000000000050000000000004000000010010200000000401060000031100200000000000000300000000c0109000003100a200000000000000a0000000000004000000080e2000000054085200000000010c1010000000040104000000010010300000000c4102
  | 6, 5, 9 => 0xe000005140e20000000000c010500000000401050000000000003000000000000300000310c02010000000000009000000000610200000000c0101000000000a10100000000000030000000000005000000000000a000005150820000000500c9200000000000000d000000000e100000005040a200000000000610200000500c920000000524c420000000000c410100000000000010000051109200000000000000000000000000040000000000003000000000a100000000010410000000000000070000052105200
  | 6, 5, 10 => 0x501052000000000000005000000000000400000000c41020000052041200000000000000a000000000000000000501052000000000104104000000000000e000000000000700000000000030000000000003000005210d200000000000000300000525002000000000000006000003110020000000001001040000000000004000000010010300000000000030000000000005000005010520000000520c52000000000080100000000000000800000000c01060000000000005000005150820100000000000050000053105200
  | 6, 5, 11 => 0x100000000c410200000000000060000000000003000005210d201000000000000500000431002000000000000003000005210d200000005150c2000000000000005000000000000500000000c010d000000000000e000000000e10000000008062000000000000003000005300620000000000c910300000000000030000053085200000005210d200000005010520000000000000090000000000014000005210d2000000051109200000000000000500000000000090000000100100000000000000b0000000108102
  | 6, 5, 12 => 0x500000310852000000000000003000000008410200000000401030000000100100000000000610200000000000030000000000009000000000000500000000c91030000000080102000000000000c000000010c10000000000c410000000430c420100000000000000000050109200000000000a10200000520c520000000000c0105000003100e200000000010910200000000000050000000040103000000000a1000000000000009000000381220000000430c8200000000010010200000001081020000000000001
  | 6, 5, 13 => 0xc0100000005300a2000000000000003000000008110300000500c92000000000000008000000004110100000000c010600000000c0101000005210520000000000000050000000000006000000000a101000000001210100000000000000000000100103000000000000500000000401050000052040200000002148420000000524c4200000000008410c000000000000800000540c920000000000401060000000108103000000000000900000540022000000000000003000000000000e00000535002000000000000009
  | 6, 5, 14 => 0xa10200000504c420000000000c010a0000000000004000000010d100000000010910100000524402000000000000009000000000000c000000000000300000000c0105000000000000400000000c41020000000108103000000000000500000000000070000000108102000000590820000000000000030000000104106000000000000000000000000060000000000007000000000001000000028122000000000000008000000000000900000324c82000000000000008000005350420000000001041060000000000005
  | 6, 5, 15 => 0xe000005240e2000000000080102000000000000900000000c9100000000000000700000000000030000000000008000005150020000000000000050000000104104000000000000500000000000030000000000007000000000a102000005140e200000005140e200000000000e100000000000000e000000000001000000540c8200000005110d200000005140e200000005140e2010000042508200000000000000e000000000e101000000000001200000524c020100000504c42000000000085100000000000000e
  | 6, 6, 0 => 0x4000005400a200000000010010000000000c01060000053012200000000010c10100000000851000000000000005000000590020000000000c010200000008122000000000012102000000000000b00000000c8102000000000000400000320802000000000000000000000000001200000531092000000000100100000000000e100000005310920000000000c010a0000000000008000005110d200000000000e10000000000c0106000000000000d000003110020000000521002000000031500200000005110d200
  | 6, 6, 1 => 0x121000000000000009000000000000600000058c4200000000000000900000000c4102000000000000e0000000000008000000000000c00000001001030000000000005000000080a20000000520c120000000515002010000000000008000000000000700000000000070000000100100000004000e20000000431002000000000000007000000000000d0000000000009000000000000b000004310820000000215002000000000000003000000000e1000000000006102000000000000200000001051000000000000007
  | 6, 6, 2 => 0x9000000000000500000540c92000000000100106000000000a102000000000000300000540c920000000000000070000021484200000005010d20000000000000030000000000008000000000000d0000000000010000005400e200000000000e10200000000000070000000000001000000000000300000000c0105000000008110400000430c4201000000000000d0000000000004000000010910200000001081020000000000008000000000000a0000051109200000005010d20000000000000070000000100100
  | 6, 6, 3 => 0x5150820000000314c4200000000000000600000000c010d0000050109200000004350c20000000000000070000000100103000000008010000000515082000000000000004000000000001400000000000050000050109200000000000000e
  | 7, 0, 0 => 0xc810000000000000030000000000001000000000e10000000000c010100000000c5101000000000e100000000008510000000000000000000000000005000000000000d000000000000c00000000000040000000000001000000000e1000000000000000000000000e10000000000000010000000100101000000000000300000000851000000000084101000000000000900000000c510000000001051000000000080100000000000000600000000c0100000000004010000000000c5100000000000e1010000000085101
  | 7, 0, 1 => 0x100000000c910100000000000050000000100100000000000a1000000000108100000000000a1000000000000002000000001210000000000000030000000006100000000000000000000000000030000000100100000000000e1010000000000004000000008010000000000841000000000000009000000008510100000001001000000000100100000000000000c0000000100100000000008510000000000c41010000000000004000000000000e000000000000000000000c410000000000121000000000000003
  | 7, 0, 2 => 0xc000000000000500000000c0100000000010d1000000000000002000000000000600000000000030000000084100000000010d10000000000c9100000000000e1010000000100100000000000000300000000000060000000006101000000000000500000000c010100000000c91000000000000006000000008010000000000061000000000040100000000010910000000001051000000000000004000000000000400000000c410000000000021000000000104100000000010410000000000000050000000000001
  | 7, 0, 3 => 0x121000000000000003000000000000e000000000000d0000000104100000000000000500000000000070000000080100000000010d10000000000000060000000000004000000010910100000000000010000000085100000000000e1000000000000000000000000610000000000000030000000000004000000000e100000000001210100000000000060000000000001000000000000d000000000000200000000c410000000000c910100000000000010000000000001000000000000600000000000020000000000004
  | 7, 0, 4 => 0x2100000000010c10000000000000020000000000003000000000000d000000010c100000000010410000000000000050000000000004000000004010000000000061000000000000001000000000e100000000010c10000000000c4100000000008510000000000000030000000000006000000000000d000000000a100000000010910000000000000050000000100100000000000a101000000000000600000000c510000000000c010000000000061010000000000004000000000000200000000401000000000000003
  | 7, 0, 5 => 0xd0000000000001000000001210000000000c810000000000c4100000000000a10000000000c410000000000000030000000000004000000000000900000000c4100000000000000d0000000000006000000000a10000000000401000000000000003000000010010000000000000030000000080100000000010410000000000841000000000000003000000008410000000001001000000000000002000000000000100000000000060000000000007000000010c1010000000000005000000000a1010000000000001
  | 7, 0, 6 => 0x10d101000000000000400000000000040000000000000000000000000a00000000c0100000000000000c000000000e100000000010d10000000000c010000000001081000000000085100000000001210100000000c8101000000000000400000000841000000000000004000000001210000000000c8100000000000a101000000000000000000000c41000000000006101000000000000300000000c9100000000001210000000000c810000000000c4101000000000000400000000c5100000000010d1010000000000005
  | 7, 0, 7 => 0xd00000001051000000000000005000000010d1010000000040100000000000000e0000000000009000000000e10000000000000030000000000004000000000e10000000000000030000000105100000000000000300000000801000000000006100000000010410000000000000030000000000004000000010810100000001001000000000105100000000010810000000000000030000000000004000000010d100000000000000100000000000030000000000002000000000a10000000001081000000000000003
  | 7, 0, 8 => 0x40000000000004000000000000300000000061000000000000005000000000e1000000000000006000000000000100000000c9100000000008510000000000061000000000012100000000000000600000000c41000000000000005000000001210000000000121000000000080100000000000000a000000000000300000000c51000000000000004000000010c100000000000000100000000000060000000000003000000000210000000000000060000000000003000000000000d00000000000060000000105101
  | 7, 0, 9 => 0x3000000000000700000000c510000000000c410100000000000020000000000009000000000000300000000841000000000100100000000000e100000000000a1000000000000004000000000000d00000000000020000000040100000000000000600000000841010000000104100000000000610100000000000020000000000001000000000610000000000000060000000109100000000000000500000001091000000000012101000000000a1010000000000006000000000000100000000000030000000006100
  | 7, 0, 10 => 0x100100000000000e101000000000000600000000c4101000000010d100000000000000600000000c01000000000000004000000000000500000000000000000000000005000000000000600000000c410000000000c81000000000000003000000000000c0000000000001000000008410100000000000030000000108101000000000000600000000c4100000000000e1000000000002100000000000000600000000851000000000000003000000000000900000000c9100000000000a10000000001041000000000084100
  | 7, 0, 11 => 0x500000000000010000000000001000000010c101000000000000500000000000050000000000001000000000e100000000000e100000000000a1000000000000004000000010810000000000c9100000000000000400000000851000000000000002000000001210100000000000010000000108100000000000e100000000000a1000000000100100000000000610000000000c51000000000000004000000000000500000000061000000000000005000000000a101000000000000500000000c01000000000000004
  | 7, 0, 12 => 0x1210100000000c810100000000c41000000000000003000000000000200000000c410000000000000010000000000001000000010010000000001051000000000109100000000000000400000000121010000000000001000000010d1000000000080100000000010910000000000000010000000000006000000008010000000000121000000000000005000000000000600000000c010000000000801000000000080100000000000e1010000000000006000000000000c000000010910100000000121000000000000007
  | 7, 0, 13 => 0x5000000000000000000000000090000000000001000000010410000000000c51000000000108101000000000000600000000000030000000000001000000000000500000000000010000000000001000000000000400000000121000000000000009000000000000c00000000c41010000000000006000000008410000000000c410000000001091010000000100100000000000a1000000000000005000000000a10000000000000020000000000005000000000a10000000000c9100000000000000500000000c4100
  | 7, 0, 14 => 0x30000000080100000000000a100000000000000200000000c01000000000085100000000000610100000001001000000000000004000000000000100000000401000000000000006000000000a1000000000000004000000010c10000000001041010000000000006000000010d1000000000040100000000010410000000000c8100000000010510100000000c410000000000000040000000000003000000000210000000001041000000000040100000000000000e000000000000d0000000000004000000010c101
  | 7, 0, 15 => 0x3000000000000500000000121000000000000004000000000000300000000c4100000000010d1000000000006101000000010c101000000000000a0000000000005000000001210000000000c8100000000000000d0000000000006000000000000600000000061000000000000009000000000000300000000000050000000000004000000000e1000000000000000000000000000600000000841000000000000003000000000610100000000061000000000000001000000000000600000000000050000000006100
  | 7, 1, 0 => 0xe100000000000000c00000000000000000000000008000000000a1010000000085100000000010c100000000000a100000000000000800000000c010000000001051000000000000000000000000e10000000000c51010000000040100000000010910000000000c51000000000085100000000000000800000000c51000000000100100000000000000400000001001010000000000000000000010810000000000c9100000000000000a0000000000004000000000000c000000000a10000000000c51000000000000004
  | 7, 1, 1 => 0x10000000108101000000000610000000000c9100000000000000a000000010d100000000000000100000000c4100000000000a1000000000104100000000000000600000000000040000000000009000000000000d000000000e10000000000c91000000000100100000000000a1000000000100100000000001210100000000c8101000000000000500000000061010000000000003000000000e101000000000e100000000000000300000000851010000000084100000000008510000000000000050000000000006
  | 7, 1, 2 => 0xd00000000c91000000000000009000000000000300000001091000000000000002000000000000c000000000000100000000c91000000000002100000000000000400000000c9101000000000000400000000c0100000000010510100000000c910000000000000030000000109100000000001210000000000c8100000000000a101000000010c100000000001210000000000000020000000000007000000000000400000000c010100000000000010000000000003000000000000600000000121000000000000009
  | 7, 1, 3 => 0xc000000000000600000000121000000000000007000000000000400000000c41000000000000001000000000000600000000c41000000000006101000000000000400000000061000000000000001000000000000600000000c41010000000000004000000000e1010000000105100000000000e100000000000e10000000000000030000000000004000000000000a00000000000000000000000007000000000000400000000000010000000000006000000008410000000000c91010000000108100000000000000c
  | 7, 1, 4 => 0x400000000000010000000104101000000000000100000000000030000000002100000000010c100000000010c1000000000000001000000000e1000000000000001000000000000d0000000000004000000000000600000000000030000000000005000000008410000000000c8101000000000000000000000000060000000006100000000010910000000000c410100000000000020000000000006000000000610000000000c010000000000000020000000000005000000001210000000000000000000000000006
  | 7, 1, 5 => 0x801000000000000001000000000000e00000000c0100000000000000900000001001000000000100100000000000a100000000000000000000000000090000000000003000000000000000000001001000000000000003000000000a1000000000012100000000010010000000000061000000000100100000000000000000000000000070000000006100000000000000c00000000000100000000000001000000000000100000000000020000000000009000000000000600000000c410000000000000000000000000003
  | 7, 1, 6 => 0x2000000010d100000000001210100000000000030000000000003000000010010000000000000040000000000000000000000e1000000000000009000000000000400000000000040000000012100000000000a1010000000084100000000000210000000000000010000000012100000000000000100000000c8100000000001210000000000c8100000000000a10000000001051000000000000009000000000000300000000000040000000109100000000000000200000000c0100000000000a1000000000000003
  | 7, 1, 7 => 0x104100000000000000600000000000010000000000006000000000a10000000000c510100000000000050000000000006000000010d1000000000000001000000010d1010000000100100000000010510000000000000050000000105100000000000000300000000000050000000012100000000010d100000000000000600000001001010000000000003000000000000400000000000100000000006100000000010d1000000000000005000000000000700000001081000000000000005000000010810000000000c4100
  | 7, 1, 8 => 0x900000000c010100000000c51010000000006100000000000000400000001051000000000000004000000000000c0000000000004000000010c1010000000000004000000000000300000000c41010000000006100000000008010000000000061000000000002100000000000000500000000000030000000000005000000000000200000000000010000000000006000000000e10100000000000010000000085101000000004010000000000000000000000000009000000000000600000001091000000000000006
  | 7, 1, 9 => 0x20000000084100000000000000c000000000210000000000000060000000006100000000001210100000000c81010000000084100000000000000a000000010c1010000000000009000000010010000000000c910100000000841000000000000005000000000000400000000000010000000000005000000000000a000000010510100000000c4100000000010c10000000000c41000000000104101000000000a1000000000000006000000010c1000000000000010000000000000600000000000050000000000001
  | 7, 1, 10 => 0x4000000000000700000000c41010000000000003000000001210000000000c810000000000c410000000000000010000000000006000000000e100000000000610000000000c4100000000000000600000000c41000000000108101000000000000000000000851000000000000004000000001210000000000c81000000000040100000000000000400000000c4100000000000a1000000000000001000000000e1000000000000009000000000000800000000000050000000084101000000010410000000000c5100
  | 7, 1, 11 => 0x10010000000000000010000000108100000000000000a0000000000006000000000000300000000851010000000000001000000010d10000000001051000000000000004000000000000100000000c01000000000000004000000000000900000000000020000000108100000000010010100000000c0100000000001210100000000c8101000000000000400000000000000000000000006000000000000d000000010810000000000c010000000000000070000000000001000000000a10000000000000040000000105101
  | 7, 1, 12 => 0x4000000000000200000000000090000000109100000000000000e0000000012100000000000e100000000000000700000000000010000000105101000000000e101000000000000100000000c9100000000000e101000000000000800000000000030000000085101000000000e1000000000006101000000000000100000000000040000000000003000000000e10000000000000030000000108101000000000000700000001051000000000000006000000000210000000000c510000000000c5101000000000e100
  | 7, 1, 13 => 0x109100000000000e10000000000c010100000000000020000000000006000000000000c0000000085100000000000000300000000061000000000109100000000000000100000000121010000000000001000000001210000000000000030000000109101000000000a10000000000000050000000000001000000000000200000000000030000000000002000000000000400000000061000000000080100000000001210000000000c510000000000801000000000000006000000000000400000000000060000000000003
  | 7, 1, 14 => 0xc81000000000104100000000010d101000000000e1000000000000003000000000000300000000000010000000000009000000000000400000000c91010000000000006000000000000500000000000060000000000001000000000000400000000000090000000000002000000000210000000000c410000000000c4100000000010910100000000061010000000100100000000010910000000000000040000000000004000000000000c000000010c10000000000c41000000000000003000000000a101000000000000e
  | 7, 1, 15 => 0x20000000100100000000000000c0000000000002000000000000600000000000020000000108100000000010c1000000000000006000000008010000000001001000000000000009000000008410100000000000000000000000005000000000000d000000008510000000000000100000000000003000000010910000000000c9100000000001210000000000c810000000000401000000000040100000000000000d00000000000050000000000005000000010410000000000c5100000000000e1010000000002100
  | 7, 2, 0 => 0x1210000000000c810000000000000030000000000001000000000000400000000000010000000000010000000010c10000000000841000000000000006000000000000000000000000010000000006101000000000000200000000000030000000000003000000000000600000000000060000000006100000000000000600000000000050000000000005000000000000e00000000061000000000000008000000000a100000000000610000000000000040000000105100000000000000d00000000000060000000000006
  | 7, 2, 1 => 0x1000000000000200000000000040000000000009000000000a10100000000000090000000000009000000000e100000000000e10000000001081000000000000006000000008510000000000c41010000000085100000000008010000000000000040000000000000000000008410100000000c41000000000000001000000000000100000000000060000000000005000000010c1000000000100100000000000610000000000401000000000000006000000010d100000000008010000000000c510000000000c5100
  | 7, 2, 2 => 0xa100000000000000000000000000040000000000001000000000a1000000000000006000000000000200000000000040000000000007000000000a10000000000000020000000000003000000000000200000000c4100000000000000d000000010410100000000000040000000100100000000000a100000000000000600000000000090000000000003000000000000100000000c4101000000000000d000000000000e0000000105100000000000000300000000c4100000000000000600000000000040000000000001
  | 7, 2, 3 => 0x210000000000401000000000000005000000010810000000000c910000000000c91000000000002100000000000000400000000061000000000104100000000010c10000000000401000000000000004000000000210000000000000030000000104101000000001210000000000000060000000000001000000010410000000000c4101000000010d1010000000000001000000000000100000000c8100000000000a1010000000000002000000001210000000000c810000000000000040000000000001000000000a100
  | 7, 2, 4 => 0x1210000000000c810000000000000040000000100101000000000000200000000000010000000000006000000000000500000000000040000000000001000000000000600000000121010000000000003000000000000500000000000050000000084100000000000000900000000000060000000000001000000000000c0000000012100000000000000500000000000060000000105100000000000e1000000000000004000000010d100000000010410100000000000090000000000004000000000e1010000000000000
  | 7, 2, 5 => 0x6000000000000400000001081000000000000006000000000610000000000000000000000000000000000010c100000000000000500000000000060000000000004000000000000600000000c51010000000000010000000010910100000000c41000000000000005000000000000300000000000040000000012100000000000a1010000000108100
  | 8, 0, 0 => 0x1000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001
  | _, _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_1007 roots_1007 8 s ws hint
  | 1 => checkCutEntry dom_1003 roots_1003 7 s ws hint
  | 2 => checkCutEntry dom_1008 roots_1008 7 s ws hint
  | 3 => checkCutEntry dom_943 roots_943 6 s ws hint
  | 4 => checkCutEntry dom_962 roots_962 6 s ws hint
  | 5 => checkCutEntry dom_744 roots_744 5 s ws hint
  | 6 => checkCutEntry dom_992 roots_992 6 s ws hint
  | 7 => checkCutEntry dom_1004 roots_1004 5 s ws hint
  | 8 => checkCutEntry dom_990 roots_990 5 s ws hint
  | 9 => checkCutEntry dom_832 roots_832 5 s ws hint
  | 10 => checkCutEntry dom_912 roots_912 5 s ws hint
  | 11 => checkCutEntry dom_833 roots_833 4 s ws hint
  | 12 => checkCutEntry dom_931 roots_931 5 s ws hint
  | 13 => checkCutEntry dom_911 roots_911 5 s ws hint
  | 14 => checkCutEntry dom_888 roots_888 4 s ws hint
  | 15 => checkCutEntry dom_839 roots_839 5 s ws hint
  | 16 => checkCutEntry dom_932 roots_932 5 s ws hint
  | 17 => checkCutEntry dom_978 roots_978 4 s ws hint
  | 18 => checkCutEntry dom_769 roots_769 5 s ws hint
  | 19 => checkCutEntry dom_929 roots_929 5 s ws hint
  | 20 => checkCutEntry dom_903 roots_903 4 s ws hint
  | 21 => checkCutEntry dom_930 roots_930 5 s ws hint
  | 22 => checkCutEntry dom_840 roots_840 4 s ws hint
  | 23 => checkCutEntry dom_915 roots_915 5 s ws hint
  | 24 => checkCutEntry dom_770 roots_770 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 512) (i / 32 % 16)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_1022 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2
  unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1007 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1003 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1008 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_943 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_962 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_744 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_992 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1004 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_990 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_832 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_912 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_833 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_931 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_911 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_888 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_839 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_932 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_978 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_769 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_929 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_903 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_930 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_840 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_915 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_770 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_1022 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_1022 goalM u ys) : RunD dom_1022 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_1022 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 192 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 574 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 560 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 574 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))))))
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
private theorem z7_304 : ∀ i, 304 ≤ i → i < 319 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 319 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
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
def RootG (s : Nat) : Bool := scr dom_1022 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_1022 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_1022 roots_1022 goal_1022 10 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_1022 goal_1022 := by
    have h0 : isConstB dom_1022 goal_1022 = false := by decide +kernel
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
end S_1022
theorem low_1022 : Lower dom_1022 roots_1022 goal_1022 10 := S_1022.noCircuit

def dom_1027 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_1027 : Nat := 0xfffffff8fcfc0000ff00000000000000
def roots_1027 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]
theorem low_1027 : Lower dom_1027 roots_1027 goal_1027 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 80, 84)] (by decide +kernel) (by decide +kernel) low_1022

def top_dom : Nat := dom_1027
def top_roots : List Nat := roots_1027
def top_goal : Nat := goal_1027
theorem top_low : Lower top_dom top_roots top_goal 11 := low_1027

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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366365408035149156437033759014912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT7 : ∀ r : Fin 128, top_goal.testBit r.val = (340282366365408035149156437033759014912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366365408035149156437033759014912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (340282366365408035149156437033759014912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) top_goal 11 hT7 (by unfold IsConst; decide) top_low

end PEqualNP.Outside.V_meta_112998__k11_aux

theorem PEqualNP.Outside.V_meta_112998__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366365408035149156437033759014912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366365408035149156437033759014912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112998__k11_aux.upper, PEqualNP.Outside.V_meta_112998__k11_aux.lower⟩
