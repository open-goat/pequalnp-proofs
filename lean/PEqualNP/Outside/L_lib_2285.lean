import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2285

def dot (h x y : ℕ) : Bool :=
  decide (((Finset.range h).filter (fun l => x.testBit l = true ∧ y.testBit l = true)).card % 2 = 1)

def sgn (b : Bool) : ℤ := if b then -1 else 1

@[simp]
lemma sgn_xor (b c : Bool) : sgn (Bool.xor b c) = sgn b * sgn c := by
  cases b <;> cases c <;> rfl

@[simp]
lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> rfl

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> rfl

lemma sgn_eq_iff (b c : Bool) : sgn b = sgn c ↔ b = c := by
  cases b <;> cases c <;> decide

lemma sgn_mul_eq_one_iff (b c : Bool) : sgn b * sgn c = 1 ↔ b = c := by
  cases b <;> cases c <;> decide

lemma dot_comm (h x y : ℕ) : dot h x y = dot h y x := by
  unfold dot
  have hfilt : (Finset.range h).filter (fun l => x.testBit l = true ∧ y.testBit l = true) =
      (Finset.range h).filter (fun l => y.testBit l = true ∧ x.testBit l = true) := by
    ext l
    simp [and_comm]
  rw [hfilt]

lemma dot_zero (x y : ℕ) : dot 0 x y = false := by
  simp [dot]

lemma dot_zero_left (h y : ℕ) : dot h 0 y = false := by
  unfold dot
  simp

lemma dot_zero_right (h x : ℕ) : dot h x 0 = false := by
  rw [dot_comm, dot_zero_left]

lemma testBit_zero_eq (n : ℕ) : n.testBit 0 = decide (n % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod <;>
    simp [Nat.testBit, Nat.shiftRight_zero, hmod]

lemma dot_succ (h x y : ℕ) :
    dot (h + 1) x y = Bool.xor (x.testBit 0 && y.testBit 0) (dot h (x / 2) (y / 2)) := by
  unfold dot
  have hpart : (Finset.range (h + 1)).filter (fun l => x.testBit l = true ∧ y.testBit l = true) =
      (if x.testBit 0 = true ∧ y.testBit 0 = true then {0} else ∅) ∪
      ((Finset.range h).filter (fun l => (x / 2).testBit l = true ∧ (y / 2).testBit l = true)).map
        ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext l
    cases l with
    | zero =>
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
        Finset.mem_map, Function.Embedding.coeFn_mk, Nat.succ_ne_zero, and_false, exists_false, or_false]
      cases hx0 : x.testBit 0 <;> cases hy0 : y.testBit 0 <;> simp_all [testBit_zero_eq]
    | succ l =>
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Nat.succ_lt_succ_iff,
        Finset.mem_map, Function.Embedding.coeFn_mk, Nat.succ.injEq, exists_eq_right, Nat.testBit_succ]
      split_ifs <;> simp
  have hdisj : Disjoint
      (if x.testBit 0 = true ∧ y.testBit 0 = true then ({0} : Finset ℕ) else ∅)
      (((Finset.range h).filter (fun l => (x / 2).testBit l = true ∧ (y / 2).testBit l = true)).map
        ⟨Nat.succ, Nat.succ_injective⟩) := by
    split_ifs <;> simp
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  set c := ((Finset.range h).filter (fun l => (x / 2).testBit l = true ∧ (y / 2).testBit l = true)).card
  cases hx : x.testBit 0 <;> cases hy : y.testBit 0 <;>
    rcases Nat.mod_two_eq_zero_or_one c with hmod | hmod <;> simp [hmod, Nat.add_mod]

lemma sum_dot_mul (h : ℕ) : ∀ x x' : ℕ, x < 2 ^ h → x' < 2 ^ h →
    (∑ y : Fin (2 ^ h), sgn (dot h x y.val) * sgn (dot h x' y.val)) =
      if x = x' then (2 ^ h : ℤ) else 0 := by
  induction h with
  | zero =>
    intro x x' hx hx'
    have hx0 : x = 0 := by omega
    have hx'0 : x' = 0 := by omega
    subst hx0 hx'0
    simp [dot_zero, sgn]
  | succ h ih =>
    intro x x' hx hx'
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    let e : Fin (2 ^ h) × Bool ≃ Fin (2 ^ (h + 1)) :=
      { toFun := fun p => ⟨2 * p.1.val + if p.2 then 1 else 0, by
          have := p.1.isLt; rw [hpow]; cases p.2 <;> simp <;> omega⟩
        invFun := fun y => (⟨y.val / 2, by have hylt : y.val < 2 * 2 ^ h := (by rw [← hpow]; exact y.isLt); omega⟩, decide (y.val % 2 = 1))
        left_inv := by
          rintro ⟨⟨y1, hy1⟩, b⟩
          cases b <;> ext <;> simp <;> omega
        right_inv := by
          intro ⟨y, hy⟩
          ext
          simp only
          have hylt : y < 2 * 2 ^ h := by rw [← hpow]; exact hy
          by_cases hmod : y % 2 = 1 <;> simp [hmod] <;> omega }
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ y1 : Fin (2 ^ h), ∀ b : Bool,
        sgn (dot (h + 1) x (e (y1, b)).val) * sgn (dot (h + 1) x' (e (y1, b)).val) =
        (sgn (dot h (x / 2) y1.val) * sgn (dot h (x' / 2) y1.val)) *
          (sgn (x.testBit 0 && b) * sgn (x'.testBit 0 && b)) := by
      intro y1 b
      have heval : (e (y1, b)).val / 2 = y1.val := by
        cases b <;> simp [e] <;> omega
      have he0 : (e (y1, b)).val.testBit 0 = b := by
        rw [testBit_zero_eq]
        cases b <;> simp [e] <;> omega
      rw [dot_succ, dot_succ, heval, he0]
      simp only [sgn_xor]
      ring
    simp_rw [hterm]
    have hsum_b : (∑ b : Bool, sgn (x.testBit 0 && b) * sgn (x'.testBit 0 && b)) =
        if x.testBit 0 = x'.testBit 0 then (2 : ℤ) else 0 := by
      cases x.testBit 0 <;> cases x'.testBit 0 <;> decide
    have hfactor : (∑ y1 : Fin (2 ^ h), ∑ b : Bool,
        (sgn (dot h (x / 2) y1.val) * sgn (dot h (x' / 2) y1.val)) *
          (sgn (x.testBit 0 && b) * sgn (x'.testBit 0 && b))) =
        (∑ y1 : Fin (2 ^ h), sgn (dot h (x / 2) y1.val) * sgn (dot h (x' / 2) y1.val)) *
          (∑ b : Bool, sgn (x.testBit 0 && b) * sgn (x'.testBit 0 && b)) := by
      rw [Finset.sum_mul]
      congr 1
      ext y1
      rw [← Finset.mul_sum]
    rw [hfactor, hsum_b]
    rw [ih (x / 2) (x' / 2) (by rw [hpow] at hx; omega) (by rw [hpow] at hx'; omega)]
    have hdiv : x = x' ↔ x / 2 = x' / 2 ∧ x.testBit 0 = x'.testBit 0 := by
      rw [testBit_zero_eq, testBit_zero_eq]
      constructor
      · intro h0; subst h0; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        have hmod : x % 2 = x' % 2 := by
          rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx0 <;>
            rcases Nat.mod_two_eq_zero_or_one x' with hx'0 | hx'0 <;> simp_all
        omega
    by_cases h1 : x / 2 = x' / 2 <;> by_cases h2 : x.testBit 0 = x'.testBit 0
    · have hxx' : x = x' := hdiv.mpr ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos hxx', pow_succ]
    · have hxx' : x ≠ x' := fun h => h2 (hdiv.mp h).2
      rw [if_pos h1, if_neg h2, if_neg hxx', mul_zero]
    · have hxx' : x ≠ x' := fun h => h1 (hdiv.mp h).1
      rw [if_neg h1, if_neg hxx', zero_mul]
    · have hxx' : x ≠ x' := fun h => h1 (hdiv.mp h).1
      rw [if_neg h1, if_neg hxx', zero_mul]

lemma eq_of_dot_eq (h : ℕ) {x x' : Fin (2 ^ h)}
    (heq : ∀ y : Fin (2 ^ h), dot h y.val x.val = dot h y.val x'.val) : x = x' := by
  have hsum : (∑ y : Fin (2 ^ h), sgn (dot h x.val y.val) * sgn (dot h x'.val y.val)) = (2 ^ h : ℤ) := by
    have : ∀ y : Fin (2 ^ h), sgn (dot h x.val y.val) * sgn (dot h x'.val y.val) = 1 := by
      intro y
      rw [dot_comm h x.val y.val, dot_comm h x'.val y.val, heq y, sgn_mul_self]
    simp [this]
  rw [sum_dot_mul h x.val x'.val x.isLt x'.isLt] at hsum
  have hpos : (2 ^ h : ℤ) ≠ 0 := by positivity
  by_cases hxx' : x.val = x'.val
  · exact Fin.ext hxx'
  · simp [hxx'] at hsum
    exact absurd hsum.symm hpos

lemma sum_sq_cs {α : Type*} (A : Finset α) (g : α → ℤ) :
    (∑ x ∈ A, g x) ^ 2 ≤ (A.card : ℤ) * ∑ x ∈ A, g x ^ 2 ∧
    ((∑ x ∈ A, g x) ^ 2 = (A.card : ℤ) * ∑ x ∈ A, g x ^ 2 → ∀ x ∈ A, ∀ y ∈ A, g x = g y) := by
  have hid : ∑ x ∈ A, ∑ y ∈ A, (g x - g y) ^ 2 =
      2 * ((A.card : ℤ) * ∑ x ∈ A, g x ^ 2 - (∑ x ∈ A, g x) ^ 2) := by
    have hsplit : ∑ x ∈ A, ∑ y ∈ A, (g x - g y) ^ 2 =
        (∑ x ∈ A, ∑ _y ∈ A, g x ^ 2) - (∑ x ∈ A, ∑ y ∈ A, 2 * g x * g y) +
          (∑ _x ∈ A, ∑ y ∈ A, g y ^ 2) := by
      have hexp : ∀ x y : α, (g x - g y) ^ 2 = g x ^ 2 - 2 * g x * g y + g y ^ 2 := fun x y => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross : ∑ x ∈ A, ∑ y ∈ A, 2 * g x * g y = 2 * (∑ x ∈ A, g x) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      congr 1; ext x; congr 1; ext y; ring
    have hleft : ∑ x ∈ A, ∑ _y ∈ A, g x ^ 2 = (A.card : ℤ) * ∑ x ∈ A, g x ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have hright : ∑ _x ∈ A, ∑ y ∈ A, g y ^ 2 = (A.card : ℤ) * ∑ y ∈ A, g y ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, hcross, hleft, hright]
    ring
  have hnonneg : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, (g x - g y) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  refine ⟨by linarith, fun heq x hx y hy => ?_⟩
  have hz : ∑ a ∈ A, ∑ b ∈ A, (g a - g b) ^ 2 = 0 := by linarith
  have hz1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp hz x hx
  have hz2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz1 y hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz2)

lemma sum_sgn_eq_card_mul {α : Type*} (A : Finset α) (g : α → Bool) (d : Bool)
    (h : ∑ c ∈ A, sgn (g c) = (A.card : ℤ) * sgn d) : ∀ c ∈ A, g c = d := by
  have hz : ∑ c ∈ A, (1 - sgn (g c) * sgn d) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul, h]
    have hsq : sgn d * sgn d = 1 := sgn_mul_self d
    nlinarith
  have hnonneg : ∀ c ∈ A, 0 ≤ 1 - sgn (g c) * sgn d := by
    intro c _
    cases g c <;> cases d <;> decide
  intro c hc
  have hc0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hz c hc
  exact (sgn_mul_eq_one_iff (g c) d).mp (by linarith)

abbrev I (a b : ℕ) := Fin (2 ^ a) × (Fin (2 ^ b) × Fin (2 ^ b))
abbrev Bank (a b : ℕ) := (I a b → Fin (2 ^ a) × Bool) × (Fin (2 ^ a) → I a b → Bool)

def H {a b : ℕ} (i c : I a b) : Bool :=
  Bool.xor (dot a i.1.val c.1.val)
    (Bool.xor (dot b i.2.1.val c.2.1.val) (dot b i.2.2.val c.2.2.val))

def row {a b : ℕ} (u : Fin (2 ^ a)) (i : I a b) : Bool :=
  Bool.xor (dot a u.val i.1.val) (dot b i.2.1.val i.2.2.val)

def col {a b : ℕ} (c : I a b) : Fin (2 ^ a) × Bool :=
  (c.1, dot b c.2.1.val c.2.2.val)

def W {a b : ℕ} (f : I a b → Bool) (c : I a b) : ℤ :=
  ∑ i : I a b, sgn (f i) * sgn (H i c)

lemma sgn_H {a b : ℕ} (i c : I a b) :
    sgn (H i c) = sgn (dot a i.1.val c.1.val) * sgn (dot b i.2.1.val c.2.1.val) * sgn (dot b i.2.2.val c.2.2.val) := by
  simp only [H, sgn_xor]
  ring

lemma sum_H_col {a b : ℕ} (i j : I a b) :
    (∑ c : I a b, sgn (H i c) * sgn (H j c)) = if i = j then ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, sgn_H]
  have h1 : ∀ c1 : Fin (2 ^ a), ∀ c21 : Fin (2 ^ b), ∀ c22 : Fin (2 ^ b),
      (sgn (dot a i.1.val c1.val) * sgn (dot b i.2.1.val c21.val) * sgn (dot b i.2.2.val c22.val)) *
      (sgn (dot a j.1.val c1.val) * sgn (dot b j.2.1.val c21.val) * sgn (dot b j.2.2.val c22.val)) =
      (sgn (dot a i.1.val c1.val) * sgn (dot a j.1.val c1.val)) *
      ((sgn (dot b i.2.1.val c21.val) * sgn (dot b j.2.1.val c21.val)) *
       (sgn (dot b i.2.2.val c22.val) * sgn (dot b j.2.2.val c22.val))) := by
    intro c1 c21 c22; ring
  simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_dot_mul a i.1.val j.1.val i.1.isLt j.1.isLt]
  rw [sum_dot_mul b i.2.1.val j.2.1.val i.2.1.isLt j.2.1.isLt]
  rw [sum_dot_mul b i.2.2.val j.2.2.val i.2.2.isLt j.2.2.isLt]
  by_cases h1eq : i.1 = j.1 <;> by_cases h2eq : i.2.1 = j.2.1 <;> by_cases h3eq : i.2.2 = j.2.2
  · have hij : i = j := by ext <;> simp_all [Fin.ext_iff]
    rw [if_pos (Fin.val_injective.eq_iff.mpr h1eq), if_pos (Fin.val_injective.eq_iff.mpr h2eq),
      if_pos (Fin.val_injective.eq_iff.mpr h3eq), if_pos hij]
    push_cast; ring
  · have hij : i ≠ j := fun h => h3eq (congrArg (fun p : I a b => p.2.2) h)
    simp [hij, Fin.val_injective.ne h3eq]
  · have hij : i ≠ j := fun h => h2eq (congrArg (fun p : I a b => p.2.1) h)
    simp [hij, Fin.val_injective.ne h2eq]
  · have hij : i ≠ j := fun h => h2eq (congrArg (fun p : I a b => p.2.1) h)
    simp [hij, Fin.val_injective.ne h2eq]
  · have hij : i ≠ j := fun h => h1eq (congrArg Prod.fst h)
    simp [hij, Fin.val_injective.ne h1eq]
  · have hij : i ≠ j := fun h => h1eq (congrArg Prod.fst h)
    simp [hij, Fin.val_injective.ne h1eq]
  · have hij : i ≠ j := fun h => h1eq (congrArg Prod.fst h)
    simp [hij, Fin.val_injective.ne h1eq]
  · have hij : i ≠ j := fun h => h1eq (congrArg Prod.fst h)
    simp [hij, Fin.val_injective.ne h1eq]

lemma sum_W_sq {a b : ℕ} (f : I a b → Bool) :
    ∑ c : I a b, W f c ^ 2 = ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) ^ 2 := by
  have hexp : ∀ c : I a b, W f c ^ 2 = ∑ i : I a b, ∑ j : I a b, sgn (f i) * sgn (f j) * (sgn (H i c) * sgn (H j c)) := by
    intro c
    simp only [W, sq, Finset.sum_mul, Finset.mul_sum]
    congr 1; ext i; congr 1; ext j; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ i : I a b, ∑ c : I a b, ∑ j : I a b, sgn (f i) * sgn (f j) * (sgn (H i c) * sgn (H j c)) =
      ∑ j : I a b, sgn (f i) * sgn (f j) * ∑ c : I a b, sgn (H i c) * sgn (H j c) := by
    intro i
    rw [Finset.sum_comm]
    congr 1; ext j
    rw [← Finset.mul_sum]
  simp_rw [hswap, sum_H_col]
  have hdiag : ∀ i : I a b, ∑ j : I a b, sgn (f i) * sgn (f j) *
      (if i = j then ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) else 0) =
      ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) := by
    intro i
    have : ∀ j : I a b, sgn (f i) * sgn (f j) *
        (if i = j then ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) else 0) =
        if j = i then ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) else 0 := by
      intro j
      by_cases hij : j = i
      · subst hij; simp [sgn_mul_self]
      · simp [hij, Ne.symm hij]
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  push_cast; ring

lemma W_inv {a b : ℕ} (f : I a b → Bool) (i : I a b) :
    ∑ c : I a b, W f c * sgn (H i c) = ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) * sgn (f i) := by
  simp only [W, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ j : I a b, ∑ c : I a b, sgn (f j) * sgn (H j c) * sgn (H i c) =
      sgn (f j) * ∑ c : I a b, sgn (H j c) * sgn (H i c) := by
    intro j; rw [Finset.mul_sum]; congr 1; ext c; ring
  simp_rw [h1, sum_H_col]
  have h2 : ∀ j : I a b, sgn (f j) * (if j = i then ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) else 0) =
      if j = i then ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) * sgn (f i) else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [mul_comm]
    · simp [hji]
  simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma count_eq_sum_sgn {a b : ℕ} (P : Bank a b) :
    (2 * (Finset.univ.sum (fun c : I a b => (Finset.univ.filter (fun i : I a b =>
      Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card)) : ℤ) -
      ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) ^ 2 =
    ∑ c : I a b, sgn (P.1 c).2 * W (P.2 (P.1 c).1) c := by
  have hc : ∀ c : I a b, (2 * ((Finset.univ.filter (fun i : I a b =>
      Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card : ℤ)) -
      ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) =
      sgn (P.1 c).2 * W (P.2 (P.1 c).1) c := by
    intro c
    have hcard : ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) = ∑ _i : I a b, (1 : ℤ) := by
      simp [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    have hfilt : (2 * ((Finset.univ.filter (fun i : I a b =>
        Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card : ℤ)) =
        ∑ i : I a b, if Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c then (2 : ℤ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hfilt, hcard, ← Finset.sum_sub_distrib]
    simp only [W, Finset.mul_sum]
    congr 1; ext i
    cases P.2 (P.1 c).1 i <;> cases (P.1 c).2 <;> cases H i c <;> decide
  have hN2 : ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) ^ 2 = ∑ _c : I a b, ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) := by
    simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  push_cast
  rw [Finset.mul_sum]
  have hN2' : (2 ^ a * (2 ^ b) ^ 2 : ℤ) ^ 2 = ∑ _c : I a b, (2 ^ a * (2 ^ b) ^ 2 : ℤ) := by
    exact_mod_cast hN2
  rw [hN2', ← Finset.sum_sub_distrib]
  congr 1; ext c
  exact_mod_cast hc c

lemma parseval_equality {a b : ℕ} (P : Bank a b)
    (hcnt : 2 * (Finset.univ.sum (fun c : I a b => (Finset.univ.filter (fun i : I a b =>
      Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card)) =
      (2 ^ a * (2 ^ b) ^ 2) * (2 ^ a * (2 ^ b) ^ 2 + 2 ^ a * 2 ^ b)) :
    (∀ u : Fin (2 ^ a), (Finset.univ.filter (fun c : I a b => (P.1 c).1 = u)).card = (2 ^ b) ^ 2) ∧
    (∀ u : Fin (2 ^ a), ∀ c : I a b, (P.1 c).1 ≠ u → W (P.2 u) c = 0) ∧
    (∀ u : Fin (2 ^ a), ∀ c : I a b, (P.1 c).1 = u → W (P.2 u) c = sgn (P.1 c).2 * ((2 ^ a * 2 ^ b : ℕ) : ℤ)) := by
  let t : ℤ := (2 ^ a : ℕ)
  let s : ℤ := (2 ^ b : ℕ)
  let N : ℤ := (2 ^ a * (2 ^ b) ^ 2 : ℕ)
  have hN_eq : N = t * s ^ 2 := by simp [N, t, s]
  have hN_pos : 0 < N := by positivity
  have ht_pos : 0 < t := by positivity
  have hs_pos : 0 < s := by positivity
  let C : Fin (2 ^ a) → Finset (I a b) := fun u => Finset.univ.filter (fun c : I a b => (P.1 c).1 = u)
  let S : Fin (2 ^ a) → ℤ := fun u => ∑ c ∈ C u, sgn (P.1 c).2 * W (P.2 u) c
  have hsum_S : ∑ u : Fin (2 ^ a), S u = N * t * s := by
    have hsplit : ∑ u : Fin (2 ^ a), S u = ∑ c : I a b, sgn (P.1 c).2 * W (P.2 (P.1 c).1) c := by
      simp only [S, C]
      rw [← Finset.sum_fiberwise Finset.univ (fun c : I a b => (P.1 c).1)
        (fun c => sgn (P.1 c).2 * W (P.2 (P.1 c).1) c)]
      congr 1; ext u
      apply Finset.sum_congr rfl
      intro c hc
      rw [(Finset.mem_filter.mp hc).2]
    rw [hsplit, ← count_eq_sum_sgn P]
    have hcntZ : (2 * (Finset.univ.sum (fun c : I a b => (Finset.univ.filter (fun i : I a b =>
        Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card)) : ℤ) = N * (N + t * s) := by
      dsimp only [N, t, s]; exact_mod_cast hcnt
    rw [hcntZ]
    ring
  have hsum_k : ∑ u : Fin (2 ^ a), ((C u).card : ℤ) = N := by
    have := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (fun c : I a b => (P.1 c).1)
    simp only [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin] at this
    dsimp only [N]
    have hthis : ∑ u : Fin (2 ^ a), (C u).card = 2 ^ a * (2 ^ b) ^ 2 := by
      simpa [sq, mul_assoc] using this
    exact_mod_cast hthis
  have hcs1 := sum_sq_cs (Finset.univ : Finset (Fin (2 ^ a))) S
  have hcs1_card : ((Finset.univ : Finset (Fin (2 ^ a))).card : ℤ) = t := by simp [t]
  rw [hcs1_card] at hcs1
  have hcs_u : ∀ u : Fin (2 ^ a), S u ^ 2 ≤ ((C u).card : ℤ) * ∑ c ∈ C u, W (P.2 u) c ^ 2 ∧
      ((C u).card : ℤ) * ∑ c ∈ C u, W (P.2 u) c ^ 2 ≤ ((C u).card : ℤ) * N ^ 2 := by
    intro u
    have hcu := (sum_sq_cs (C u) (fun c => sgn (P.1 c).2 * W (P.2 u) c)).1
    have hsq_eq : ∀ c : I a b, (sgn (P.1 c).2 * W (P.2 u) c) ^ 2 = W (P.2 u) c ^ 2 := by
      intro c; rw [mul_pow, sgn_sq, one_mul]
    simp_rw [hsq_eq] at hcu
    have hsub : ∑ c ∈ C u, W (P.2 u) c ^ 2 ≤ N ^ 2 := by
      rw [← sum_W_sq (P.2 u)]
      exact Finset.sum_le_univ_sum_of_nonneg (fun c => sq_nonneg _)
    exact ⟨hcu, mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)⟩
  have hsum_S_sq : ∑ u : Fin (2 ^ a), S u ^ 2 ≤ N * N ^ 2 := by
    calc ∑ u : Fin (2 ^ a), S u ^ 2
        ≤ ∑ u : Fin (2 ^ a), ((C u).card : ℤ) * N ^ 2 :=
          Finset.sum_le_sum (fun u _ => (hcs_u u).1.trans (hcs_u u).2)
      _ = (∑ u : Fin (2 ^ a), ((C u).card : ℤ)) * N ^ 2 := by rw [← Finset.sum_mul]
      _ = N * N ^ 2 := by rw [hsum_k]
  have htop : (N * t * s) ^ 2 = t * (N * N ^ 2) := by rw [hN_eq]; ring
  have hS_sq_eq : ∑ u : Fin (2 ^ a), S u ^ 2 = N * N ^ 2 := by
    have hle := hcs1.1
    rw [hsum_S] at hle
    nlinarith
  have hS_const : ∀ u v : Fin (2 ^ a), S u = S v := by
    intro u v
    exact hcs1.2 (by rw [hsum_S, hS_sq_eq, htop]) u (Finset.mem_univ u) v (Finset.mem_univ v)
  have hS_val : ∀ u : Fin (2 ^ a), S u = N * s := by
    intro u
    have hsum_u : ∑ v : Fin (2 ^ a), S v = t * S u := by
      have : ∀ v : Fin (2 ^ a), S v = S u := fun v => hS_const v u
      simp [this, Finset.sum_const, t]
    rw [hsum_S] at hsum_u
    have : t * S u = t * (N * s) := by linarith
    exact mul_left_cancel₀ ht_pos.ne' this
  have h_u_eq : ∀ u : Fin (2 ^ a),
      S u ^ 2 = ((C u).card : ℤ) * ∑ c ∈ C u, W (P.2 u) c ^ 2 ∧
      ((C u).card : ℤ) * ∑ c ∈ C u, W (P.2 u) c ^ 2 = ((C u).card : ℤ) * N ^ 2 := by
    have hdiff_zero : ∑ u : Fin (2 ^ a), (((C u).card : ℤ) * N ^ 2 - S u ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_k, hS_sq_eq, sub_self]
    have hdiff_nonneg : ∀ u ∈ Finset.univ, 0 ≤ ((C u).card : ℤ) * N ^ 2 - S u ^ 2 := by
      intro u _
      have := (hcs_u u).1.trans (hcs_u u).2
      linarith
    intro u
    have hu0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_zero u (Finset.mem_univ u)
    have h1 := (hcs_u u).1
    have h2 := (hcs_u u).2
    constructor <;> linarith
  have hk_val : ∀ u : Fin (2 ^ a), (C u).card = (2 ^ b) ^ 2 := by
    intro u
    have h1 := (h_u_eq u).1.trans (h_u_eq u).2
    rw [hS_val u] at h1
    have hN2_pos : N ^ 2 ≠ 0 := by positivity
    have h2 : (N * s) ^ 2 = s ^ 2 * N ^ 2 := by ring
    rw [h2] at h1
    have hkZ : ((C u).card : ℤ) = s ^ 2 := mul_right_cancel₀ hN2_pos h1.symm
    dsimp only [s] at hkZ
    exact_mod_cast hkZ
  have hW_out : ∀ u : Fin (2 ^ a), ∀ c : I a b, (P.1 c).1 ≠ u → W (P.2 u) c = 0 := by
    intro u c hcne
    have hsum_in : ∑ d ∈ C u, W (P.2 u) d ^ 2 = N ^ 2 := by
      have hkpos : ((C u).card : ℤ) ≠ 0 := by rw [hk_val u]; positivity
      exact mul_left_cancel₀ hkpos (h_u_eq u).2
    have hsum_out : ∑ d ∈ Finset.univ \ C u, W (P.2 u) d ^ 2 = 0 := by
      have htot := sum_W_sq (P.2 u)
      have hpart := Finset.sum_sdiff (Finset.subset_univ (C u)) (f := fun d => W (P.2 u) d ^ 2)
      change (∑ d ∈ Finset.univ \ C u, W (P.2 u) d ^ 2) + (∑ d ∈ C u, W (P.2 u) d ^ 2) = _ at hpart
      linarith
    have hc_mem : c ∈ Finset.univ \ C u := by simp [C, hcne]
    have hcz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum_out c hc_mem
    exact sq_eq_zero_iff.mp hcz
  have hW_in : ∀ u : Fin (2 ^ a), ∀ c : I a b, (P.1 c).1 = u →
      W (P.2 u) c = sgn (P.1 c).2 * ((2 ^ a * 2 ^ b : ℕ) : ℤ) := by
    intro u c hcu
    have hcs_eq := (sum_sq_cs (C u) (fun d => sgn (P.1 d).2 * W (P.2 u) d)).2
    have hsq_eq : ∀ d : I a b, (sgn (P.1 d).2 * W (P.2 u) d) ^ 2 = W (P.2 u) d ^ 2 := by
      intro d; rw [mul_pow, sgn_sq, one_mul]
    simp_rw [hsq_eq] at hcs_eq
    have hconst := hcs_eq (h_u_eq u).1
    have hsum_c : S u = ((C u).card : ℤ) * (sgn (P.1 c).2 * W (P.2 u) c) := by
      have hc_mem : c ∈ C u := by simp [C, hcu]
      have : ∀ d ∈ C u, sgn (P.1 d).2 * W (P.2 u) d = sgn (P.1 c).2 * W (P.2 u) c :=
        fun d hd => hconst d hd c hc_mem
      simp only [S]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [hS_val u, hk_val u] at hsum_c
    have hts : sgn (P.1 c).2 * W (P.2 u) c = t * s := by
      have hs2_pos : ((2 ^ b) ^ 2 : ℤ) ≠ 0 := by positivity
      have hN_eq2 : N * s = (((2 ^ b) ^ 2 : ℕ) : ℤ) * (t * s) := by
        rw [hN_eq]; dsimp only [t, s]; push_cast; ring
      rw [hN_eq2] at hsum_c
      exact mul_left_cancel₀ hs2_pos hsum_c.symm
    have hW := congrArg (fun z => sgn (P.1 c).2 * z) hts
    change sgn (P.1 c).2 * (sgn (P.1 c).2 * W (P.2 u) c) = sgn (P.1 c).2 * (t * s) at hW
    rw [← mul_assoc, sgn_mul_self, one_mul] at hW
    rw [hW]
    simp [t, s]
  exact ⟨hk_val, hW_out, hW_in⟩

lemma inversion_of_fits {a b : ℕ} (P : Bank a b)
    (hW_out : ∀ u : Fin (2 ^ a), ∀ c : I a b, (P.1 c).1 ≠ u → W (P.2 u) c = 0)
    (hW_in : ∀ u : Fin (2 ^ a), ∀ c : I a b, (P.1 c).1 = u → W (P.2 u) c = sgn (P.1 c).2 * ((2 ^ a * 2 ^ b : ℕ) : ℤ))
    (u : Fin (2 ^ a)) (i : I a b) :
    ((2 ^ b : ℕ) : ℤ) * sgn (P.2 u i) =
      ∑ c ∈ Finset.univ.filter (fun c : I a b => (P.1 c).1 = u), sgn (P.1 c).2 * sgn (H i c) := by
  have hinv := W_inv (P.2 u) i
  have hsplit : ∑ c : I a b, W (P.2 u) c * sgn (H i c) =
      ∑ c ∈ Finset.univ.filter (fun c : I a b => (P.1 c).1 = u),
        ((2 ^ a * 2 ^ b : ℕ) : ℤ) * (sgn (P.1 c).2 * sgn (H i c)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : I a b => (P.1 c).1 = u)]
    have hz : ∑ c ∈ Finset.univ.filter (fun c : I a b => ¬ (P.1 c).1 = u), W (P.2 u) c * sgn (H i c) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      rw [hW_out u c (Finset.mem_filter.mp hc).2, zero_mul]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl
    intro c hc
    rw [hW_in u c (Finset.mem_filter.mp hc).2]
    ring
  rw [hsplit, ← Finset.mul_sum] at hinv
  have hN_fac : ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) * sgn (P.2 u i) =
      ((2 ^ a * 2 ^ b : ℕ) : ℤ) * (((2 ^ b : ℕ) : ℤ) * sgn (P.2 u i)) := by
    push_cast; ring
  rw [hN_fac] at hinv
  have hpos : ((2 ^ a * 2 ^ b : ℕ) : ℤ) ≠ 0 := by positivity
  exact (mul_left_cancel₀ hpos hinv).symm

lemma sum_known_col {a b : ℕ} (u : Fin (2 ^ a)) (i : I a b) :
    ∑ c21 : Fin (2 ^ b), ∑ c22 : Fin (2 ^ b),
      sgn (dot b c21.val c22.val) * sgn (H i (u, c21, c22)) =
    ((2 ^ b : ℕ) : ℤ) * sgn (row u i) := by
  simp only [sgn_H, row, sgn_xor]
  have hfac : ∀ c21 : Fin (2 ^ b), ∀ c22 : Fin (2 ^ b),
      sgn (dot b c21.val c22.val) *
        (sgn (dot a i.1.val u.val) * sgn (dot b i.2.1.val c21.val) * sgn (dot b i.2.2.val c22.val)) =
      sgn (dot a u.val i.1.val) *
        ((sgn (dot b c22.val c21.val) * sgn (dot b i.2.1.val c21.val)) * sgn (dot b i.2.2.val c22.val)) := by
    intro c21 c22
    rw [dot_comm a i.1.val u.val, dot_comm b c21.val c22.val]
    ring
  simp_rw [hfac, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ c22 : Fin (2 ^ b),
      (∑ c21 : Fin (2 ^ b), (sgn (dot b c22.val c21.val) * sgn (dot b i.2.1.val c21.val)) *
        sgn (dot b i.2.2.val c22.val)) =
      if c22 = i.2.1 then ((2 ^ b : ℕ) : ℤ) * sgn (dot b i.2.2.val i.2.1.val) else 0 := by
    intro c22
    rw [← Finset.sum_mul, sum_dot_mul b c22.val i.2.1.val c22.isLt i.2.1.isLt]
    by_cases h : c22 = i.2.1
    · subst h; simp
    · simp [h, Fin.val_injective.ne h]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [dot_comm b i.2.2.val i.2.1.val]
  ring

lemma sum_col_z {a b : ℕ} (u : Fin (2 ^ a)) (z : Fin (2 ^ b)) (i : I a b) :
    ∑ c21 : Fin (2 ^ b), sgn (dot b c21.val z.val) * sgn (H i (u, c21, z)) =
      if i.2.1 = z then ((2 ^ b : ℕ) : ℤ) * sgn (Bool.xor (dot a u.val i.1.val) (dot b i.2.2.val z.val)) else 0 := by
  simp only [sgn_H, sgn_xor]
  have hfac : ∀ c21 : Fin (2 ^ b),
      sgn (dot b c21.val z.val) *
        (sgn (dot a i.1.val u.val) * sgn (dot b i.2.1.val c21.val) * sgn (dot b i.2.2.val z.val)) =
      (sgn (dot a u.val i.1.val) * sgn (dot b i.2.2.val z.val)) *
        (sgn (dot b z.val c21.val) * sgn (dot b i.2.1.val c21.val)) := by
    intro c21
    rw [dot_comm a i.1.val u.val, dot_comm b c21.val z.val]
    ring
  simp_rw [hfac, ← Finset.mul_sum, sum_dot_mul b z.val i.2.1.val z.isLt i.2.1.isLt]
  by_cases h : i.2.1 = z
  · subst h; simp [mul_comm]
  · simp [h, Fin.val_injective.ne (Ne.symm h)]

def ValidParam {a : ℕ} (X U : Finset (Fin (2 ^ a))) : Type :=
  { p : Equiv.Perm { u : Fin (2 ^ a) // u ∈ U } × ({ u : Fin (2 ^ a) // u ∈ U } → Bool) //
    ∀ u : { u : Fin (2 ^ a) // u ∈ U }, ∀ x ∈ X,
      Bool.xor (p.2 u) (dot a x.val (p.1 u).val.val) = dot a u.val.val x.val }

noncomputable instance {a : ℕ} (X U : Finset (Fin (2 ^ a))) : Fintype (ValidParam X U) :=
  inferInstanceAs (Fintype { p : Equiv.Perm { u : Fin (2 ^ a) // u ∈ U } × ({ u : Fin (2 ^ a) // u ∈ U } → Bool) //
    ∀ u : { u : Fin (2 ^ a) // u ∈ U }, ∀ x ∈ X,
      Bool.xor (p.2 u) (dot a x.val (p.1 u).val.val) = dot a u.val.val x.val })

def sig {a : ℕ} (X : Finset (Fin (2 ^ a))) (u : Fin (2 ^ a)) : Finset (Fin (2 ^ a) × Fin (2 ^ a)) :=
  (X.product X).filter (fun xy => dot a u.val xy.1.val ≠ dot a u.val xy.2.val)

lemma sig_eq_iff_exists_eps {a : ℕ} (X : Finset (Fin (2 ^ a))) (hX : X.Nonempty) (u v : Fin (2 ^ a)) :
    sig X u = sig X v ↔ ∃ ε : Bool, ∀ x ∈ X, Bool.xor ε (dot a x.val v.val) = dot a u.val x.val := by
  constructor
  · intro hsig
    rcases hX with ⟨x0, hx0⟩
    refine ⟨Bool.xor (dot a u.val x0.val) (dot a x0.val v.val), fun x hx => ?_⟩
    have hmem : (x0, x) ∈ sig X u ↔ (x0, x) ∈ sig X v := by rw [hsig]
    simp only [sig, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, hx0, hx,
      and_self, true_and] at hmem
    rw [dot_comm a x0.val v.val, dot_comm a x.val v.val]
    cases h1 : dot a u.val x0.val <;> cases h2 : dot a u.val x.val <;>
      cases h3 : dot a v.val x0.val <;> cases h4 : dot a v.val x.val <;> simp_all
  · rintro ⟨ε, hε⟩
    ext ⟨x, y⟩
    simp only [sig, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    constructor
    · rintro ⟨⟨hx, hy⟩, hne⟩
      refine ⟨⟨hx, hy⟩, ?_⟩
      have hx' := hε x hx
      have hy' := hε y hy
      rw [dot_comm a x.val v.val] at hx'
      rw [dot_comm a y.val v.val] at hy'
      cases ε <;> cases h1 : dot a v.val x.val <;> cases h2 : dot a v.val y.val <;> simp_all
    · rintro ⟨⟨hx, hy⟩, hne⟩
      refine ⟨⟨hx, hy⟩, ?_⟩
      have hx' := hε x hx
      have hy' := hε y hy
      rw [dot_comm a x.val v.val] at hx'
      rw [dot_comm a y.val v.val] at hy'
      cases ε <;> cases h1 : dot a v.val x.val <;> cases h2 : dot a v.val y.val <;> simp_all

lemma card_validParam {a : ℕ} (X U : Finset (Fin (2 ^ a))) :
    Fintype.card (ValidParam X U) =
      (if X = ∅ then 2 ^ U.card else 1) *
        (U.image (sig X)).prod (fun v => ((U.filter (fun u => sig X u = v)).card).factorial) := by
  by_cases hX : X = ∅
  · subst hX
    have heqv : ValidParam (∅ : Finset (Fin (2 ^ a))) U ≃
        Equiv.Perm { u : Fin (2 ^ a) // u ∈ U } × ({ u : Fin (2 ^ a) // u ∈ U } → Bool) :=
      { toFun := fun p => p.1
        invFun := fun p => ⟨p, fun _ _ hx => False.elim (Finset.notMem_empty _ hx)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqv, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
    have hprod : (U.image (sig (∅ : Finset (Fin (2 ^ a))))).prod
        (fun v => ((U.filter (fun u => sig (∅ : Finset (Fin (2 ^ a))) u = v)).card).factorial) =
        U.card.factorial := by
      by_cases hU : U = ∅
      · subst hU; simp
      · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
        have himg : U.image (sig (∅ : Finset (Fin (2 ^ a)))) = {∅} := by
          ext v; simp only [Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun ⟨u, _, hu⟩ => hu.symm.trans (by simp [sig]),
            fun hv => ⟨hne.choose, hne.choose_spec, by simp [sig, hv]⟩⟩
        rw [himg, Finset.prod_singleton]
        have hfilt : U.filter (fun u => sig (∅ : Finset (Fin (2 ^ a))) u = ∅) = U := by
          ext u; simp [sig]
        rw [hfilt]
    rw [hprod, if_pos rfl, mul_comm]
  · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
    rcases hXne with ⟨x0, hx0⟩
    let FiberPerm := { π : Equiv.Perm { u : Fin (2 ^ a) // u ∈ U } //
      ∀ u : { u : Fin (2 ^ a) // u ∈ U }, sig X (π u).val = sig X u.val }
    have heqv1 : ValidParam X U ≃ FiberPerm :=
      { toFun := fun ⟨⟨π, ε⟩, hcond⟩ => ⟨π, fun u =>
          (sig_eq_iff_exists_eps X ⟨x0, hx0⟩ (π u).val u.val).mpr ⟨ε u, fun x hx => by
            have h0 := hcond u x hx
            change Bool.xor (ε u) (dot a x.val (π u).val.val) = dot a u.val.val x.val at h0
            rw [dot_comm a x.val (π u).val.val] at h0
            rw [dot_comm a x.val u.val.val]
            cases he : ε u <;> cases h1 : dot a (π u).val.val x.val <;> cases h2 : dot a u.val.val x.val <;> simp_all⟩⟩
        invFun := fun ⟨π, hsig⟩ =>
          ⟨⟨π, fun u => Bool.xor (dot a u.val.val x0.val) (dot a x0.val (π u).val.val)⟩,
           fun u x hx => by
             obtain ⟨ε, hε⟩ := (sig_eq_iff_exists_eps X ⟨x0, hx0⟩ u.val (π u).val).mp (hsig u).symm
             have h0 := hε x0 hx0
             have hx' := hε x hx
             cases ε <;> cases h1 : dot a u.val.val x0.val <;> cases h2 : dot a x0.val (π u).val.val <;>
               cases h3 : dot a x.val (π u).val.val <;> cases h4 : dot a u.val.val x.val <;> simp_all⟩
        left_inv := by
          rintro ⟨⟨π, ε⟩, hcond⟩
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · ext u
            have h0 := hcond u x0 hx0
            cases ε u <;> cases h1 : dot a x0.val (π u).val.val <;> cases h2 : dot a u.val.val x0.val <;> simp_all
        right_inv := by
          rintro ⟨π, hsig⟩; rfl }
    let PiFib := ∀ v : U.image (sig X),
      Equiv.Perm { u : { u : Fin (2 ^ a) // u ∈ U } // sig X u.val = v.val }
    have heqv2 : FiberPerm ≃ PiFib :=
      { toFun := fun ⟨π, hsig⟩ v =>
          { toFun := fun ⟨u, hu⟩ => ⟨π u, by rw [hsig, hu]⟩
            invFun := fun ⟨u, hu⟩ => ⟨π.symm u, by
              have := hsig (π.symm u)
              simp only [Equiv.apply_symm_apply] at this
              rw [← this, hu]⟩
            left_inv := fun ⟨u, hu⟩ => by ext; simp
            right_inv := fun ⟨u, hu⟩ => by ext; simp }
        invFun := fun f =>
          ⟨{ toFun := fun u => (f ⟨sig X u.val, Finset.mem_image_of_mem _ u.2⟩ ⟨u, rfl⟩).1
             invFun := fun u => ((f ⟨sig X u.val, Finset.mem_image_of_mem _ u.2⟩).symm ⟨u, rfl⟩).1
             left_inv := fun u => by
               let v : U.image (sig X) := ⟨sig X u.val, Finset.mem_image_of_mem _ u.2⟩
               let y := f v ⟨u, rfl⟩
               have hy : sig X y.1.val = v.val := y.2
               have hcast : ∀ (v1 v2 : U.image (sig X)) (hv : v1 = v2) (w : { w : { w : Fin (2 ^ a) // w ∈ U } // sig X w.val = v1.val }),
                   ((f v1).symm w).1 = ((f v2).symm ⟨w.1, hv ▸ w.2⟩).1 := by
                 rintro v1 _ rfl w; rfl
               have hv_eq : (⟨sig X y.1.val, Finset.mem_image_of_mem _ y.1.2⟩ : U.image (sig X)) = v := Subtype.ext hy
               change ((f ⟨sig X y.1.val, Finset.mem_image_of_mem _ y.1.2⟩).symm ⟨y.1, rfl⟩).1 = u
               rw [hcast _ v hv_eq ⟨y.1, rfl⟩]
               exact congrArg Subtype.val ((f v).left_inv ⟨u, rfl⟩)
             right_inv := fun u => by
               let v : U.image (sig X) := ⟨sig X u.val, Finset.mem_image_of_mem _ u.2⟩
               let y := (f v).symm ⟨u, rfl⟩
               have hy : sig X y.1.val = v.val := y.2
               have hcast : ∀ (v1 v2 : U.image (sig X)) (hv : v1 = v2) (w : { w : { w : Fin (2 ^ a) // w ∈ U } // sig X w.val = v1.val }),
                   (f v1 w).1 = (f v2 ⟨w.1, hv ▸ w.2⟩).1 := by
                 rintro v1 _ rfl w; rfl
               have hv_eq : (⟨sig X y.1.val, Finset.mem_image_of_mem _ y.1.2⟩ : U.image (sig X)) = v := Subtype.ext hy
               change (f ⟨sig X y.1.val, Finset.mem_image_of_mem _ y.1.2⟩ ⟨y.1, rfl⟩).1 = u
               rw [hcast _ v hv_eq ⟨y.1, rfl⟩]
               exact congrArg Subtype.val ((f v).right_inv ⟨u, rfl⟩) },
           fun u => (f ⟨sig X u.val, Finset.mem_image_of_mem _ u.2⟩ ⟨u, rfl⟩).2⟩
        left_inv := fun ⟨π, hsig⟩ => by ext u; rfl
        right_inv := fun f => by
          funext v
          apply Equiv.ext
          rintro ⟨u, hu⟩
          apply Subtype.ext
          have hcast : ∀ (v1 v2 : U.image (sig X)) (hv : v1 = v2) (w : { w : { w : Fin (2 ^ a) // w ∈ U } // sig X w.val = v1.val }),
              (f v1 w).1 = (f v2 ⟨w.1, hv ▸ w.2⟩).1 := by
            rintro v1 _ rfl w; rfl
          have hv_eq : (⟨sig X u.val, Finset.mem_image_of_mem _ u.2⟩ : U.image (sig X)) = v := Subtype.ext hu
          exact hcast _ v hv_eq ⟨u, rfl⟩ }
    rw [Fintype.card_congr heqv1, Fintype.card_congr heqv2, Fintype.card_pi]
    have hfib : ∀ v : U.image (sig X),
        Fintype.card (Equiv.Perm { u : { u : Fin (2 ^ a) // u ∈ U } // sig X u.val = v.val }) =
          ((U.filter (fun u => sig X u = v.val)).card).factorial := by
      intro v
      rw [Fintype.card_perm]
      congr 1
      let ef : { u : { u : Fin (2 ^ a) // u ∈ U } // sig X u.val = v.val } ≃
          { u : Fin (2 ^ a) // u ∈ U.filter (fun u => sig X u = v.val) } :=
        { toFun := fun u => ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.2⟩⟩
          invFun := fun u => ⟨⟨u.1, (Finset.mem_filter.mp u.2).1⟩, (Finset.mem_filter.mp u.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr ef, Fintype.card_coe]
    simp_rw [hfib]
    rw [Finset.prod_coe_sort (U.image (sig X)) (fun v => (U.filter (fun u => sig X u = v)).card.factorial)]
    simp [hX]

def fits {a b : ℕ} (z : Fin (2 ^ b)) (X U : Finset (Fin (2 ^ a))) (P : Bank a b) : Prop :=
  (2 * (Finset.univ.sum (fun c : I a b => (Finset.univ.filter (fun i : I a b =>
    Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card)) =
    (2 ^ a * (2 ^ b) ^ 2) * (2 ^ a * (2 ^ b) ^ 2 + 2 ^ a * 2 ^ b)) ∧
  (∀ u i, i.2.1 ≠ z ∨ i.1 ∈ X → P.2 u i = row u i) ∧
  (∀ c, c.2.2 ≠ z ∨ c.1 ∉ U → P.1 c = col c)

noncomputable def toBank {a b : ℕ} (z : Fin (2 ^ b)) (X U : Finset (Fin (2 ^ a)))
    (p : ValidParam X U) : Bank a b :=
  (fun c => if h : c.1 ∈ U ∧ c.2.2 = z then
      let u := p.1.1.symm ⟨c.1, h.1⟩
      (u.val, Bool.xor (p.1.2 u) (dot b z.val c.2.1.val))
    else col c,
   fun u i => if h : u ∈ U ∧ i.2.1 = z ∧ i.1 ∉ X then
      let u' : { u : Fin (2 ^ a) // u ∈ U } := ⟨u, h.1⟩
      Bool.xor (p.1.2 u') (Bool.xor (dot a i.1.val (p.1.1 u').val.val) (dot b i.2.2.val z.val))
    else row u i)

lemma toBank_fits {a b : ℕ} (z : Fin (2 ^ b)) (X U : Finset (Fin (2 ^ a))) (p : ValidParam X U) :
    fits z X U (toBank z X U p) := by
  let P := toBank z X U p
  refine ⟨?_, ?_, ?_⟩
  · have hsum : ∑ c : I a b, sgn (P.1 c).2 * W (P.2 (P.1 c).1) c =
        ((2 ^ a * (2 ^ b) ^ 2 : ℕ) : ℤ) * ((2 ^ a * 2 ^ b : ℕ) : ℤ) := by
      have hterm : ∀ c : I a b, sgn (P.1 c).2 * W (P.2 (P.1 c).1) c = ((2 ^ a * 2 ^ b : ℕ) : ℤ) := by
        intro c
        by_cases hc : c.1 ∈ U ∧ c.2.2 = z
        · let u := p.1.1.symm ⟨c.1, hc.1⟩
          have hP1 : P.1 c = (u.val, Bool.xor (p.1.2 u) (dot b z.val c.2.1.val)) := by
            simp [P, toBank, hc, u]
          have hpiu : (p.1.1 u).val = c.1 := by simp [u]
          have hW : W (P.2 u.val) c = sgn (P.1 c).2 * ((2 ^ a * 2 ^ b : ℕ) : ℤ) := by
            simp only [W]
            rw [Fintype.sum_prod_type]
            have h1 : ∀ i1 : Fin (2 ^ a), ∑ i2 : Fin (2 ^ b) × Fin (2 ^ b), sgn (P.2 u.val (i1, i2)) * sgn (H (i1, i2) c) =
                ((2 ^ b : ℕ) : ℤ) * sgn (P.1 c).2 := by
              intro i1
              rw [Fintype.sum_prod_type]
              have h21 : ∀ i21 : Fin (2 ^ b), ∑ i22 : Fin (2 ^ b), sgn (P.2 u.val (i1, i21, i22)) * sgn (H (i1, i21, i22) c) =
                  if i21 = z then ((2 ^ b : ℕ) : ℤ) * sgn (P.1 c).2 else 0 := by
                intro i21
                by_cases hiz : i21 = z
                · have hP2 : ∀ i22 : Fin (2 ^ b), P.2 u.val (i1, i21, i22) =
                      Bool.xor (p.1.2 u) (Bool.xor (dot a i1.val c.1.val) (dot b i22.val z.val)) := by
                    intro i22
                    by_cases hiX : i1 ∈ X
                    · simp only [P, toBank, u.2, hiz, hiX, not_true_eq_false, and_false, ↓reduceDIte, row]
                      have hcond := p.2 u i1 hiX
                      change Bool.xor (p.1.2 u) (dot a i1.val (p.1.1 u).val.val) = dot a u.val.val i1.val at hcond
                      rw [hpiu] at hcond
                      rw [← hcond, dot_comm b i22.val z.val, Bool.xor_assoc]
                    · simp [P, toBank, u.2, hiz, hiX, hpiu]
                  have hterm22 : ∀ i22 : Fin (2 ^ b), sgn (P.2 u.val (i1, i21, i22)) * sgn (H (i1, i21, i22) c) =
                      sgn (P.1 c).2 := by
                    intro i22
                    rw [hP2 i22, hP1, sgn_H]
                    simp only [sgn_xor, hiz, hc.2]
                    have hmul1 : sgn (dot a i1.val c.1.val) * sgn (dot a i1.val c.1.val) = 1 := sgn_mul_self _
                    have hmul2 : sgn (dot b i22.val z.val) * sgn (dot b i22.val z.val) = 1 := sgn_mul_self _
                    calc sgn (p.1.2 u) * (sgn (dot a i1.val c.1.val) * sgn (dot b i22.val z.val)) *
                          (sgn (dot a i1.val c.1.val) * sgn (dot b z.val c.2.1.val) * sgn (dot b i22.val z.val))
                        = (sgn (p.1.2 u) * sgn (dot b z.val c.2.1.val)) *
                          (sgn (dot a i1.val c.1.val) * sgn (dot a i1.val c.1.val)) *
                          (sgn (dot b i22.val z.val) * sgn (dot b i22.val z.val)) := by ring
                      _ = sgn (p.1.2 u) * sgn (dot b z.val c.2.1.val) := by rw [hmul1, hmul2]; ring
                  simp_rw [hterm22, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hiz, ite_true]
                · have hP2 : ∀ i22 : Fin (2 ^ b), P.2 u.val (i1, i21, i22) = row u.val (i1, i21, i22) := by
                    intro i22; simp [P, toBank, hiz]
                  have hterm22 : ∀ i22 : Fin (2 ^ b), sgn (P.2 u.val (i1, i21, i22)) * sgn (H (i1, i21, i22) c) =
                      (sgn (dot a u.val.val i1.val) * sgn (dot a i1.val c.1.val) * sgn (dot b i21.val c.2.1.val)) *
                        (sgn (dot b i21.val i22.val) * sgn (dot b z.val i22.val)) := by
                    intro i22
                    rw [hP2 i22, row, sgn_H, hc.2, dot_comm b i22.val z.val]
                    simp only [sgn_xor]
                    ring
                  simp_rw [hterm22, ← Finset.mul_sum, sum_dot_mul b i21.val z.val i21.isLt z.isLt]
                  simp [hiz, Fin.val_injective.ne hiz]
              simp_rw [h21, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
          rw [hP1] at hW ⊢
          rw [hW, ← mul_assoc, sgn_mul_self, one_mul]
        · have hP1 : P.1 c = col c := by simp [P, toBank, hc]
          rw [hP1, col]
          have hW : W (P.2 c.1) c = sgn (dot b c.2.1.val c.2.2.val) * ((2 ^ a * 2 ^ b : ℕ) : ℤ) := by
            simp only [W]
            rw [Fintype.sum_prod_type]
            have h1 : ∀ i1 : Fin (2 ^ a), ∑ i2 : Fin (2 ^ b) × Fin (2 ^ b), sgn (P.2 c.1 (i1, i2)) * sgn (H (i1, i2) c) =
                ((2 ^ b : ℕ) : ℤ) * (sgn (dot a c.1.val i1.val) * sgn (dot a i1.val c.1.val) * sgn (dot b c.2.1.val c.2.2.val)) := by
              intro i1
              rw [Fintype.sum_prod_type]
              by_cases hcU : c.1 ∈ U
              · have hc22 : c.2.2 ≠ z := fun h => hc ⟨hcU, h⟩
                have h21 : ∀ i21 : Fin (2 ^ b), ∑ i22 : Fin (2 ^ b), sgn (P.2 c.1 (i1, i21, i22)) * sgn (H (i1, i21, i22) c) =
                    if i21 = c.2.2 then ((2 ^ b : ℕ) : ℤ) * sgn (dot a c.1.val i1.val) * sgn (dot a i1.val c.1.val) * sgn (dot b c.2.1.val c.2.2.val) else 0 := by
                  intro i21
                  by_cases hiz : i21 = z
                  · have hterm22 : ∀ i22 : Fin (2 ^ b),
                        sgn (P.2 c.1 (i1, i21, i22)) * sgn (H (i1, i21, i22) c) =
                        (sgn (if i1 ∈ X then dot a c.1.val i1.val
                              else Bool.xor (p.1.2 ⟨c.1, hcU⟩) (dot a i1.val (p.1.1 ⟨c.1, hcU⟩).val.val)) *
                          sgn (dot a i1.val c.1.val) * sgn (dot b i21.val c.2.1.val)) *
                          (sgn (dot b z.val i22.val) * sgn (dot b c.2.2.val i22.val)) := by
                      intro i22
                      by_cases hiX : i1 ∈ X
                      · simp only [P, toBank, hcU, hiz, hiX, not_true_eq_false, and_false, ↓reduceDIte, row, sgn_H]
                        simp only [sgn_xor, ite_true]
                        rw [dot_comm b z.val i22.val, dot_comm b c.2.2.val i22.val]
                        ring
                      · simp only [P, toBank, hcU, hiz, hiX, not_false_eq_true, and_true, ↓reduceDIte, sgn_H]
                        simp only [sgn_xor, ite_false]
                        rw [dot_comm b i22.val z.val, dot_comm b c.2.2.val i22.val]
                        ring
                    simp_rw [hterm22, ← Finset.mul_sum, sum_dot_mul b z.val c.2.2.val z.isLt c.2.2.isLt]
                    have hne1 : i21 ≠ c.2.2 := by rw [hiz]; exact hc22.symm
                    simp [hne1, Fin.val_injective.ne hc22.symm]
                  · have hP2 : ∀ i22 : Fin (2 ^ b), P.2 c.1 (i1, i21, i22) = row c.1 (i1, i21, i22) := by
                      intro i22; simp [P, toBank, hiz]
                    have hterm22 : ∀ i22 : Fin (2 ^ b), sgn (P.2 c.1 (i1, i21, i22)) * sgn (H (i1, i21, i22) c) =
                        (sgn (dot a c.1.val i1.val) * sgn (dot a i1.val c.1.val) * sgn (dot b i21.val c.2.1.val)) *
                          (sgn (dot b i21.val i22.val) * sgn (dot b c.2.2.val i22.val)) := by
                      intro i22
                      rw [hP2 i22, row, sgn_H, dot_comm b c.2.2.val i22.val]
                      simp only [sgn_xor]
                      ring
                    simp_rw [hterm22, ← Finset.mul_sum, sum_dot_mul b i21.val c.2.2.val i21.isLt c.2.2.isLt]
                    by_cases h : i21 = c.2.2
                    · subst h; simp only [ite_true]; rw [dot_comm b c.2.2.val c.2.1.val]; push_cast; ring
                    · simp [h, Fin.val_injective.ne h]
                simp_rw [h21, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                ring
              · have hP2 : ∀ i21 i22 : Fin (2 ^ b), P.2 c.1 (i1, i21, i22) = row c.1 (i1, i21, i22) := by
                  intro i21 i22; simp [P, toBank, hcU]
                have h21 : ∀ i21 : Fin (2 ^ b), ∑ i22 : Fin (2 ^ b), sgn (P.2 c.1 (i1, i21, i22)) * sgn (H (i1, i21, i22) c) =
                    if i21 = c.2.2 then ((2 ^ b : ℕ) : ℤ) * sgn (dot a c.1.val i1.val) * sgn (dot a i1.val c.1.val) * sgn (dot b c.2.1.val c.2.2.val) else 0 := by
                  intro i21
                  have hterm22 : ∀ i22 : Fin (2 ^ b), sgn (P.2 c.1 (i1, i21, i22)) * sgn (H (i1, i21, i22) c) =
                      (sgn (dot a c.1.val i1.val) * sgn (dot a i1.val c.1.val) * sgn (dot b i21.val c.2.1.val)) *
                        (sgn (dot b i21.val i22.val) * sgn (dot b c.2.2.val i22.val)) := by
                    intro i22
                    rw [hP2 i21 i22, row, sgn_H, dot_comm b c.2.2.val i22.val]
                    simp only [sgn_xor]
                    ring
                  simp_rw [hterm22, ← Finset.mul_sum, sum_dot_mul b i21.val c.2.2.val i21.isLt c.2.2.isLt]
                  by_cases h : i21 = c.2.2
                  · subst h; simp only [ite_true]; rw [dot_comm b c.2.2.val c.2.1.val]; push_cast; ring
                  · simp [h, Fin.val_injective.ne h]
                simp_rw [h21, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                ring
            have h1' : ∀ i1 : Fin (2 ^ a), ∑ i2 : Fin (2 ^ b) × Fin (2 ^ b), sgn (P.2 c.1 (i1, i2)) * sgn (H (i1, i2) c) =
                ((2 ^ b : ℕ) : ℤ) * sgn (dot b c.2.1.val c.2.2.val) := by
              intro i1
              rw [h1 i1, dot_comm a c.1.val i1.val]
              have hmul : sgn (dot a i1.val c.1.val) * sgn (dot a i1.val c.1.val) = 1 := sgn_mul_self _
              calc ((2 ^ b : ℕ) : ℤ) * (sgn (dot a i1.val c.1.val) * sgn (dot a i1.val c.1.val) * sgn (dot b c.2.1.val c.2.2.val))
                  = ((2 ^ b : ℕ) : ℤ) * ((sgn (dot a i1.val c.1.val) * sgn (dot a i1.val c.1.val)) * sgn (dot b c.2.1.val c.2.2.val)) := by ring
                _ = ((2 ^ b : ℕ) : ℤ) * sgn (dot b c.2.1.val c.2.2.val) := by rw [hmul, one_mul]
            simp_rw [h1', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
          rw [hW, ← mul_assoc, sgn_mul_self, one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hdiff := count_eq_sum_sgn P
    rw [hsum, sub_eq_iff_eq_add] at hdiff
    have hcntZ : (2 * (Finset.univ.sum (fun c : I a b => (Finset.univ.filter (fun i : I a b =>
        Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card)) : ℤ) =
        ((2 ^ a * (2 ^ b) ^ 2) * (2 ^ a * (2 ^ b) ^ 2 + 2 ^ a * 2 ^ b) : ℕ) := by
      rw [hdiff]
      push_cast; ring
    exact_mod_cast hcntZ
  · intro u i hi
    simp only [P, toBank]
    split_ifs with h
    · exfalso; rcases hi with hi | hi <;> tauto
    · rfl
  · intro c hc
    simp only [P, toBank]
    split_ifs with h
    · exfalso; rcases hc with hc | hc <;> tauto
    · rfl

lemma toBank_inj {a b : ℕ} (z : Fin (2 ^ b)) (X U : Finset (Fin (2 ^ a))) :
    Function.Injective (toBank z X U) := by
  intro p1 p2 heq
  have h1 : (toBank z X U p1).1 = (toBank z X U p2).1 := congrArg Prod.fst heq
  apply Subtype.ext
  apply Prod.ext
  · apply Equiv.ext
    intro u
    let c : I a b := ((p1.1.1 u).val, ⟨0, Nat.two_pow_pos b⟩, z)
    have hc : c.1 ∈ U ∧ c.2.2 = z := ⟨(p1.1.1 u).2, rfl⟩
    have hc1 := congrFun h1 c
    dsimp only [c] at hc1
    have hc1' : u = p2.1.1.symm (p1.1.1 u) ∧
        Bool.xor (p1.1.2 u) (dot b z.val 0) = Bool.xor (p2.1.2 (p2.1.1.symm (p1.1.1 u))) (dot b z.val 0) := by
      simpa [toBank, hc] using hc1
    have hres := congrArg p2.1.1 hc1'.1
    simp only [Equiv.apply_symm_apply] at hres
    exact hres.symm
  · ext u
    let c : I a b := ((p1.1.1 u).val, ⟨0, Nat.two_pow_pos b⟩, z)
    have hc : c.1 ∈ U ∧ c.2.2 = z := ⟨(p1.1.1 u).2, rfl⟩
    have hc1 := congrFun h1 c
    dsimp only [c] at hc1
    have hc1' : u = p2.1.1.symm (p1.1.1 u) ∧
        Bool.xor (p1.1.2 u) (dot b z.val 0) = Bool.xor (p2.1.2 (p2.1.1.symm (p1.1.1 u))) (dot b z.val 0) := by
      simpa [toBank, hc] using hc1
    have h2 := hc1'.2
    rw [← hc1'.1, dot_zero_right, Bool.xor_false, Bool.xor_false] at h2
    exact h2

lemma fits_surj {a b : ℕ} (z : Fin (2 ^ b)) (X U : Finset (Fin (2 ^ a)))
    (P : Bank a b) (hP : fits z X U P) :
    ∃ p : ValidParam X U, toBank z X U p = P := by
  classical
  have hpe := parseval_equality P hP.1
  have hk := hpe.1
  have hinv := inversion_of_fits P hpe.2.1 hpe.2.2
  have hnotU : ∀ u : Fin (2 ^ a), u ∉ U →
      Finset.univ.filter (fun c : I a b => (P.1 c).1 = u) = Finset.univ.filter (fun c : I a b => c.1 = u) := by
    intro u hu
    symm
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.subset_iff]
      intro c hc
      have hc1 : c.1 = u := (Finset.mem_filter.mp hc).2
      have hcP : P.1 c = col c := hP.2.2 c (Or.inr (by rw [hc1]; exact hu))
      simp [hcP, col, hc1]
    · rw [hk u]
      have hcard_u : (Finset.univ.filter (fun c : I a b => c.1 = u)).card = (2 ^ b) ^ 2 := by
        let e : Fin (2 ^ b) × Fin (2 ^ b) ≃ { c : I a b // c ∈ Finset.univ.filter (fun c : I a b => c.1 = u) } :=
          { toFun := fun p => ⟨(u, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            invFun := fun c => c.1.2
            left_inv := fun _ => rfl
            right_inv := fun c => by
              have hc1 : c.1.1 = u := (Finset.mem_filter.mp c.2).2
              apply Subtype.ext; apply Prod.ext; exact hc1.symm; rfl }
        rw [← Fintype.card_coe]
        rw [← Fintype.card_congr e]
        simp [Fintype.card_prod, Fintype.card_fin, sq]
      rw [hcard_u]
  have hU_closed : ∀ c : I a b, c.1 ∈ U → c.2.2 = z → (P.1 c).1 ∈ U := by
    intro c hcU hcz
    by_contra hnot
    have hmem : c ∈ Finset.univ.filter (fun d : I a b => (P.1 d).1 = (P.1 c).1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩
    rw [hnotU (P.1 c).1 hnot] at hmem
    have hc1 : c.1 = (P.1 c).1 := (Finset.mem_filter.mp hmem).2
    exact hnot (hc1 ▸ hcU)
  let C_star : Fin (2 ^ a) → Finset (I a b) := fun u =>
    Finset.univ.filter (fun c : I a b => (P.1 c).1 = u ∧ c.2.2 = z)
  have hC_star_card : ∀ u ∈ U, (C_star u).card = 2 ^ b := by
    intro u hu
    let C_known : Finset (I a b) := Finset.univ.filter (fun c : I a b => c.1 = u ∧ c.2.2 ≠ z)
    have hpart : Finset.univ.filter (fun c : I a b => (P.1 c).1 = u) = C_known ∪ C_star u := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, C_known, C_star]
      constructor
      · intro hcu
        by_cases hcz : c.2.2 = z
        · exact Or.inr ⟨hcu, hcz⟩
        · have hcP := hP.2.2 c (Or.inl hcz)
          rw [hcP, col] at hcu
          exact Or.inl ⟨hcu, hcz⟩
      · rintro (⟨hc1, hcz⟩ | ⟨hcu, _⟩)
        · have hcP := hP.2.2 c (Or.inl hcz)
          simp [hcP, col, hc1]
        · exact hcu
    have hdisj : Disjoint C_known (C_star u) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact (Finset.mem_filter.mp hc1).2.2 (Finset.mem_filter.mp hc2).2.2
    have hknown_card : C_known.card = (2 ^ b) * (2 ^ b - 1) := by
      let e : Fin (2 ^ b) × { c22 : Fin (2 ^ b) // c22 ≠ z } ≃ { c : I a b // c ∈ C_known } :=
        { toFun := fun p => ⟨(u, p.1, p.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, p.2.2⟩⟩
          invFun := fun c => (c.1.2.1, ⟨c.1.2.2, (Finset.mem_filter.mp c.2).2.2⟩)
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun c => by
            have hc1 : c.1.1 = u := (Finset.mem_filter.mp c.2).2.1
            apply Subtype.ext; apply Prod.ext; exact hc1.symm; rfl }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
      have hcard_ne : Fintype.card { c22 : Fin (2 ^ b) // c22 ≠ z } = 2 ^ b - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        simp
      rw [hcard_ne]
    have htot := hk u
    rw [hpart, Finset.card_union_of_disjoint hdisj, hknown_card] at htot
    have hpow1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hpow2 : 2 ^ b ≤ 2 ^ b * 2 ^ b := Nat.le_mul_self _
    have : 2 ^ b * (2 ^ b - 1) + (C_star u).card = 2 ^ b * 2 ^ b := by
      rw [← sq]; exact htot
    have hmul : 2 ^ b * (2 ^ b - 1) = 2 ^ b * 2 ^ b - 2 ^ b := Nat.mul_sub_one _ _
    omega
  have hC_star_sum : ∀ u ∈ U, ∀ i1 : Fin (2 ^ a), ∀ i22 : Fin (2 ^ b),
      ((2 ^ b : ℕ) : ℤ) * sgn (P.2 u (i1, z, i22)) =
      ∑ c ∈ C_star u, sgn (P.1 c).2 * sgn (H (i1, z, i22) c) := by
    intro u hu i1 i22
    have hinv_u := hinv u (i1, z, i22)
    have hpart : Finset.univ.filter (fun c : I a b => (P.1 c).1 = u) =
        Finset.univ.filter (fun c : I a b => c.1 = u ∧ c.2.2 ≠ z) ∪ C_star u := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, C_star]
      constructor
      · intro hcu
        by_cases hcz : c.2.2 = z
        · exact Or.inr ⟨hcu, hcz⟩
        · have hcP := hP.2.2 c (Or.inl hcz)
          rw [hcP, col] at hcu
          exact Or.inl ⟨hcu, hcz⟩
      · rintro (⟨hc1, hcz⟩ | ⟨hcu, _⟩)
        · have hcP := hP.2.2 c (Or.inl hcz)
          simp [hcP, col, hc1]
        · exact hcu
    have hdisj : Disjoint (Finset.univ.filter (fun c : I a b => c.1 = u ∧ c.2.2 ≠ z)) (C_star u) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact (Finset.mem_filter.mp hc1).2.2 (Finset.mem_filter.mp hc2).2.2
    rw [hpart, Finset.sum_union hdisj] at hinv_u
    have hknown_sum : ∑ c ∈ Finset.univ.filter (fun c : I a b => c.1 = u ∧ c.2.2 ≠ z),
        sgn (P.1 c).2 * sgn (H (i1, z, i22) c) = 0 := by
      have hrewrite : ∑ c ∈ Finset.univ.filter (fun c : I a b => c.1 = u ∧ c.2.2 ≠ z),
          sgn (P.1 c).2 * sgn (H (i1, z, i22) c) =
          ∑ c22 : Fin (2 ^ b), if c22 = z then 0 else
            ∑ c21 : Fin (2 ^ b), sgn (dot b c21.val c22.val) * sgn (H (i1, z, i22) (u, c21, c22)) := by
        rw [Finset.sum_filter]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have h1 : ∀ c1 : Fin (2 ^ a), ∑ c21 : Fin (2 ^ b), ∑ c22 : Fin (2 ^ b),
            (if c1 = u ∧ c22 ≠ z then sgn (P.1 (c1, c21, c22)).2 * sgn (H (i1, z, i22) (c1, c21, c22)) else 0) =
            if c1 = u then ∑ c22 : Fin (2 ^ b), if c22 = z then 0 else
              ∑ c21 : Fin (2 ^ b), sgn (dot b c21.val c22.val) * sgn (H (i1, z, i22) (u, c21, c22)) else 0 := by
          intro c1
          by_cases hc1 : c1 = u
          · subst hc1
            rw [if_pos rfl, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c22 _ => ?_)
            by_cases hc22 : c22 = z
            · simp [hc22]
            · rw [if_neg hc22]
              refine Finset.sum_congr rfl (fun c21 _ => ?_)
              have hcP := hP.2.2 (c1, c21, c22) (Or.inl hc22)
              simp [hcP, col, hc22]
          · rw [if_neg hc1]
            apply Finset.sum_eq_zero; intro c21 _
            apply Finset.sum_eq_zero; intro c22 _
            simp [hc1]
        simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hrewrite]
      have htot_known := sum_known_col u (i1, z, i22)
      rw [Finset.sum_comm] at htot_known
      have hz_known := sum_col_z u z (i1, z, i22)
      simp only [ite_true] at hz_known
      have hsplit2 : ∑ c22 : Fin (2 ^ b), ∑ c21 : Fin (2 ^ b),
          sgn (dot b c21.val c22.val) * sgn (H (i1, z, i22) (u, c21, c22)) =
          (∑ c22 : Fin (2 ^ b), if c22 = z then 0 else
            ∑ c21 : Fin (2 ^ b), sgn (dot b c21.val c22.val) * sgn (H (i1, z, i22) (u, c21, c22))) +
          ∑ c21 : Fin (2 ^ b), sgn (dot b c21.val z.val) * sgn (H (i1, z, i22) (u, c21, z)) := by
        have hz_ite : ∑ c21 : Fin (2 ^ b), sgn (dot b c21.val z.val) * sgn (H (i1, z, i22) (u, c21, z)) =
            ∑ c22 : Fin (2 ^ b), if c22 = z then
              ∑ c21 : Fin (2 ^ b), sgn (dot b c21.val z.val) * sgn (H (i1, z, i22) (u, c21, z)) else 0 := by
          simp
        rw [hz_ite, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun c22 _ => ?_)
        split_ifs with h <;> simp [h]
      rw [htot_known, hz_known] at hsplit2
      have hrow_eq : row u (i1, z, i22) = Bool.xor (dot a u.val i1.val) (dot b i22.val z.val) := by
        simp [row, dot_comm b z.val i22.val]
      rw [hrow_eq] at hsplit2
      linarith
    rw [hknown_sum, zero_add] at hinv_u
    exact hinv_u
  have hε_eq : ∀ u : { u : Fin (2 ^ a) // u ∈ U }, ∀ c ∈ C_star u.val,
      (P.1 c).2 = Bool.xor (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩)) (dot b z.val c.2.1.val) := by
    intro u c hc
    have h0 := hC_star_sum u.val u.2 ⟨0, Nat.two_pow_pos a⟩ ⟨0, Nat.two_pow_pos b⟩
    have hrew : ∑ d ∈ C_star u.val, sgn (P.1 d).2 * sgn (H (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩) d) =
        ∑ d ∈ C_star u.val, sgn (Bool.xor (P.1 d).2 (dot b z.val d.2.1.val)) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hdz : d.2.2 = z := (Finset.mem_filter.mp hd).2.2
      rw [sgn_H, hdz]
      dsimp only
      rw [dot_zero_left, dot_zero_left]
      cases (P.1 d).2 <;> cases dot b z.val d.2.1.val <;> decide
    have hcard_eq : ((2 ^ b : ℕ) : ℤ) = ((C_star u.val).card : ℤ) := by
      rw [hC_star_card u.val u.2]
    rw [hrew] at h0
    conv_lhs at h0 => rw [hcard_eq]
    have hbit := sum_sgn_eq_card_mul (C_star u.val)
      (fun d => Bool.xor (P.1 d).2 (dot b z.val d.2.1.val))
      (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩))
      h0.symm c hc
    cases h1 : (P.1 c).2 <;>
      cases h2 : P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩) <;>
      cases h3 : dot b z.val c.2.1.val <;> simp_all
  have hc1_const : ∀ u : { u : Fin (2 ^ a) // u ∈ U }, ∃ v : { v : Fin (2 ^ a) // v ∈ U },
      ∀ c ∈ C_star u.val, c.1 = v.val := by
    intro u
    have hne : (C_star u.val).Nonempty := by
      rw [← Finset.card_pos, hC_star_card u.val u.2]
      exact Nat.two_pow_pos b
    rcases hne with ⟨c0, hc0⟩
    have hc0_U : c0.1 ∈ U := by
      by_contra hnot
      have hcP := hP.2.2 c0 (Or.inr hnot)
      have hc1 : (P.1 c0).1 = u.val := (Finset.mem_filter.mp hc0).2.1
      rw [hcP, col] at hc1
      exact hnot (hc1 ▸ u.2)
    refine ⟨⟨c0.1, hc0_U⟩, fun c hc => ?_⟩
    apply eq_of_dot_eq a
    intro i1
    have hi := hC_star_sum u.val u.2 i1 ⟨0, Nat.two_pow_pos b⟩
    have hrew : ∑ d ∈ C_star u.val, sgn (P.1 d).2 * sgn (H (i1, z, ⟨0, Nat.two_pow_pos b⟩) d) =
        sgn (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩)) *
          ∑ d ∈ C_star u.val, sgn (dot a i1.val d.1.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [hε_eq u d hd, sgn_H]
      have hdz : d.2.2 = z := (Finset.mem_filter.mp hd).2.2
      dsimp only
      rw [hdz, dot_zero_left]
      cases P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩) <;>
        cases dot a i1.val d.1.val <;> cases dot b z.val d.2.1.val <;> decide
    have hcard_eq : ((2 ^ b : ℕ) : ℤ) = ((C_star u.val).card : ℤ) := by
      rw [hC_star_card u.val u.2]
    rw [hrew] at hi
    conv_lhs at hi => rw [hcard_eq]
    have hmul : ∑ d ∈ C_star u.val, sgn (dot a i1.val d.1.val) =
        ((C_star u.val).card : ℤ) *
          (sgn (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩)) *
            sgn (P.2 u.val (i1, z, ⟨0, Nat.two_pow_pos b⟩))) := by
      have hhi := congrArg (fun w => sgn (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩)) * w) hi
      calc ∑ d ∈ C_star u.val, sgn (dot a i1.val d.1.val)
          = (sgn (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩)) *
              sgn (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩))) *
              ∑ d ∈ C_star u.val, sgn (dot a i1.val d.1.val) := by rw [sgn_mul_self, one_mul]
        _ = sgn (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩)) *
              (sgn (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩)) *
                ∑ d ∈ C_star u.val, sgn (dot a i1.val d.1.val)) := by ring
        _ = sgn (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩)) *
              (((C_star u.val).card : ℤ) * sgn (P.2 u.val (i1, z, ⟨0, Nat.two_pow_pos b⟩))) := by rw [← hhi]
        _ = ((C_star u.val).card : ℤ) *
              (sgn (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩)) *
                sgn (P.2 u.val (i1, z, ⟨0, Nat.two_pow_pos b⟩))) := by ring
    have hbit := sum_sgn_eq_card_mul (C_star u.val) (fun d => dot a i1.val d.1.val)
      (Bool.xor (P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩))
        (P.2 u.val (i1, z, ⟨0, Nat.two_pow_pos b⟩)))
      (by simpa [sgn_xor] using hmul)
    rw [hbit c hc, hbit c0 hc0]
  choose π_fun hπ_fun using hc1_const
  have hC_star_eq : ∀ u : { u : Fin (2 ^ a) // u ∈ U },
      C_star u.val = Finset.univ.filter (fun d : I a b => d.1 = (π_fun u).val ∧ d.2.2 = z) := by
    intro u
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, hπ_fun u d hd, (Finset.mem_filter.mp hd).2.2⟩
    · rw [hC_star_card u.val u.2]
      let S_u := Finset.univ.filter (fun d : I a b => d.1 = (π_fun u).val ∧ d.2.2 = z)
      let e : Fin (2 ^ b) ≃ { d : I a b // d ∈ S_u } :=
        { toFun := fun c21 => ⟨((π_fun u).val, c21, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
          invFun := fun d => d.1.2.1
          left_inv := fun _ => rfl
          right_inv := fun d => by
            have hd := (Finset.mem_filter.mp d.2).2
            apply Subtype.ext; apply Prod.ext; exact hd.1.symm; apply Prod.ext; rfl; exact hd.2.symm }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hπ_inj : Function.Injective π_fun := by
    intro u1 u2 heq
    have hne : (C_star u1.val).Nonempty := by
      rw [← Finset.card_pos, hC_star_card u1.val u1.2]
      exact Nat.two_pow_pos b
    rcases hne with ⟨c, hc⟩
    have hc1 := hπ_fun u1 c hc
    have hc_in_2 : c ∈ C_star u2.val := by
      rw [hC_star_eq u2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, by rw [← heq]; exact hc1, (Finset.mem_filter.mp hc).2.2⟩
    exact Subtype.ext ((Finset.mem_filter.mp hc).2.1.symm.trans (Finset.mem_filter.mp hc_in_2).2.1)
  let π : Equiv.Perm { u : Fin (2 ^ a) // u ∈ U } :=
    Equiv.ofBijective π_fun ((Fintype.bijective_iff_injective_and_card π_fun).mpr ⟨hπ_inj, rfl⟩)
  let ε : { u : Fin (2 ^ a) // u ∈ U } → Bool := fun u => P.2 u.val (⟨0, Nat.two_pow_pos a⟩, z, ⟨0, Nat.two_pow_pos b⟩)
  have hP2_z : ∀ u : { u : Fin (2 ^ a) // u ∈ U }, ∀ i1 : Fin (2 ^ a), ∀ i22 : Fin (2 ^ b),
      P.2 u.val (i1, z, i22) = Bool.xor (ε u) (Bool.xor (dot a i1.val (π u).val.val) (dot b i22.val z.val)) := by
    intro u i1 i22
    have hsum := hC_star_sum u.val u.2 i1 i22
    have hrew : ∑ c ∈ C_star u.val, sgn (P.1 c).2 * sgn (H (i1, z, i22) c) =
        ((C_star u.val).card : ℤ) * sgn (Bool.xor (ε u) (Bool.xor (dot a i1.val (π u).val.val) (dot b i22.val z.val))) := by
      have hconst : ∀ c ∈ C_star u.val, sgn (P.1 c).2 * sgn (H (i1, z, i22) c) =
          sgn (Bool.xor (ε u) (Bool.xor (dot a i1.val (π u).val.val) (dot b i22.val z.val))) := by
        intro c hc
        rw [hε_eq u c hc, sgn_H, hπ_fun u c hc, (Finset.mem_filter.mp hc).2.2]
        simp only [sgn_xor]
        have h1 : sgn (dot b z.val c.2.1.val) * sgn (dot b z.val c.2.1.val) = 1 := sgn_mul_self _
        have hπ : (π u).val.val = (π_fun u).val.val :=
          congrArg Fin.val (congrArg Subtype.val (Equiv.ofBijective_apply π_fun _ u))
        calc (sgn (ε u) * sgn (dot b z.val c.2.1.val)) *
              (sgn (dot a i1.val (π_fun u).val.val) * sgn (dot b z.val c.2.1.val) * sgn (dot b i22.val z.val))
            = sgn (ε u) * sgn (dot a i1.val (π_fun u).val.val) * sgn (dot b i22.val z.val) *
              (sgn (dot b z.val c.2.1.val) * sgn (dot b z.val c.2.1.val)) := by ring
          _ = sgn (ε u) * sgn (dot a i1.val (π u).val.val) * sgn (dot b i22.val z.val) := by rw [h1, hπ, mul_one]
          _ = sgn (ε u) * (sgn (dot a i1.val (π u).val.val) * sgn (dot b i22.val z.val)) := by ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hrew, hC_star_card u.val u.2] at hsum
    have hs_pos : ((2 ^ b : ℕ) : ℤ) ≠ 0 := by positivity
    exact (sgn_eq_iff _ _).mp (mul_left_cancel₀ hs_pos hsum)
  have hcond : ∀ u : { u : Fin (2 ^ a) // u ∈ U }, ∀ x ∈ X,
      Bool.xor (ε u) (dot a x.val (π u).val.val) = dot a u.val.val x.val := by
    intro u x hx
    have hrow := hP.2.1 u.val (x, z, ⟨0, Nat.two_pow_pos b⟩) (Or.inr hx)
    have hP2 := hP2_z u x ⟨0, Nat.two_pow_pos b⟩
    rw [hrow, row] at hP2
    simp only [dot_zero_left, dot_zero_right, Bool.xor_false] at hP2
    exact hP2.symm
  refine ⟨⟨⟨π, ε⟩, hcond⟩, ?_⟩
  apply Prod.ext
  · funext c
    apply Prod.ext
    · simp only [toBank]
      split_ifs with hc
      · set u := π.symm ⟨c.1, hc.1⟩
        have hmem : c ∈ C_star u.val := by
          rw [hC_star_eq u]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_, hc.2⟩
          have hπ : π u = π_fun u := Equiv.ofBijective_apply π_fun _ u
          have hπval : (π_fun u).val = c.1 := by
            rw [← hπ]
            exact congrArg Subtype.val (Equiv.apply_symm_apply π ⟨c.1, hc.1⟩)
          exact hπval.symm
        exact (Finset.mem_filter.mp hmem).2.1.symm
      · exact (congrArg Prod.fst (hP.2.2 c (by tauto))).symm
    · simp only [toBank]
      split_ifs with hc
      · set u := π.symm ⟨c.1, hc.1⟩
        have hmem : c ∈ C_star u.val := by
          rw [hC_star_eq u]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_, hc.2⟩
          have hπ : π u = π_fun u := Equiv.ofBijective_apply π_fun _ u
          have hπval : (π_fun u).val = c.1 := by
            rw [← hπ]
            exact congrArg Subtype.val (Equiv.apply_symm_apply π ⟨c.1, hc.1⟩)
          exact hπval.symm
        exact (hε_eq u c hmem).symm
      · exact (congrArg Prod.snd (hP.2.2 c (by tauto))).symm
  · funext u i
    simp only [toBank]
    split_ifs with hi
    · rcases hi with ⟨huU, hiz, _⟩
      have hP2 := hP2_z ⟨u, huU⟩ i.1 i.2.2
      have hi_eq : i = (i.1, z, i.2.2) := by
        ext <;> simp [hiz]
      conv_rhs => rw [hi_eq]
      exact hP2.symm
    · by_cases hi' : i.2.1 ≠ z ∨ i.1 ∈ X
      · exact (hP.2.1 u i hi').symm
      · have huU : u ∉ U := fun hu => hi ⟨hu, by tauto⟩
        have hinv_u := hinv u i
        rw [hnotU u huU] at hinv_u
        have hrew : ∑ c ∈ Finset.univ.filter (fun c : I a b => c.1 = u), sgn (P.1 c).2 * sgn (H i c) =
            ∑ c21 : Fin (2 ^ b), ∑ c22 : Fin (2 ^ b), sgn (dot b c21.val c22.val) * sgn (H i (u, c21, c22)) := by
          let S_u := Finset.univ.filter (fun c : I a b => c.1 = u)
          let e : Fin (2 ^ b) × Fin (2 ^ b) ≃ { c : I a b // c ∈ S_u } :=
            { toFun := fun p => ⟨(u, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
              invFun := fun c => c.1.2
              left_inv := fun _ => rfl
              right_inv := fun c => by
                have hc1 : c.1.1 = u := (Finset.mem_filter.mp c.2).2
                apply Subtype.ext; apply Prod.ext; exact hc1.symm; rfl }
          rw [← Finset.sum_coe_sort S_u, ← Equiv.sum_comp e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun c21 _ => Finset.sum_congr rfl (fun c22 _ => ?_))
          have hcP := hP.2.2 (u, c21, c22) (Or.inr huU)
          simp [e, hcP, col]
        rw [hrew, sum_known_col] at hinv_u
        have hs_pos : ((2 ^ b : ℕ) : ℤ) ≠ 0 := by positivity
        exact ((sgn_eq_iff _ _).mp (mul_left_cancel₀ hs_pos hinv_u)).symm

lemma card_fits (a b : ℕ) (z : Fin (2 ^ b)) (X U : Finset (Fin (2 ^ a))) :
    ({P : Bank a b | fits z X U P} : Set (Bank a b)).ncard =
      (if X = ∅ then 2 ^ U.card else 1) *
        (U.image (sig X)).prod (fun v => ((U.filter (fun u => sig X u = v)).card).factorial) := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have heq : (Set.toFinset {P : Bank a b | fits z X U P}).card = Fintype.card {P : Bank a b // fits z X U P} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun P => ⟨P.1, by simpa using P.2⟩
        invFun := fun P => ⟨P.1, by simpa using P.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, ← card_validParam X U]
  refine (Fintype.card_of_bijective (f := fun p : ValidParam X U =>
    (⟨toBank z X U p, toBank_fits z X U p⟩ : {P : Bank a b // fits z X U P})) ?_).symm
  constructor
  · intro p1 p2 hp
    exact toBank_inj z X U (congrArg Subtype.val hp)
  · rintro ⟨P, hP⟩
    obtain ⟨p, hp⟩ := fits_surj z X U P hP
    exact ⟨p, Subtype.ext hp⟩

end PEqualNP.Outside.L_lib_2285

theorem PEqualNP.Outside.L_lib_2285 : (
  ∀ (a b : ℕ),
    let t := 2^a
    let s := 2^b
    let N := t*s^2
    let I := Fin t × (Fin s × Fin s)
    let Bank := (I → Fin t × Bool) × (Fin t → I → Bool)
    let dot := fun (h x y : ℕ) => decide (((Finset.range h).filter (fun l =>
      x.testBit l = true ∧ y.testBit l = true)).card % 2 = 1)
    let H := fun (i c : I) => Bool.xor (dot a i.1.val c.1.val)
      (Bool.xor (dot b i.2.1.val c.2.1.val) (dot b i.2.2.val c.2.2.val))
    let row := fun (u : Fin t) (i : I) =>
      Bool.xor (dot a u.val i.1.val) (dot b i.2.1.val i.2.2.val)
    let col := fun (c : I) => (c.1, dot b c.2.1.val c.2.2.val)
    ∀ (z : Fin s) (X U : Finset (Fin t)),
    let fits := fun (P : Bank) =>
      (2*(Finset.univ.sum (fun c : I => (Finset.univ.filter (fun i : I =>
        Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card)) = N*(N+t*s)) ∧
      (∀ u i, i.2.1 ≠ z ∨ i.1 ∈ X → P.2 u i = row u i) ∧
      (∀ c, c.2.2 ≠ z ∨ c.1 ∉ U → P.1 c = col c)
    let sig := fun u : Fin t => (X.product X).filter (fun xy =>
      dot a u.val xy.1.val ≠ dot a u.val xy.2.val)
    ({P : Bank | fits P} : Set Bank).ncard =
      (if X = ∅ then 2^U.card else 1) *
        (U.image sig).prod (fun v => ((U.filter (fun u => sig u = v)).card).factorial)
  ) := by
  intro a b t s N I Bank dot H row col z X U fits sig
  exact PEqualNP.Outside.L_lib_2285.card_fits a b z X U
