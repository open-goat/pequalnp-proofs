import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_465

abbrev F := ZMod 127

lemma prime127 : Nat.Prime 127 := by norm_num

lemma f_mul_inv {x : F} (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  have : Fact (Nat.Prime 127) := ⟨prime127⟩
  exact mul_inv_cancel₀ hx

lemma f_inv_mul {x : F} (hx : x ≠ 0) : x⁻¹ * x = 1 := by
  have : Fact (Nat.Prime 127) := ⟨prime127⟩
  exact inv_mul_cancel₀ hx

lemma f_mul_eq_zero {x y : F} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  have : Fact (Nat.Prime 127) := ⟨prime127⟩
  exact mul_eq_zero

lemma f_mul_left_cancel {a x y : F} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have : Fact (Nat.Prime 127) := ⟨prime127⟩
  exact mul_left_cancel₀ ha h

lemma f_mul_right_cancel {a x y : F} (ha : a ≠ 0) (h : x * a = y * a) : x = y := by
  have : Fact (Nat.Prime 127) := ⟨prime127⟩
  exact mul_right_cancel₀ ha h

lemma f_inv_ne_zero {x : F} (hx : x ≠ 0) : x⁻¹ ≠ 0 := by
  have : Fact (Nat.Prime 127) := ⟨prime127⟩
  exact inv_ne_zero hx

lemma f_mul_ne_zero {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  have : Fact (Nat.Prime 127) := ⟨prime127⟩
  exact mul_ne_zero hx hy

def IsSq (x : F) : Prop := x ^ 63 = 1

lemma pow_126_eq_one {x : F} (hx : x ≠ 0) : x ^ 126 = 1 := by
  have : Fact (Nat.Prime 127) := ⟨prime127⟩
  simpa using ZMod.pow_card_sub_one_eq_one hx

lemma pow_63_sq {x : F} (hx : x ≠ 0) : (x ^ 63) ^ 2 = 1 := by
  have h := pow_126_eq_one hx
  calc (x ^ 63) ^ 2 = x ^ 126 := by ring
    _ = 1 := h

lemma pow_63_eq_one_or_neg_one {x : F} (hx : x ≠ 0) : x ^ 63 = 1 ∨ x ^ 63 = -1 := by
  have h := pow_63_sq hx
  have h0 : (x ^ 63 - 1) * (x ^ 63 + 1) = 0 := by linear_combination h
  rcases f_mul_eq_zero.mp h0 with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

lemma isSq_mul {x y : F} (hx : IsSq x) (hy : IsSq y) : IsSq (x * y) := by
  unfold IsSq at *
  rw [mul_pow, hx, hy, mul_one]

lemma isSq_inv {x : F} (hx : IsSq x) : IsSq x⁻¹ := by
  have : Fact (Nat.Prime 127) := ⟨prime127⟩
  unfold IsSq at *
  rw [inv_pow, hx, inv_one]

lemma isSq_sq {x : F} (hx : x ≠ 0) : IsSq (x * x) := by
  unfold IsSq
  calc (x * x) ^ 63 = x ^ 126 := by ring
    _ = 1 := pow_126_eq_one hx

lemma isSq_one : IsSq (1 : F) := by
  unfold IsSq; norm_num

lemma isSq_two : IsSq (2 : F) := by
  unfold IsSq; decide

lemma neg_one_pow_63 : (-1 : F) ^ 63 = -1 := by decide

lemma not_isSq_neg_one : ¬ IsSq (-1 : F) := by
  unfold IsSq; decide

lemma neg_one_ne_one : (-1 : F) ≠ 1 := by decide

lemma two_ne_zero : (2 : F) ≠ 0 := by decide

lemma isSq_neg_iff {x : F} (hx : x ≠ 0) : IsSq (-x) ↔ ¬ IsSq x := by
  unfold IsSq
  have hneg : (-x) ^ 63 = -(x ^ 63) := by
    calc (-x) ^ 63 = (-1 : F) ^ 63 * x ^ 63 := by ring
      _ = -1 * x ^ 63 := by rw [neg_one_pow_63]
      _ = -(x ^ 63) := by ring
  rw [hneg]
  rcases pow_63_eq_one_or_neg_one hx with h1 | h2
  · rw [h1]
    constructor
    · intro h; exact (neg_one_ne_one h).elim
    · intro h; exact (h rfl).elim
  · rw [h2]
    simp [neg_one_ne_one]

lemma sq_ne_neg_one (x : F) : x * x ≠ -1 := by
  intro h
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_mul] at h
    exact (by decide : (0 : F) ≠ -1) h
  have h1 := isSq_sq hx
  rw [h] at h1
  exact not_isSq_neg_one h1

lemma sq_add_sq_ne_zero {x y : F} (h : x ≠ 0 ∨ y ≠ 0) : x * x + y * y ≠ 0 := by
  intro h0
  rcases h with hx | hy
  · have : (y * x⁻¹) * (y * x⁻¹) = -1 := by
      have : y * y = -(x * x) := eq_neg_of_add_eq_zero_right h0
      calc (y * x⁻¹) * (y * x⁻¹) = (y * y) * (x⁻¹ * x⁻¹) := by ring
        _ = -(x * x) * (x⁻¹ * x⁻¹) := by rw [this]
        _ = -((x * x⁻¹) * (x * x⁻¹)) := by ring
        _ = -1 := by rw [f_mul_inv hx]; ring
    exact sq_ne_neg_one (y * x⁻¹) this
  · have : (x * y⁻¹) * (x * y⁻¹) = -1 := by
      have : x * x = -(y * y) := eq_neg_of_add_eq_zero_left h0
      calc (x * y⁻¹) * (x * y⁻¹) = (x * x) * (y⁻¹ * y⁻¹) := by ring
        _ = -(y * y) * (y⁻¹ * y⁻¹) := by rw [this]
        _ = -((y * y⁻¹) * (y * y⁻¹)) := by ring
        _ = -1 := by rw [f_mul_inv hy]; ring
    exact sq_ne_neg_one (x * y⁻¹) this

lemma base_circle : (3 : F) * 3 + 25 * 25 = -1 := by decide

structure Mat2 where
  a : F
  b : F
  c : F
  d : F
deriving DecidableEq

lemma Mat2.ext {x y : Mat2} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

def mZero : Mat2 := ⟨0, 0, 0, 0⟩
def mOne : Mat2 := ⟨1, 0, 0, 1⟩
def mAdd (x y : Mat2) : Mat2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def mNeg (x : Mat2) : Mat2 := ⟨-x.a, -x.b, -x.c, -x.d⟩
def mSub (x y : Mat2) : Mat2 := mAdd x (mNeg y)
def mSmul (r : F) (x : Mat2) : Mat2 := ⟨r * x.a, r * x.b, r * x.c, r * x.d⟩
def mMul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def mTr (x : Mat2) : F := x.a + x.d
def mDet (x : Mat2) : F := x.a * x.d - x.b * x.c
def mInv (x : Mat2) : Mat2 := mSmul (mDet x)⁻¹ ⟨x.d, -x.b, -x.c, x.a⟩
def mConj (g x : Mat2) : Mat2 := mMul (mMul g x) (mInv g)

lemma mMul_assoc (x y z : Mat2) : mMul (mMul x y) z = mMul x (mMul y z) := by
  apply Mat2.ext <;> simp [mMul] <;> ring

lemma mMul_one (x : Mat2) : mMul x mOne = x := by
  apply Mat2.ext <;> simp [mMul, mOne]

lemma mOne_mul (x : Mat2) : mMul mOne x = x := by
  apply Mat2.ext <;> simp [mMul, mOne]

lemma mDet_mul (x y : Mat2) : mDet (mMul x y) = mDet x * mDet y := by
  simp [mDet, mMul]; ring

lemma mDet_inv {g : Mat2} (hg : mDet g ≠ 0) : mDet (mInv g) = (mDet g)⁻¹ := by
  change (mDet g)⁻¹ * g.d * ((mDet g)⁻¹ * g.a) -
      (mDet g)⁻¹ * -g.b * ((mDet g)⁻¹ * -g.c) = (mDet g)⁻¹
  have h : (mDet g)⁻¹ * g.d * ((mDet g)⁻¹ * g.a) -
      (mDet g)⁻¹ * -g.b * ((mDet g)⁻¹ * -g.c) =
      (mDet g)⁻¹ * ((mDet g)⁻¹ * mDet g) := by
    simp [mDet]; ring
  rw [h, f_inv_mul hg, mul_one]

lemma mMul_inv {g : Mat2} (hg : mDet g ≠ 0) : mMul g (mInv g) = mOne := by
  apply Mat2.ext
  · simp only [mMul, mInv, mSmul, mOne]
    have h : g.a * ((mDet g)⁻¹ * g.d) + g.b * ((mDet g)⁻¹ * -g.c) = (mDet g)⁻¹ * mDet g := by
      simp [mDet]; ring
    rw [h, f_inv_mul hg]
  · simp [mMul, mInv, mSmul, mOne]; ring
  · simp [mMul, mInv, mSmul, mOne]; ring
  · simp only [mMul, mInv, mSmul, mOne]
    have h : g.c * ((mDet g)⁻¹ * -g.b) + g.d * ((mDet g)⁻¹ * g.a) = (mDet g)⁻¹ * mDet g := by
      simp [mDet]; ring
    rw [h, f_inv_mul hg]

lemma mInv_mul {g : Mat2} (hg : mDet g ≠ 0) : mMul (mInv g) g = mOne := by
  apply Mat2.ext
  · simp only [mMul, mInv, mSmul, mOne]
    have h : (mDet g)⁻¹ * g.d * g.a + (mDet g)⁻¹ * -g.b * g.c = (mDet g)⁻¹ * mDet g := by
      simp [mDet]; ring
    rw [h, f_inv_mul hg]
  · simp [mMul, mInv, mSmul, mOne]; ring
  · simp [mMul, mInv, mSmul, mOne]; ring
  · simp only [mMul, mInv, mSmul, mOne]
    have h : (mDet g)⁻¹ * -g.c * g.b + (mDet g)⁻¹ * g.a * g.d = (mDet g)⁻¹ * mDet g := by
      simp [mDet]; ring
    rw [h, f_inv_mul hg]

lemma mTr_mul_comm (x y : Mat2) : mTr (mMul x y) = mTr (mMul y x) := by
  simp [mTr, mMul]; ring

lemma mTr_conj {g : Mat2} (hg : mDet g ≠ 0) (x : Mat2) : mTr (mConj g x) = mTr x := by
  unfold mConj
  rw [mTr_mul_comm, ← mMul_assoc, mInv_mul hg, mOne_mul]

lemma mDet_conj {g : Mat2} (hg : mDet g ≠ 0) (x : Mat2) : mDet (mConj g x) = mDet x := by
  unfold mConj
  rw [mDet_mul, mDet_mul, mDet_inv hg]
  calc mDet g * mDet x * (mDet g)⁻¹ = (mDet g * (mDet g)⁻¹) * mDet x := by ring
    _ = mDet x := by rw [f_mul_inv hg, one_mul]

lemma mConj_neg (g x : Mat2) : mConj g (mNeg x) = mNeg (mConj g x) := by
  apply Mat2.ext <;> simp [mConj, mMul, mNeg, mInv, mSmul] <;> ring

lemma mConj_mul_mat {g : Mat2} (hg : mDet g ≠ 0) (x y : Mat2) :
    mConj g (mMul x y) = mMul (mConj g x) (mConj g y) := by
  unfold mConj
  calc mMul (mMul g (mMul x y)) (mInv g)
      = mMul (mMul (mMul g x) y) (mInv g) := by rw [← mMul_assoc g x y]
    _ = mMul (mMul (mMul g x) (mMul mOne y)) (mInv g) := by rw [mOne_mul]
    _ = mMul (mMul (mMul g x) (mMul (mMul (mInv g) g) y)) (mInv g) := by rw [mInv_mul hg]
    _ = mMul (mMul (mMul g x) (mInv g)) (mMul (mMul g y) (mInv g)) := by simp only [mMul_assoc]

lemma mConj_comp {g h : Mat2} (hg : mDet g ≠ 0) (hh : mDet h ≠ 0) (x : Mat2) :
    mConj (mMul g h) x = mConj g (mConj h x) := by
  have hgh : mDet (mMul g h) ≠ 0 := by rw [mDet_mul]; exact f_mul_ne_zero hg hh
  have hprod : mMul (mMul (mInv h) (mInv g)) (mMul g h) = mOne := by
    calc mMul (mMul (mInv h) (mInv g)) (mMul g h)
        = mMul (mInv h) (mMul (mInv g) (mMul g h)) := by rw [mMul_assoc]
      _ = mMul (mInv h) (mMul (mMul (mInv g) g) h) := by rw [mMul_assoc (mInv g) g h]
      _ = mMul (mInv h) h := by rw [mInv_mul hg, mOne_mul]
      _ = mOne := mInv_mul hh
  have hinv : mInv (mMul g h) = mMul (mInv h) (mInv g) := by
    calc mInv (mMul g h) = mMul mOne (mInv (mMul g h)) := (mOne_mul _).symm
      _ = mMul (mMul (mMul (mInv h) (mInv g)) (mMul g h)) (mInv (mMul g h)) := by rw [hprod]
      _ = mMul (mInv h) (mInv g) := by rw [mMul_assoc, mMul_inv hgh, mMul_one]
  unfold mConj
  rw [hinv]
  simp only [mMul_assoc]

lemma mConj_inv_cancel {g : Mat2} (hg : mDet g ≠ 0) (x : Mat2) :
    mConj (mInv g) (mConj g x) = x := by
  rw [← mConj_comp (by rw [mDet_inv hg]; exact f_inv_ne_zero hg) hg, mInv_mul hg]
  unfold mConj
  have h1 : mInv mOne = mOne := by apply Mat2.ext <;> simp [mInv, mDet, mOne, mSmul]
  rw [h1, mOne_mul, mMul_one]

lemma mConj_cancel_inv {g : Mat2} (hg : mDet g ≠ 0) (x : Mat2) :
    mConj g (mConj (mInv g) x) = x := by
  rw [← mConj_comp hg (by rw [mDet_inv hg]; exact f_inv_ne_zero hg), mMul_inv hg]
  unfold mConj
  have h1 : mInv mOne = mOne := by apply Mat2.ext <;> simp [mInv, mDet, mOne, mSmul]
  rw [h1, mOne_mul, mMul_one]

lemma mConj_eq_iff {g : Mat2} (hg : mDet g ≠ 0) (x y : Mat2) :
    mConj g x = y ↔ mMul g x = mMul y g := by
  unfold mConj
  constructor
  · intro h
    calc mMul g x = mMul (mMul g x) mOne := (mMul_one _).symm
      _ = mMul (mMul g x) (mMul (mInv g) g) := by rw [mInv_mul hg]
      _ = mMul (mMul (mMul g x) (mInv g)) g := (mMul_assoc _ _ _).symm
      _ = mMul y g := by rw [h]
  · intro h
    rw [h, mMul_assoc, mMul_inv hg, mMul_one]

lemma sq_eq_neg_one_of_tr_det {x : Mat2} (htr : mTr x = 0) (hdet : mDet x = 1) :
    mMul x x = mNeg mOne := by
  have hd : x.d = -x.a := eq_neg_of_add_eq_zero_right htr
  have hbc : x.a * x.a + x.b * x.c = -1 := by
    have : -(x.a * x.a) - x.b * x.c = 1 := by
      simpa [mDet, hd] using hdet
    linear_combination -this
  apply Mat2.ext
  · simp [mMul, mNeg, mOne]; exact hbc
  · simp [mMul, mNeg, mOne, hd]; ring
  · simp [mMul, mNeg, mOne, hd]; ring
  · simp [mMul, mNeg, mOne, hd]; linear_combination hbc

lemma anticomm_iff_tr_zero {x y : Mat2} (hx : mTr x = 0) (hy : mTr y = 0) :
    mTr (mMul x y) = 0 ↔ mAdd (mMul x y) (mMul y x) = mZero := by
  have hxd : x.d = -x.a := eq_neg_of_add_eq_zero_right hx
  have hyd : y.d = -y.a := eq_neg_of_add_eq_zero_right hy
  constructor
  · intro h
    have h0 : 2 * x.a * y.a + x.b * y.c + x.c * y.b = 0 := by
      have : x.a * y.a + x.b * y.c + (x.c * y.b + -x.a * -y.a) = 0 := by
        simpa [mTr, mMul, hxd, hyd] using h
      linear_combination this
    apply Mat2.ext
    · simp [mAdd, mMul, mZero]; linear_combination h0
    · simp [mAdd, mMul, mZero, hxd, hyd]; ring
    · simp [mAdd, mMul, mZero, hxd, hyd]; ring
    · simp [mAdd, mMul, mZero, hxd, hyd]; linear_combination h0
  · intro h
    have ha : (mAdd (mMul x y) (mMul y x)).a = 0 := congrArg Mat2.a h
    simp only [mAdd, mMul] at ha
    simp only [mTr, mMul, hxd, hyd]
    linear_combination ha

abbrev V := F × Fin 63

def bVal (k : Fin 63) : F := ((k.val + 1 : ℕ) : F)

lemma bVal_val (k : Fin 63) : (bVal k).val = k.val + 1 := by
  unfold bVal
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma bVal_ne_zero (k : Fin 63) : bVal k ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [bVal_val, ZMod.val_zero] at hv
  omega

lemma bVal_inj {k₁ k₂ : Fin 63} (h : bVal k₁ = bVal k₂) : k₁ = k₂ := by
  have hv := congrArg ZMod.val h
  rw [bVal_val, bVal_val] at hv
  exact Fin.ext (by omega)

lemma bVal_ne_neg (k₁ k₂ : Fin 63) : bVal k₁ ≠ -bVal k₂ := by
  intro h
  have hsum : bVal k₁ + bVal k₂ = 0 := add_eq_zero_iff_eq_neg.mpr h
  have hnat : ((k₁.val + 1 + (k₂.val + 1) : ℕ) : F) = 0 := by
    simpa [bVal] using hsum
  have hv := congrArg ZMod.val hnat
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

def mat (u : V) : Mat2 :=
  ⟨u.1, bVal u.2, (-1 - u.1 * u.1) * (bVal u.2)⁻¹, -u.1⟩

lemma mat_tr (u : V) : mTr (mat u) = 0 := by
  simp [mat, mTr]

lemma mat_det (u : V) : mDet (mat u) = 1 := by
  simp only [mat, mDet]
  have hb := bVal_ne_zero u.2
  calc u.1 * -u.1 - bVal u.2 * ((-1 - u.1 * u.1) * (bVal u.2)⁻¹)
      = -(u.1 * u.1) - (bVal u.2 * (bVal u.2)⁻¹) * (-1 - u.1 * u.1) := by ring
    _ = -(u.1 * u.1) - 1 * (-1 - u.1 * u.1) := by rw [f_mul_inv hb]
    _ = 1 := by ring

lemma mat_sq (u : V) : mMul (mat u) (mat u) = mNeg mOne :=
  sq_eq_neg_one_of_tr_det (mat_tr u) (mat_det u)

lemma mat_c_ne_zero (u : V) : (mat u).c ≠ 0 := by
  intro hc
  have hdet := mat_det u
  have hdet' : u.1 * -u.1 - bVal u.2 * (mat u).c = 1 := hdet
  rw [hc, mul_zero, sub_zero] at hdet'
  exact sq_ne_neg_one u.1 (by linear_combination -hdet')

lemma mat_inj_pm {u v : V} (h : mat u = mat v ∨ mat u = mNeg (mat v)) : u = v := by
  rcases h with h1 | h2
  · have hb : bVal u.2 = bVal v.2 := congrArg Mat2.b h1
    have ha : u.1 = v.1 := congrArg Mat2.a h1
    exact Prod.ext ha (bVal_inj hb)
  · have hb : bVal u.2 = -bVal v.2 := congrArg Mat2.b h2
    exact (bVal_ne_neg u.2 v.2 hb).elim

lemma b_ne_zero_of_tr_det {X : Mat2} (htr : mTr X = 0) (hdet : mDet X = 1) : X.b ≠ 0 := by
  intro hb
  have hd : X.d = -X.a := eq_neg_of_add_eq_zero_right htr
  have : -(X.a * X.a) = 1 := by simpa [mDet, hd, hb] using hdet
  exact sq_ne_neg_one X.a (by linear_combination -this)

def ofMat (X : Mat2) (htr : mTr X = 0) (hdet : mDet X = 1) : V :=
  if h : X.b.val ≤ 63 then
    (X.a, ⟨X.b.val - 1, by
      have hb0 : X.b.val ≠ 0 := by
        intro hz
        exact b_ne_zero_of_tr_det htr hdet ((ZMod.val_eq_zero X.b).mp hz)
      omega⟩)
  else
    (-X.a, ⟨126 - X.b.val, by
      have hlt : X.b.val < 127 := X.b.val_lt
      omega⟩)

lemma mat_ofMat (X : Mat2) (htr : mTr X = 0) (hdet : mDet X = 1) :
    mat (ofMat X htr hdet) = X ∨ mat (ofMat X htr hdet) = mNeg X := by
  have hd : X.d = -X.a := eq_neg_of_add_eq_zero_right htr
  have hbne : X.b ≠ 0 := b_ne_zero_of_tr_det htr hdet
  have hb0 : X.b.val ≠ 0 := fun hz => hbne ((ZMod.val_eq_zero X.b).mp hz)
  have hlt : X.b.val < 127 := X.b.val_lt
  have hxc : X.c = (-1 - X.a * X.a) * X.b⁻¹ := by
    have h1 : X.b * X.c = -1 - X.a * X.a := by
      have : -(X.a * X.a) - X.b * X.c = 1 := by simpa [mDet, hd] using hdet
      linear_combination -this
    calc X.c = (X.b * X.c) * X.b⁻¹ := by rw [mul_comm X.b X.c, mul_assoc, f_mul_inv hbne, mul_one]
      _ = (-1 - X.a * X.a) * X.b⁻¹ := by rw [h1]
  unfold ofMat
  split_ifs with h
  · left
    have hbv : bVal ⟨X.b.val - 1, by omega⟩ = X.b := by
      unfold bVal
      have : X.b.val - 1 + 1 = X.b.val := by omega
      simp only [this, ZMod.natCast_zmod_val]
    apply Mat2.ext
    · simp [mat]
    · simp [mat, hbv]
    · simp [mat, hbv, hxc]
    · simp [mat, hd]
  · right
    have hbv : bVal ⟨126 - X.b.val, by omega⟩ = -X.b := by
      unfold bVal
      have h1 : 126 - X.b.val + 1 = 127 - X.b.val := by omega
      simp only [h1]
      have hcast : ((127 - X.b.val : ℕ) : F) + ((X.b.val : ℕ) : F) = ((127 : ℕ) : F) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
      rw [ZMod.natCast_zmod_val] at hcast
      have h127 : ((127 : ℕ) : F) = 0 := by decide
      rw [h127] at hcast
      exact eq_neg_of_add_eq_zero_left hcast
    apply Mat2.ext
    · simp [mat, mNeg]
    · simp [mat, mNeg, hbv]
    · simp only [mat, mNeg, hbv, hxc]
      have : (-1 - -X.a * -X.a) * (-X.b)⁻¹ = -((-1 - X.a * X.a) * X.b⁻¹) := by
        have : Fact (Nat.Prime 127) := ⟨prime127⟩
        rw [inv_neg]; ring
      exact this
    · simp [mat, mNeg, hd]

def act (g : Mat2) (hg : mDet g ≠ 0) (u : V) : V :=
  ofMat (mConj g (mat u)) (by rw [mTr_conj hg, mat_tr]) (by rw [mDet_conj hg, mat_det])

lemma mat_act (g : Mat2) (hg : mDet g ≠ 0) (u : V) :
    mat (act g hg u) = mConj g (mat u) ∨ mat (act g hg u) = mNeg (mConj g (mat u)) :=
  mat_ofMat _ _ _

lemma act_inv_act (g : Mat2) (hg : mDet g ≠ 0) (u : V) :
    act (mInv g) (by rw [mDet_inv hg]; exact f_inv_ne_zero hg) (act g hg u) = u := by
  have hgi : mDet (mInv g) ≠ 0 := by rw [mDet_inv hg]; exact f_inv_ne_zero hg
  apply mat_inj_pm
  rcases mat_act (mInv g) hgi (act g hg u) with h1 | h1 <;>
  rcases mat_act g hg u with h2 | h2
  · left; rw [h1, h2, mConj_inv_cancel hg]
  · right; rw [h1, h2, mConj_neg, mConj_inv_cancel hg]
  · right; rw [h1, h2, mConj_inv_cancel hg]
  · left; rw [h1, h2, mConj_neg, mConj_inv_cancel hg]
    apply Mat2.ext <;> simp [mNeg]

lemma act_act_inv (g : Mat2) (hg : mDet g ≠ 0) (u : V) :
    act g hg (act (mInv g) (by rw [mDet_inv hg]; exact f_inv_ne_zero hg) u) = u := by
  have hgi : mDet (mInv g) ≠ 0 := by rw [mDet_inv hg]; exact f_inv_ne_zero hg
  apply mat_inj_pm
  rcases mat_act g hg (act (mInv g) hgi u) with h1 | h1 <;>
  rcases mat_act (mInv g) hgi u with h2 | h2
  · left; rw [h1, h2, mConj_cancel_inv hg]
  · right; rw [h1, h2, mConj_neg, mConj_cancel_inv hg]
  · right; rw [h1, h2, mConj_cancel_inv hg]
  · left; rw [h1, h2, mConj_neg, mConj_cancel_inv hg]
    apply Mat2.ext <;> simp [mNeg]

def Adj (u v : V) : Prop := mTr (mMul (mat u) (mat v)) = 0

instance : DecidableRel Adj := fun u v => by unfold Adj; infer_instance

lemma adj_symm {u v : V} (h : Adj u v) : Adj v u := by
  unfold Adj at *
  rwa [mTr_mul_comm]

lemma adj_irrefl (u : V) : ¬ Adj u u := by
  unfold Adj
  rw [mat_sq]
  simp [mTr, mNeg, mOne]
  decide

lemma adj_act_iff (g : Mat2) (hg : mDet g ≠ 0) (u v : V) :
    Adj (act g hg u) (act g hg v) ↔ Adj u v := by
  unfold Adj
  have hneg_tr : ∀ x y : Mat2, mTr (mMul (mNeg x) y) = -mTr (mMul x y) := by
    intro x y; simp [mTr, mMul, mNeg]; ring
  have hneg_tr2 : ∀ x y : Mat2, mTr (mMul x (mNeg y)) = -mTr (mMul x y) := by
    intro x y; simp [mTr, mMul, mNeg]; ring
  have hconj : mTr (mMul (mConj g (mat u)) (mConj g (mat v))) = mTr (mMul (mat u) (mat v)) := by
    rw [← mConj_mul_mat hg, mTr_conj hg]
  rcases mat_act g hg u with hu | hu <;> rcases mat_act g hg v with hv | hv
  · rw [hu, hv, hconj]
  · rw [hu, hv, hneg_tr2, hconj, neg_eq_zero]
  · rw [hu, hv, hneg_tr, hconj, neg_eq_zero]
  · rw [hu, hv, hneg_tr, hneg_tr2, neg_neg, hconj]

def u0 : V := (0, ⟨0, by omega⟩)
def v0 : V := (3, ⟨24, by omega⟩)
def X0 : Mat2 := mat u0
def Y0 : Mat2 := mat v0
def Z0 : Mat2 := mMul X0 Y0

lemma X0_eq : X0 = ⟨0, 1, -1, 0⟩ := by
  apply Mat2.ext <;> simp [X0, u0, mat, bVal]

lemma Y0_eq : Y0 = ⟨3, 25, 25, -3⟩ := by
  apply Mat2.ext
  · simp [Y0, v0, mat]
  · simp [Y0, v0, mat, bVal]
  · change (-1 - (3 : F) * 3) * (25 : F)⁻¹ = 25
    apply f_mul_right_cancel (by decide : (25 : F) ≠ 0)
    rw [mul_assoc, f_inv_mul (by decide : (25 : F) ≠ 0), mul_one]
    decide
  · simp [Y0, v0, mat]

lemma Z0_eq : Z0 = ⟨25, -3, -3, -25⟩ := by
  rw [Z0, X0_eq, Y0_eq]
  apply Mat2.ext <;> simp [mMul]

lemma adj_u0_v0 : Adj u0 v0 := by
  unfold Adj
  change mTr (mMul X0 Y0) = 0
  rw [X0_eq, Y0_eq]
  simp [mTr, mMul]

lemma conj_to_u0 (u : V) : ∃ g : Mat2, mDet g ≠ 0 ∧ mConj g X0 = mat u := by
  set X := mat u
  let g : Mat2 := ⟨1, -X.a, 0, -X.c⟩
  have hg : mDet g ≠ 0 := by
    simp only [g, mDet]
    have hc : X.c ≠ 0 := mat_c_ne_zero u
    intro h
    apply hc
    linear_combination -h
  refine ⟨g, hg, ?_⟩
  rw [mConj_eq_iff hg]
  have htr : mTr X = 0 := mat_tr u
  have hdet : mDet X = 1 := mat_det u
  have hd : X.d = -X.a := eq_neg_of_add_eq_zero_right htr
  have hbc : X.a * X.a + X.b * X.c = -1 := by
    have : -(X.a * X.a) - X.b * X.c = 1 := by simpa [mDet, hd] using hdet
    linear_combination -this
  rw [X0_eq]
  apply Mat2.ext
  · simp [g, mMul]
  · simp [g, mMul]; linear_combination hbc
  · simp [g, mMul]
  · simp [g, mMul, hd]; ring

lemma adj_u0_iff (w : V) : Adj u0 w ↔ (mat w).b = (mat w).c := by
  unfold Adj
  change mTr (mMul X0 (mat w)) = 0 ↔ _
  rw [X0_eq]
  simp only [mTr, mMul]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

lemma unique_common_neighbor {u v w₁ w₂ : V} (huv : u ≠ v)
    (hu1 : Adj u w₁) (hv1 : Adj v w₁) (hu2 : Adj u w₂) (hv2 : Adj v w₂) : w₁ = w₂ := by
  obtain ⟨g, hg, hgu⟩ := conj_to_u0 u
  have hgi : mDet (mInv g) ≠ 0 := by rw [mDet_inv hg]; exact f_inv_ne_zero hg
  let v' := act (mInv g) hgi v
  let w₁' := act (mInv g) hgi w₁
  let w₂' := act (mInv g) hgi w₂
  have hu' : act (mInv g) hgi u = u0 := by
    apply mat_inj_pm
    rcases mat_act (mInv g) hgi u with h | h
    · left; rw [h, ← hgu, mConj_inv_cancel hg]; rfl
    · right; rw [h, ← hgu, mConj_inv_cancel hg]; rfl
  have huv' : u0 ≠ v' := by
    intro heq
    apply huv
    calc u = act g hg (act (mInv g) hgi u) := (act_act_inv g hg u).symm
      _ = act g hg u0 := by rw [hu']
      _ = act g hg v' := by rw [heq]
      _ = v := act_act_inv g hg v
  have hw1u : Adj u0 w₁' := by rw [← hu']; exact (adj_act_iff _ hgi _ _).mpr hu1
  have hw1v : Adj v' w₁' := (adj_act_iff _ hgi _ _).mpr hv1
  have hw2u : Adj u0 w₂' := by rw [← hu']; exact (adj_act_iff _ hgi _ _).mpr hu2
  have hw2v : Adj v' w₂' := (adj_act_iff _ hgi _ _).mpr hv2
  have hbc1 : (mat w₁').b = (mat w₁').c := (adj_u0_iff w₁').mp hw1u
  have hbc2 : (mat w₂').b = (mat w₂').c := (adj_u0_iff w₂').mp hw2u
  have hline1 : 2 * (mat v').a * (mat w₁').a + ((mat v').b + (mat v').c) * (mat w₁').b = 0 := by
    have htrv := mat_tr v'
    have hdv : (mat v').d = -(mat v').a := eq_neg_of_add_eq_zero_right htrv
    have htr1 := mat_tr w₁'
    have hd1 : (mat w₁').d = -(mat w₁').a := eq_neg_of_add_eq_zero_right htr1
    have hv1' : (mat v').a * (mat w₁').a + (mat v').b * (mat w₁').c +
        ((mat v').c * (mat w₁').b + (mat v').d * (mat w₁').d) = 0 := hw1v
    rw [hdv, hd1, ← hbc1] at hv1'
    linear_combination hv1'
  have hline2 : 2 * (mat v').a * (mat w₂').a + ((mat v').b + (mat v').c) * (mat w₂').b = 0 := by
    have htrv := mat_tr v'
    have hdv : (mat v').d = -(mat v').a := eq_neg_of_add_eq_zero_right htrv
    have htr2 := mat_tr w₂'
    have hd2 : (mat w₂').d = -(mat w₂').a := eq_neg_of_add_eq_zero_right htr2
    have hv2' : (mat v').a * (mat w₂').a + (mat v').b * (mat w₂').c +
        ((mat v').c * (mat w₂').b + (mat v').d * (mat w₂').d) = 0 := hw2v
    rw [hdv, hd2, ← hbc2] at hv2'
    linear_combination hv2'
  have hcoeff : 2 * (mat v').a ≠ 0 ∨ (mat v').b + (mat v').c ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have ha0 : (mat v').a = 0 := by
      rcases f_mul_eq_zero.mp hboth.1 with h2 | ha
      · exact (two_ne_zero h2).elim
      · exact ha
    have hbc0 : (mat v').c = -(mat v').b := eq_neg_of_add_eq_zero_right hboth.2
    have hdetv := mat_det v'
    have hdv : (mat v').d = 0 := by
      have := mat_tr v'; simp [mTr, ha0] at this; exact this
    have hbsq : (mat v').b * (mat v').b = 1 := by
      simp only [mDet, ha0, hdv, hbc0] at hdetv
      linear_combination hdetv
    have hb1 : (mat v').b = 1 ∨ (mat v').b = -1 := by
      have : ((mat v').b - 1) * ((mat v').b + 1) = 0 := by linear_combination hbsq
      rcases f_mul_eq_zero.mp this with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    apply huv'
    apply mat_inj_pm
    rcases hb1 with hb1 | hb1
    · left; change X0 = mat v'; rw [X0_eq]; apply Mat2.ext <;> simp [ha0, hdv, hbc0, hb1]
    · right; change X0 = mNeg (mat v'); rw [X0_eq]; apply Mat2.ext <;> simp [mNeg, ha0, hdv, hbc0, hb1]
  have hcross : (mat w₁').a * (mat w₂').b = (mat w₂').a * (mat w₁').b := by
    rcases hcoeff with hc1 | hc2
    · have : (2 * (mat v').a) * ((mat w₁').a * (mat w₂').b - (mat w₂').a * (mat w₁').b) = 0 := by
        linear_combination (mat w₂').b * hline1 - (mat w₁').b * hline2
      rcases f_mul_eq_zero.mp this with h0 | hdiff
      · exact (hc1 h0).elim
      · exact sub_eq_zero.mp hdiff
    · have : ((mat v').b + (mat v').c) * ((mat w₁').a * (mat w₂').b - (mat w₂').a * (mat w₁').b) = 0 := by
        linear_combination (mat w₁').a * hline2 - (mat w₂').a * hline1
      rcases f_mul_eq_zero.mp this with h0 | hdiff
      · exact (hc2 h0).elim
      · exact sub_eq_zero.mp hdiff
  have hc1_sq : (mat w₁').a * (mat w₁').a + (mat w₁').b * (mat w₁').b = -1 := by
    have hd1 := mat_det w₁'
    have htr1 : (mat w₁').d = -(mat w₁').a := eq_neg_of_add_eq_zero_right (mat_tr w₁')
    simp only [mDet, htr1, ← hbc1] at hd1
    linear_combination -hd1
  have hc2_sq : (mat w₂').a * (mat w₂').a + (mat w₂').b * (mat w₂').b = -1 := by
    have hd2 := mat_det w₂'
    have htr2 : (mat w₂').d = -(mat w₂').a := eq_neg_of_add_eq_zero_right (mat_tr w₂')
    simp only [mDet, htr2, ← hbc2] at hd2
    linear_combination -hd2
  have hb1ne : (mat w₁').b ≠ 0 := bVal_ne_zero w₁'.2
  let r : F := (mat w₂').b * (mat w₁').b⁻¹
  have hrb : (mat w₂').b = r * (mat w₁').b := by
    simp only [r, mul_assoc, f_inv_mul hb1ne, mul_one]
  have hra : (mat w₂').a = r * (mat w₁').a := by
    have : (mat w₂').a * (mat w₁').b = r * (mat w₁').a * (mat w₁').b := by
      calc (mat w₂').a * (mat w₁').b = (mat w₁').a * (mat w₂').b := hcross.symm
        _ = (mat w₁').a * (r * (mat w₁').b) := by rw [hrb]
        _ = r * (mat w₁').a * (mat w₁').b := by ring
    exact f_mul_right_cancel hb1ne this
  have hrsq : r * r = 1 := by
    have h0 : r * r * (-1) = -1 := by
      calc r * r * (-1) = r * r * ((mat w₁').a * (mat w₁').a + (mat w₁').b * (mat w₁').b) := by rw [hc1_sq]
        _ = (r * (mat w₁').a) * (r * (mat w₁').a) + (r * (mat w₁').b) * (r * (mat w₁').b) := by ring
        _ = (mat w₂').a * (mat w₂').a + (mat w₂').b * (mat w₂').b := by rw [← hra, ← hrb]
        _ = -1 := hc2_sq
    linear_combination -h0
  have hr : r = 1 ∨ r = -1 := by
    have : (r - 1) * (r + 1) = 0 := by linear_combination hrsq
    rcases f_mul_eq_zero.mp this with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  have hw' : w₁' = w₂' := by
    apply mat_inj_pm
    have htr1 : (mat w₁').d = -(mat w₁').a := eq_neg_of_add_eq_zero_right (mat_tr w₁')
    have htr2 : (mat w₂').d = -(mat w₂').a := eq_neg_of_add_eq_zero_right (mat_tr w₂')
    rcases hr with hr1 | hr2
    · left; rw [hr1] at hra hrb
      apply Mat2.ext
      · rw [hra]; ring
      · rw [hrb]; ring
      · rw [← hbc1, ← hbc2, hrb]; ring
      · rw [htr1, htr2, hra]; ring
    · right; rw [hr2] at hra hrb
      apply Mat2.ext
      · simp [mNeg, hra]
      · simp [mNeg, hrb]
      · simp [mNeg, ← hbc1, ← hbc2, hrb]
      · simp [mNeg, htr1, htr2, hra]
  calc w₁ = act g hg w₁' := (act_act_inv g hg w₁).symm
    _ = act g hg w₂' := by rw [hw']
    _ = w₂ := act_act_inv g hg w₂

def third (u v : V) (h : Adj u v) : V :=
  ofMat (mMul (mat u) (mat v)) h (by rw [mDet_mul, mat_det, mat_det, mul_one])

lemma mat_third (u v : V) (h : Adj u v) :
    mat (third u v h) = mMul (mat u) (mat v) ∨
    mat (third u v h) = mNeg (mMul (mat u) (mat v)) :=
  mat_ofMat _ _ _

lemma adj_left_third {u v : V} (h : Adj u v) : Adj u (third u v h) := by
  unfold Adj
  have h1 : mTr (mMul (mat u) (mMul (mat u) (mat v))) = 0 := by
    rw [← mMul_assoc, mat_sq]
    have : mMul (mNeg mOne) (mat v) = mNeg (mat v) := by apply Mat2.ext <;> simp [mMul, mNeg, mOne]
    rw [this]
    have : mTr (mNeg (mat v)) = -mTr (mat v) := by simp [mTr, mNeg]; ring
    rw [this, mat_tr, neg_zero]
  rcases mat_third u v h with ht | ht
  · rw [ht]; exact h1
  · rw [ht]
    have : mTr (mMul (mat u) (mNeg (mMul (mat u) (mat v)))) =
        -mTr (mMul (mat u) (mMul (mat u) (mat v))) := by simp [mTr, mMul, mNeg]; ring
    rw [this, h1, neg_zero]

lemma adj_right_third {u v : V} (h : Adj u v) : Adj v (third u v h) := by
  unfold Adj
  have hanti : mMul (mat v) (mat u) = mNeg (mMul (mat u) (mat v)) := by
    have h0 := (anticomm_iff_tr_zero (mat_tr u) (mat_tr v)).mp h
    apply Mat2.ext
    · have := congrArg Mat2.a h0; simp [mAdd, mZero, mNeg] at this ⊢; linear_combination this
    · have := congrArg Mat2.b h0; simp [mAdd, mZero, mNeg] at this ⊢; linear_combination this
    · have := congrArg Mat2.c h0; simp [mAdd, mZero, mNeg] at this ⊢; linear_combination this
    · have := congrArg Mat2.d h0; simp [mAdd, mZero, mNeg] at this ⊢; linear_combination this
  have h1 : mTr (mMul (mat v) (mMul (mat u) (mat v))) = 0 := by
    rw [mTr_mul_comm, mMul_assoc, mat_sq]
    have : mMul (mat u) (mNeg mOne) = mNeg (mat u) := by apply Mat2.ext <;> simp [mMul, mNeg, mOne]
    rw [this]
    have : mTr (mNeg (mat u)) = -mTr (mat u) := by simp [mTr, mNeg]; ring
    rw [this, mat_tr, neg_zero]
  rcases mat_third u v h with ht | ht
  · rw [ht]; exact h1
  · rw [ht]
    have : mTr (mMul (mat v) (mNeg (mMul (mat u) (mat v)))) =
        -mTr (mMul (mat v) (mMul (mat u) (mat v))) := by simp [mTr, mMul, mNeg]; ring
    rw [this, h1, neg_zero]

lemma third_ne_right {u v : V} (h : Adj u v) : third u v h ≠ v := by
  intro heq
  have h1 := adj_right_third h
  rw [heq] at h1
  exact adj_irrefl v h1

lemma third_invol {u v : V} (h : Adj u v) :
    third u (third u v h) (adj_left_third h) = v := by
  apply mat_inj_pm
  have hmul : ∀ X : Mat2, mMul (mat u) (mNeg X) = mNeg (mMul (mat u) X) := by
    intro X; apply Mat2.ext <;> simp [mMul, mNeg] <;> ring
  have hsq : mMul (mat u) (mMul (mat u) (mat v)) = mNeg (mat v) := by
    rw [← mMul_assoc, mat_sq]; apply Mat2.ext <;> simp [mMul, mNeg, mOne]
  have hnn : ∀ X : Mat2, mNeg (mNeg X) = X := by
    intro X; apply Mat2.ext <;> simp [mNeg]
  rcases mat_third u (third u v h) (adj_left_third h) with h1 | h1 <;>
  rcases mat_third u v h with h2 | h2
  · right; rw [h1, h2, hsq]
  · left; rw [h1, h2, hmul, hsq, hnn]
  · left; rw [h1, h2, hsq, hnn]
  · right; rw [h1, h2, hmul, hsq, hnn]

lemma card_circle_gen {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hnsq : ∀ x : K, x * x ≠ -1)
    (hcirc : (3 : K) * 3 + 25 * 25 = -1)
    (h50 : (50 : K) ≠ 0) (h25 : (25 : K) ≠ -25) :
    (Finset.univ.filter (fun p : K × K => p.1 * p.1 + p.2 * p.2 = -1)).card =
      Fintype.card K + 1 := by
  set S := Finset.univ.filter (fun p : K × K => p.1 * p.1 + p.2 * p.2 = -1)
  let pInf : K × K := (3, -25)
  have hpInf : pInf ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, pInf]
    linear_combination hcirc
  let phi : K → K × K := fun t =>
    let s := -(6 + 50 * t) * (1 + t * t)⁻¹
    (3 + s, 25 + t * s)
  have hden : ∀ t : K, (1 : K) + t * t ≠ 0 := by
    intro t ht
    exact hnsq t (by linear_combination ht)
  have hmem : ∀ t : K, phi t ∈ S := by
    intro t
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, phi]
    have hd := hden t
    have hs : (-(6 + 50 * t) * (1 + t * t)⁻¹) * (1 + t * t) = -(6 + 50 * t) := by
      rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
    have hcalc : (3 + -(6 + 50 * t) * (1 + t * t)⁻¹) * (3 + -(6 + 50 * t) * (1 + t * t)⁻¹) +
        (25 + t * (-(6 + 50 * t) * (1 + t * t)⁻¹)) * (25 + t * (-(6 + 50 * t) * (1 + t * t)⁻¹)) =
        (3 * 3 + 25 * 25) + (-(6 + 50 * t) * (1 + t * t)⁻¹) *
          ((-(6 + 50 * t) * (1 + t * t)⁻¹) * (1 + t * t) + (6 + 50 * t)) := by ring
    rw [hcalc, hs, hcirc]
    ring
  have hne : ∀ t : K, phi t ≠ pInf := by
    intro t heq
    have h1 : (phi t).1 = 3 := congrArg Prod.fst heq
    have h2 : (phi t).2 = -25 := congrArg Prod.snd heq
    simp only [phi] at h1 h2
    have hs0 : -(6 + 50 * t) * (1 + t * t)⁻¹ = 0 := by linear_combination h1
    rw [hs0, mul_zero, add_zero] at h2
    exact h25 h2
  have hinj : Function.Injective phi := by
    intro t₁ t₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [phi] at h1 h2
    set s₁ := -(6 + 50 * t₁) * (1 + t₁ * t₁)⁻¹
    set s₂ := -(6 + 50 * t₂) * (1 + t₂ * t₂)⁻¹
    have hs : s₁ = s₂ := by linear_combination h1
    have hts : t₁ * s₁ = t₂ * s₂ := by linear_combination h2
    rw [← hs] at hts
    by_cases hs0 : s₁ = 0
    · have h61 : 6 + 50 * t₁ = 0 := by
        have : -(6 + 50 * t₁) = s₁ * (1 + t₁ * t₁) := by
          simp only [s₁, mul_assoc, inv_mul_cancel₀ (hden t₁), mul_one]
        rw [hs0, zero_mul] at this
        linear_combination -this
      have h62 : 6 + 50 * t₂ = 0 := by
        have : -(6 + 50 * t₂) = s₂ * (1 + t₂ * t₂) := by
          simp only [s₂, mul_assoc, inv_mul_cancel₀ (hden t₂), mul_one]
        rw [← hs, hs0, zero_mul] at this
        linear_combination -this
      have h50t : (50 : K) * (t₁ - t₂) = 0 := by linear_combination h61 - h62
      rcases mul_eq_zero.mp h50t with h5 | hd
      · exact (h50 h5).elim
      · exact sub_eq_zero.mp hd
    · exact mul_right_cancel₀ hs0 hts
  have hsurj : S = insert pInf (Finset.univ.image phi) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hab
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      by_cases ha3 : a = 3
      · subst ha3
        have hbsq : b * b = 25 * 25 := by linear_combination hab - hcirc
        have hb : b = 25 ∨ b = -25 := by
          have : (b - 25) * (b + 25) = 0 := by linear_combination hbsq
          rcases mul_eq_zero.mp this with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        rcases hb with rfl | rfl
        · right
          refine ⟨-(6 : K) * (50 : K)⁻¹, ?_⟩
          have hnum : (6 : K) + 50 * (-(6 : K) * 50⁻¹) = 0 := by
            calc (6 : K) + 50 * (-(6 : K) * 50⁻¹) = 6 - 6 * (50 * 50⁻¹) := by ring
              _ = 6 - 6 * 1 := by rw [mul_inv_cancel₀ h50]
              _ = 0 := by ring
          dsimp only [phi]
          rw [hnum, neg_zero, zero_mul, add_zero, mul_zero, add_zero]
        · left; rfl
      · right
        have hda : a - 3 ≠ 0 := sub_ne_zero.mpr ha3
        let t := (b - 25) * (a - 3)⁻¹
        refine ⟨t, ?_⟩
        have hb_eq : b - 25 = t * (a - 3) := by
          simp only [t, mul_assoc, inv_mul_cancel₀ hda, mul_one]
        have heq0 : (a - 3) * ((a - 3) * (1 + t * t) + (6 + 50 * t)) = 0 := by
          have h1 : (a - 3) * (a - 3) + (b - 25) * (b - 25) + 6 * (a - 3) + 50 * (b - 25) = 0 := by
            linear_combination hab - hcirc
          rw [hb_eq] at h1
          linear_combination h1
        have hlin : (a - 3) * (1 + t * t) = -(6 + 50 * t) := by
          rcases mul_eq_zero.mp heq0 with h0 | h2
          · exact (hda h0).elim
          · linear_combination h2
        have hs_eq : -(6 + 50 * t) * (1 + t * t)⁻¹ = a - 3 := by
          rw [← hlin, mul_assoc, mul_inv_cancel₀ (hden t), mul_one]
        simp only [phi, hs_eq]
        apply Prod.ext
        · ring
        · linear_combination -hb_eq
    · rintro (heq | ⟨t, heq⟩)
      · rw [heq]; exact hpInf
      · rw [← heq]; exact hmem t
  have hnotmem : pInf ∉ Finset.univ.image phi := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hne
  rw [hsurj, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj, Finset.card_univ]

lemma card_circle : (Finset.univ.filter (fun p : F × F => p.1 * p.1 + p.2 * p.2 = -1)).card = 128 := by
  have h50 : (50 : F) ≠ 0 := by decide
  have h25 : (25 : F) ≠ -25 := by decide
  have : Fact (Nat.Prime 127) := ⟨prime127⟩
  have h := card_circle_gen (K := F) sq_ne_neg_one base_circle h50 h25
  rw [ZMod.card] at h
  exact h

lemma card_eq_of_bij_two {α β : Type*} [DecidableEq β] (A : Finset α) (S : Finset β)
    (f1 f2 : α → β) (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ a1 ∈ A, ∀ a2 ∈ A, f1 a1 ≠ f2 a2)
    (hcov : ∀ b, b ∈ S ↔ (∃ a ∈ A, f1 a = b) ∨ (∃ a ∈ A, f2 a = b)) :
    2 * A.card = S.card := by
  have hd : Disjoint (A.image f1) (A.image f2) := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨a2, ha2, h2eq⟩
    exact hdisj a1 ha1 a2 ha2 h2eq.symm
  have hu : A.image f1 ∪ A.image f2 = S := by
    ext b
    simp only [Finset.mem_union, Finset.mem_image, hcov]
  rw [← hu, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ hf1,
      Finset.card_image_of_injective _ hf2]
  omega

lemma card_eq_of_bij_split {α : Type*} [DecidableEq α] (U R B : Finset α)
    (f : α → α) (hf : Function.Injective f)
    (himg : ∀ w, w ∈ B ↔ ∃ v ∈ R, f v = w)
    (hdisj : ∀ v, ¬ (v ∈ R ∧ v ∈ B))
    (hcov : ∀ v, v ∈ U ↔ v ∈ R ∨ v ∈ B) :
    2 * R.card = U.card ∧ 2 * B.card = U.card := by
  have hRB_eq : R.image f = B := by
    ext w; simp only [Finset.mem_image, himg]
  have hRB : R.card = B.card := by rw [← hRB_eq, Finset.card_image_of_injective _ hf]
  have hd : Disjoint R B := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact hdisj v ⟨h1, h2⟩
  have hu : R ∪ B = U := by
    ext v; simp only [Finset.mem_union, hcov]
  have hs : R.card + B.card = U.card := by rw [← Finset.card_union_of_disjoint hd, hu]
  omega

lemma deg_u0 : (Finset.univ.filter (fun v : V => Adj u0 v)).card = 64 := by
  let A := Finset.univ.filter (fun v : V => Adj u0 v)
  let S := Finset.univ.filter (fun p : F × F => p.1 * p.1 + p.2 * p.2 = -1)
  let fPos : V → F × F := fun v => (v.1, bVal v.2)
  let fNeg : V → F × F := fun v => (-v.1, -bVal v.2)
  have hfPos_inj : Function.Injective fPos := by
    intro v₁ v₂ h
    dsimp only [fPos] at h
    exact Prod.ext (congrArg (Prod.fst : F × F → F) h) (bVal_inj (congrArg (Prod.snd : F × F → F) h))
  have hfNeg_inj : Function.Injective fNeg := by
    intro v₁ v₂ h
    dsimp only [fNeg] at h
    have h1 : v₁.1 = v₂.1 := neg_inj.mp (congrArg (Prod.fst : F × F → F) h)
    have h2 : bVal v₁.2 = bVal v₂.2 := neg_inj.mp (congrArg (Prod.snd : F × F → F) h)
    exact Prod.ext h1 (bVal_inj h2)
  have h2 := card_eq_of_bij_two A S fPos fNeg hfPos_inj hfNeg_inj
    (fun v₁ _ v₂ _ h => bVal_ne_neg v₁.2 v₂.2 (congrArg (Prod.snd : F × F → F) h))
    (by
      rintro ⟨a, b⟩
      simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hab
        have hbne : b ≠ 0 := by
          intro hb0
          rw [hb0, mul_zero, add_zero] at hab
          exact sq_ne_neg_one a hab
        have hb0 : b.val ≠ 0 := fun hz => hbne ((ZMod.val_eq_zero b).mp hz)
        have hlt : b.val < 127 := b.val_lt
        by_cases hle : b.val ≤ 63
        · left
          let k : Fin 63 := ⟨b.val - 1, by omega⟩
          have hbk : bVal k = b := by
            unfold bVal
            have : b.val - 1 + 1 = b.val := by omega
            simp only [k, this, ZMod.natCast_zmod_val]
          refine ⟨(a, k), ?_, ?_⟩
          · rw [adj_u0_iff]
            simp only [mat, hbk]
            calc b = (b * b) * b⁻¹ := by rw [mul_assoc, f_mul_inv hbne, mul_one]
              _ = (-1 - a * a) * b⁻¹ := by rw [show b * b = -1 - a * a by linear_combination hab]
          · simp [fPos, hbk]
        · right
          let k : Fin 63 := ⟨126 - b.val, by omega⟩
          have hbk : bVal k = -b := by
            unfold bVal
            have h1 : 126 - b.val + 1 = 127 - b.val := by omega
            simp only [k, h1]
            have hcast : ((127 - b.val : ℕ) : F) + ((b.val : ℕ) : F) = ((127 : ℕ) : F) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
            rw [ZMod.natCast_zmod_val] at hcast
            have h127 : ((127 : ℕ) : F) = 0 := by decide
            rw [h127] at hcast
            exact eq_neg_of_add_eq_zero_left hcast
          refine ⟨(-a, k), ?_, ?_⟩
          · rw [adj_u0_iff]
            simp only [mat, hbk]
            have hnb : -b ≠ 0 := neg_ne_zero.mpr hbne
            calc -b = (-b * -b) * (-b)⁻¹ := by rw [mul_assoc, f_mul_inv hnb, mul_one]
              _ = (-1 - -a * -a) * (-b)⁻¹ := by
                  rw [show -b * -b = -1 - -a * -a by linear_combination hab]
          · simp [fNeg, hbk]
      · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
        · have hv' := (adj_u0_iff v).mp hv
          have hdet := mat_det v
          have htr : (mat v).d = -(mat v).a := eq_neg_of_add_eq_zero_right (mat_tr v)
          simp only [mDet, htr, ← hv'] at hdet
          dsimp only [fPos] at h
          have ha : v.1 = a := congrArg (Prod.fst : F × F → F) h
          have hb : bVal v.2 = b := congrArg (Prod.snd : F × F → F) h
          simp only [mat] at hdet
          rw [ha, hb] at hdet
          linear_combination -hdet
        · have hv' := (adj_u0_iff v).mp hv
          have hdet := mat_det v
          have htr : (mat v).d = -(mat v).a := eq_neg_of_add_eq_zero_right (mat_tr v)
          simp only [mDet, htr, ← hv'] at hdet
          dsimp only [fNeg] at h
          have ha : -v.1 = a := congrArg (Prod.fst : F × F → F) h
          have hb : -bVal v.2 = b := congrArg (Prod.snd : F × F → F) h
          simp only [mat] at hdet
          rw [← ha, ← hb]
          linear_combination -hdet)
  have hS : S.card = 128 := card_circle
  change A.card = 64
  omega

lemma deg_all (u : V) : (Finset.univ.filter (fun v : V => Adj u v)).card = 64 := by
  obtain ⟨g, hg, hgu⟩ := conj_to_u0 u
  have hgi : mDet (mInv g) ≠ 0 := by rw [mDet_inv hg]; exact f_inv_ne_zero hg
  have hgu' : act g hg u0 = u := by
    apply mat_inj_pm
    rcases mat_act g hg u0 with h | h
    · left; rw [h]; exact hgu
    · right; rw [h]; change mNeg (mConj g X0) = mNeg (mat u); rw [hgu]
  have hbij : (Finset.univ.filter (fun v : V => Adj u0 v)).image (act g hg) =
      Finset.univ.filter (fun v : V => Adj u v) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [← hgu']
      exact (adj_act_iff g hg u0 v).mpr hv
    · intro hw
      refine ⟨act (mInv g) hgi w, ?_, act_act_inv g hg w⟩
      have := (adj_act_iff g hg u0 (act (mInv g) hgi w)).mp (by rw [hgu', act_act_inv g hg w]; exact hw)
      exact this
  rw [← hbij, Finset.card_image_of_injective]
  · exact deg_u0
  · intro x y hxy
    calc x = act (mInv g) hgi (act g hg x) := (act_inv_act g hg x).symm
      _ = act (mInv g) hgi (act g hg y) := by rw [hxy]
      _ = y := act_inv_act g hg y

def IsRedPair (u v : V) : Prop :=
  ∃ g : Mat2, mDet g ≠ 0 ∧ IsSq (mDet g) ∧
    (mConj g X0 = mat u ∨ mConj g X0 = mNeg (mat u)) ∧
    (mConj g Y0 = mat v ∨ mConj g Y0 = mNeg (mat v))

lemma isRedPair_symm {u v : V} (h : IsRedPair u v) : IsRedPair v u := by
  rcases h with ⟨g, hg, hsq, hX, hY⟩
  let h2 : Mat2 := mAdd X0 Y0
  have hh2_det : mDet h2 = 2 := by
    rw [show h2 = mAdd X0 Y0 from rfl, X0_eq, Y0_eq]
    simp [mAdd, mDet]; decide
  have hh2_ne : mDet h2 ≠ 0 := by rw [hh2_det]; exact two_ne_zero
  have hh2_X : mConj h2 X0 = Y0 := by
    rw [mConj_eq_iff hh2_ne, show h2 = mAdd X0 Y0 from rfl, X0_eq, Y0_eq]
    apply Mat2.ext <;> simp [mAdd, mMul] <;> decide
  have hh2_Y : mConj h2 Y0 = X0 := by
    rw [mConj_eq_iff hh2_ne, show h2 = mAdd X0 Y0 from rfl, X0_eq, Y0_eq]
    apply Mat2.ext <;> simp [mAdd, mMul] <;> decide
  refine ⟨mMul g h2, ?_, ?_, ?_, ?_⟩
  · rw [mDet_mul]; exact f_mul_ne_zero hg hh2_ne
  · rw [mDet_mul, hh2_det]; exact isSq_mul hsq isSq_two
  · rw [mConj_comp hg hh2_ne, hh2_X]; exact hY
  · rw [mConj_comp hg hh2_ne, hh2_Y]; exact hX

lemma isRedPair_third {u v : V} (huv : Adj u v) (h : IsRedPair u v) :
    IsRedPair u (third u v huv) := by
  rcases h with ⟨g, hg, hsq, hX, hY⟩
  let h3 : Mat2 := mAdd Y0 Z0
  have hh3_det : mDet h3 = 2 := by
    rw [show h3 = mAdd Y0 Z0 from rfl, Y0_eq, Z0_eq]
    simp [mAdd, mDet]; decide
  have hh3_ne : mDet h3 ≠ 0 := by rw [hh3_det]; exact two_ne_zero
  have hh3_X : mConj h3 X0 = mNeg X0 := by
    rw [mConj_eq_iff hh3_ne, show h3 = mAdd Y0 Z0 from rfl, X0_eq, Y0_eq, Z0_eq]
    apply Mat2.ext <;> simp [mAdd, mMul, mNeg] <;> decide
  have hh3_Y : mConj h3 Y0 = Z0 := by
    rw [mConj_eq_iff hh3_ne, show h3 = mAdd Y0 Z0 from rfl, Y0_eq, Z0_eq]
    apply Mat2.ext <;> simp [mAdd, mMul] <;> decide
  have hnn : ∀ M : Mat2, mNeg (mNeg M) = M := by intro M; apply Mat2.ext <;> simp [mNeg]
  have hmul_neg1 : ∀ M N : Mat2, mMul (mNeg M) N = mNeg (mMul M N) := by
    intro M N; apply Mat2.ext <;> simp [mMul, mNeg] <;> ring
  have hmul_neg2 : ∀ M N : Mat2, mMul M (mNeg N) = mNeg (mMul M N) := by
    intro M N; apply Mat2.ext <;> simp [mMul, mNeg] <;> ring
  have hZ : mConj g Z0 = mMul (mat u) (mat v) ∨ mConj g Z0 = mNeg (mMul (mat u) (mat v)) := by
    rw [show Z0 = mMul X0 Y0 from rfl, mConj_mul_mat hg]
    rcases hX with hX | hX <;> rcases hY with hY | hY
    · left; rw [hX, hY]
    · right; rw [hX, hY, hmul_neg2]
    · right; rw [hX, hY, hmul_neg1]
    · left; rw [hX, hY, hmul_neg1, hmul_neg2, hnn]
  refine ⟨mMul g h3, ?_, ?_, ?_, ?_⟩
  · rw [mDet_mul]; exact f_mul_ne_zero hg hh3_ne
  · rw [mDet_mul, hh3_det]; exact isSq_mul hsq isSq_two
  · rw [mConj_comp hg hh3_ne, hh3_X, mConj_neg]
    rcases hX with hX | hX
    · right; rw [hX]
    · left; rw [hX, hnn]
  · rw [mConj_comp hg hh3_ne, hh3_Y]
    rcases mat_third u v huv with ht | ht <;> rcases hZ with hZ | hZ
    · left; rw [ht, hZ]
    · right; rw [ht, hZ]
    · right; rw [ht, hZ, hnn]
    · left; rw [ht, hZ]

lemma mMul_sub4_left (X P Q R S : Mat2) :
    mMul X (mSub (mSub (mSub P Q) R) S) =
    mSub (mSub (mSub (mMul X P) (mMul X Q)) (mMul X R)) (mMul X S) := by
  apply Mat2.ext <;> simp [mMul, mSub, mAdd, mNeg] <;> ring

lemma mMul_sub4_right (P Q R S X : Mat2) :
    mMul (mSub (mSub (mSub P Q) R) S) X =
    mSub (mSub (mSub (mMul P X) (mMul Q X)) (mMul R X)) (mMul S X) := by
  apply Mat2.ext <;> simp [mMul, mSub, mAdd, mNeg] <;> ring

lemma gl2_trans_adj {u v : V} (huv : Adj u v) :
    ∃ g : Mat2, mDet g ≠ 0 ∧ mConj g X0 = mat u ∧ mConj g Y0 = mat v := by
  let X := mat u
  let Y := mat v
  let Z := mMul X Y
  have hXsq : mMul X X = mNeg mOne := mat_sq u
  have hYsq : mMul Y Y = mNeg mOne := mat_sq v
  have hXY : mAdd (mMul X Y) (mMul Y X) = mZero :=
    (anticomm_iff_tr_zero (mat_tr u) (mat_tr v)).mp huv
  have hYX : mMul Y X = mNeg Z := by
    apply Mat2.ext
    · have := congrArg Mat2.a hXY; simp [mAdd, mZero, mNeg, Z] at this ⊢; linear_combination this
    · have := congrArg Mat2.b hXY; simp [mAdd, mZero, mNeg, Z] at this ⊢; linear_combination this
    · have := congrArg Mat2.c hXY; simp [mAdd, mZero, mNeg, Z] at this ⊢; linear_combination this
    · have := congrArg Mat2.d hXY; simp [mAdd, mZero, mNeg, Z] at this ⊢; linear_combination this
  have hX0sq : mMul X0 X0 = mNeg mOne := mat_sq u0
  have hY0sq : mMul Y0 Y0 = mNeg mOne := mat_sq v0
  have hY0X0 : mMul Y0 X0 = mNeg Z0 := by
    rw [X0_eq, Y0_eq, Z0_eq]; apply Mat2.ext <;> simp [mMul, mNeg]
  have hX0Z0 : mMul X0 Z0 = mNeg Y0 := by
    rw [X0_eq, Y0_eq, Z0_eq]; apply Mat2.ext <;> simp [mMul, mNeg]
  have hZ0X0 : mMul Z0 X0 = Y0 := by
    rw [X0_eq, Y0_eq, Z0_eq]; apply Mat2.ext <;> simp [mMul]
  have hY0Z0 : mMul Y0 Z0 = X0 := by
    rw [X0_eq, Y0_eq, Z0_eq]; apply Mat2.ext <;> simp [mMul] <;> decide
  have hZ0Y0 : mMul Z0 Y0 = mNeg X0 := by
    rw [X0_eq, Y0_eq, Z0_eq]; apply Mat2.ext <;> simp [mMul, mNeg] <;> decide
  have hXZ : mMul X Z = mNeg Y := by
    change mMul X (mMul X Y) = mNeg Y
    rw [← mMul_assoc, hXsq]; apply Mat2.ext <;> simp [mMul, mNeg, mOne]
  have hYZ : mMul Y Z = X := by
    change mMul Y (mMul X Y) = X
    rw [← mMul_assoc, hYX]
    have : mMul (mNeg (mMul X Y)) Y = mNeg (mMul X (mMul Y Y)) := by
      apply Mat2.ext <;> simp [mMul, mNeg] <;> ring
    rw [this, hYsq]; apply Mat2.ext <;> simp [mMul, mNeg, mOne]
  let phi : Mat2 → Mat2 := fun A =>
    mSub (mSub (mSub A (mMul (mMul X A) X0)) (mMul (mMul Y A) Y0)) (mMul (mMul Z A) Z0)
  have hsub4_x : ∀ P Q R S : Mat2,
      mSub (mSub (mSub P (mNeg Q)) R) (mNeg S) = mSub (mSub (mSub Q (mNeg P)) (mNeg S)) R := by
    intro P Q R S; apply Mat2.ext <;> simp [mSub, mAdd, mNeg] <;> ring
  have hsub4_y : ∀ P Q R S : Mat2,
      mSub (mSub (mSub P (mNeg Q)) (mNeg R)) S = mSub (mSub (mSub R S) (mNeg P)) (mNeg Q) := by
    intro P Q R S; apply Mat2.ext <;> simp [mSub, mAdd, mNeg] <;> ring
  have hcommX : ∀ A : Mat2, mMul X (phi A) = mMul (phi A) X0 := by
    intro A
    have h1 : mMul X (mMul (mMul X A) X0) = mNeg (mMul A X0) := by
      rw [← mMul_assoc, ← mMul_assoc, hXsq]; apply Mat2.ext <;> simp [mMul, mNeg, mOne] <;> ring
    have h2 : mMul X (mMul (mMul Y A) Y0) = mMul (mMul Z A) Y0 := by
      rw [← mMul_assoc, ← mMul_assoc]
    have h3 : mMul X (mMul (mMul Z A) Z0) = mNeg (mMul (mMul Y A) Z0) := by
      rw [← mMul_assoc, ← mMul_assoc, hXZ]; apply Mat2.ext <;> simp [mMul, mNeg] <;> ring
    have h4 : mMul (mMul (mMul X A) X0) X0 = mNeg (mMul X A) := by
      rw [mMul_assoc, hX0sq]; apply Mat2.ext <;> simp [mMul, mNeg, mOne]
    have h5 : mMul (mMul (mMul Y A) Y0) X0 = mNeg (mMul (mMul Y A) Z0) := by
      rw [mMul_assoc, hY0X0]; apply Mat2.ext <;> simp [mMul, mNeg] <;> ring
    have h6 : mMul (mMul (mMul Z A) Z0) X0 = mMul (mMul Z A) Y0 := by
      rw [mMul_assoc, hZ0X0]
    change mMul X (mSub (mSub (mSub A _) _) _) = mMul (mSub (mSub (mSub A _) _) _) X0
    rw [mMul_sub4_left, mMul_sub4_right, h1, h2, h3, h4, h5, h6]
    exact hsub4_x _ _ _ _
  have hcommY : ∀ A : Mat2, mMul Y (phi A) = mMul (phi A) Y0 := by
    intro A
    have h1 : mMul Y (mMul (mMul X A) X0) = mNeg (mMul (mMul Z A) X0) := by
      rw [← mMul_assoc, ← mMul_assoc, hYX]; apply Mat2.ext <;> simp [mMul, mNeg] <;> ring
    have h2 : mMul Y (mMul (mMul Y A) Y0) = mNeg (mMul A Y0) := by
      rw [← mMul_assoc, ← mMul_assoc, hYsq]; apply Mat2.ext <;> simp [mMul, mNeg, mOne] <;> ring
    have h3 : mMul Y (mMul (mMul Z A) Z0) = mMul (mMul X A) Z0 := by
      rw [← mMul_assoc, ← mMul_assoc, hYZ]
    have h4 : mMul (mMul (mMul X A) X0) Y0 = mMul (mMul X A) Z0 := by
      rw [mMul_assoc]; rfl
    have h5 : mMul (mMul (mMul Y A) Y0) Y0 = mNeg (mMul Y A) := by
      rw [mMul_assoc, hY0sq]; apply Mat2.ext <;> simp [mMul, mNeg, mOne]
    have h6 : mMul (mMul (mMul Z A) Z0) Y0 = mNeg (mMul (mMul Z A) X0) := by
      rw [mMul_assoc, hZ0Y0]; apply Mat2.ext <;> simp [mMul, mNeg] <;> ring
    change mMul Y (mSub (mSub (mSub A _) _) _) = mMul (mSub (mSub (mSub A _) _) _) Y0
    rw [mMul_sub4_left, mMul_sub4_right, h1, h2, h3, h4, h5, h6]
    exact hsub4_y _ _ _ _
  let E00 : Mat2 := ⟨1, 0, 0, 0⟩
  let E01 : Mat2 := ⟨0, 1, 0, 0⟩
  let E10 : Mat2 := ⟨0, 0, 1, 0⟩
  let E11 : Mat2 := ⟨0, 0, 0, 1⟩
  have htr_sum : (phi E00).a + (phi E01).b + (phi E10).c + (phi E11).d = 4 := by
    have hXd : X.d = -X.a := eq_neg_of_add_eq_zero_right (mat_tr u)
    have hYd : Y.d = -Y.a := eq_neg_of_add_eq_zero_right (mat_tr v)
    have hZd : Z.d = -Z.a := eq_neg_of_add_eq_zero_right huv
    have hX0d : X0.d = -X0.a := eq_neg_of_add_eq_zero_right (mat_tr u0)
    have hY0d : Y0.d = -Y0.a := eq_neg_of_add_eq_zero_right (mat_tr v0)
    have hZ0d : Z0.d = -Z0.a := eq_neg_of_add_eq_zero_right adj_u0_v0
    simp only [phi, E00, E01, E10, E11, mSub, mAdd, mNeg, mMul]
    rw [hXd, hYd, hZd, hX0d, hY0d, hZ0d]
    ring
  have hex_nz : ∃ A : Mat2, phi A ≠ mZero := by
    by_contra hall
    push Not at hall
    have h00 := hall E00
    have h01 := hall E01
    have h10 := hall E10
    have h11 := hall E11
    rw [h00, h01, h10, h11] at htr_sum
    simp [mZero] at htr_sum
    exact (by decide : (0 : F) ≠ 4) htr_sum
  obtain ⟨A, hAnz⟩ := hex_nz
  let g := phi A
  have hg_det : mDet g ≠ 0 := by
    intro hdet0
    have hcomm : mMul X g = mMul g X0 := hcommX A
    have hker : ∃ p q : F, (p ≠ 0 ∨ q ≠ 0) ∧
        g.a * p + g.b * q = 0 ∧ g.c * p + g.d * q = 0 := by
      by_cases h1 : g.a ≠ 0 ∨ g.b ≠ 0
      · refine ⟨g.b, -g.a, ?_, by ring, ?_⟩
        · rcases h1 with ha | hb
          · right; exact neg_ne_zero.mpr ha
          · left; exact hb
        · have : g.c * g.b + g.d * -g.a = -mDet g := by simp [mDet]; ring
          rw [this, hdet0, neg_zero]
      · push Not at h1
        by_cases h2 : g.c ≠ 0 ∨ g.d ≠ 0
        · refine ⟨g.d, -g.c, ?_, ?_, by ring⟩
          · rcases h2 with hc | hd
            · right; exact neg_ne_zero.mpr hc
            · left; exact hd
          · simp [h1.1, h1.2]
        · push Not at h2
          exact (hAnz (Mat2.ext h1.1 h1.2 h2.1 h2.2)).elim
    obtain ⟨p, q, hpq, hk1, hk2⟩ := hker
    have hrot1 : g.a * q - g.b * p = 0 := by
      have ha : (mMul X g).a = (mMul g X0).a := congrArg Mat2.a hcomm
      have hb : (mMul X g).b = (mMul g X0).b := congrArg Mat2.b hcomm
      rw [X0_eq] at ha hb
      simp only [mMul] at ha hb
      have h1 : (X.a * g.a + X.b * g.c) * p + (X.a * g.b + X.b * g.d) * q = 0 := by
        linear_combination X.a * hk1 + X.b * hk2
      rw [ha, hb] at h1
      linear_combination h1
    have hrot2 : g.c * q - g.d * p = 0 := by
      have hc : (mMul X g).c = (mMul g X0).c := congrArg Mat2.c hcomm
      have hd : (mMul X g).d = (mMul g X0).d := congrArg Mat2.d hcomm
      rw [X0_eq] at hc hd
      simp only [mMul] at hc hd
      have h2 : (X.c * g.a + X.d * g.c) * p + (X.c * g.b + X.d * g.d) * q = 0 := by
        linear_combination X.c * hk1 + X.d * hk2
      rw [hc, hd] at h2
      linear_combination h2
    have hnorm : p * p + q * q ≠ 0 := sq_add_sq_ne_zero hpq
    have hga : g.a = 0 := by
      have : g.a * (p * p + q * q) = 0 := by linear_combination p * hk1 + q * hrot1
      exact (f_mul_eq_zero.mp this).resolve_right hnorm
    have hgb : g.b = 0 := by
      have : g.b * (p * p + q * q) = 0 := by linear_combination q * hk1 - p * hrot1
      exact (f_mul_eq_zero.mp this).resolve_right hnorm
    have hgc : g.c = 0 := by
      have : g.c * (p * p + q * q) = 0 := by linear_combination p * hk2 + q * hrot2
      exact (f_mul_eq_zero.mp this).resolve_right hnorm
    have hgd : g.d = 0 := by
      have : g.d * (p * p + q * q) = 0 := by linear_combination q * hk2 - p * hrot2
      exact (f_mul_eq_zero.mp this).resolve_right hnorm
    exact hAnz (Mat2.ext hga hgb hgc hgd)
  refine ⟨g, hg_det, ?_, ?_⟩
  · exact (mConj_eq_iff hg_det X0 X).mpr (hcommX A).symm
  · exact (mConj_eq_iff hg_det Y0 Y).mpr (hcommY A).symm

lemma stab_T0_isSq {g : Mat2} (hg : mDet g ≠ 0)
    (hX : mConj g X0 = X0 ∨ mConj g X0 = mNeg X0)
    (hY : mConj g Y0 = Y0 ∨ mConj g Y0 = mNeg Y0) : IsSq (mDet g) := by
  have hred : ∀ h : Mat2, mDet h ≠ 0 → mConj h X0 = X0 → mConj h Y0 = Y0 → IsSq (mDet h) := by
    intro h hh h1 h2
    have hm1 := (mConj_eq_iff hh X0 X0).mp h1
    have hm2 := (mConj_eq_iff hh Y0 Y0).mp h2
    rw [X0_eq] at hm1
    rw [Y0_eq] at hm2
    have h1a := congrArg Mat2.a hm1
    have h1b := congrArg Mat2.b hm1
    have h2a := congrArg Mat2.a hm2
    simp only [mMul] at h1a h1b h2a
    have hbc : h.c = -h.b := by linear_combination -h1a
    have had : h.d = h.a := by linear_combination -h1b
    have hb50 : (50 : F) * h.b = 0 := by
      rw [hbc] at h2a
      linear_combination h2a
    have hb0 : h.b = 0 := (f_mul_eq_zero.mp hb50).resolve_left (by decide)
    have hc0 : h.c = 0 := by rw [hbc, hb0, neg_zero]
    have hdet : mDet h = h.a * h.a := by simp [mDet, had, hb0, hc0]
    have ha0 : h.a ≠ 0 := by
      intro ha
      rw [hdet, ha, zero_mul] at hh
      exact hh rfl
    rw [hdet]
    exact isSq_sq ha0
  have hX0_det : mDet X0 = 1 := mat_det u0
  have hY0_det : mDet Y0 = 1 := mat_det v0
  have hZ0_det : mDet Z0 = 1 := by rw [Z0, mDet_mul, hX0_det, hY0_det, mul_one]
  have h1ne : (1 : F) ≠ 0 := by decide
  have hX0_X : mConj X0 X0 = X0 := by
    rw [mConj_eq_iff (by rw [hX0_det]; exact h1ne)]
  have hX0_Y : mConj X0 Y0 = mNeg Y0 := by
    rw [mConj_eq_iff (by rw [hX0_det]; exact h1ne), X0_eq, Y0_eq]
    apply Mat2.ext <;> simp [mMul, mNeg]
  have hY0_X : mConj Y0 X0 = mNeg X0 := by
    rw [mConj_eq_iff (by rw [hY0_det]; exact h1ne), X0_eq, Y0_eq]
    apply Mat2.ext <;> simp [mMul, mNeg]
  have hY0_Y : mConj Y0 Y0 = Y0 := by
    rw [mConj_eq_iff (by rw [hY0_det]; exact h1ne)]
  have hZ0_X : mConj Z0 X0 = mNeg X0 := by
    rw [mConj_eq_iff (by rw [hZ0_det]; exact h1ne), X0_eq, Z0_eq]
    apply Mat2.ext <;> simp [mMul, mNeg]
  have hZ0_Y : mConj Z0 Y0 = mNeg Y0 := by
    rw [mConj_eq_iff (by rw [hZ0_det]; exact h1ne), Y0_eq, Z0_eq]
    apply Mat2.ext <;> simp [mMul, mNeg] <;> decide
  have hnn : ∀ M : Mat2, mNeg (mNeg M) = M := by intro M; apply Mat2.ext <;> simp [mNeg]
  rcases hX with hX | hX <;> rcases hY with hY | hY
  · exact hred g hg hX hY
  · have h := hred (mMul X0 g) (by rw [mDet_mul, hX0_det, one_mul]; exact hg)
      (by rw [mConj_comp (by rw [hX0_det]; exact h1ne) hg, hX, hX0_X])
      (by rw [mConj_comp (by rw [hX0_det]; exact h1ne) hg, hY, mConj_neg, hX0_Y, hnn])
    rwa [mDet_mul, hX0_det, one_mul] at h
  · have h := hred (mMul Y0 g) (by rw [mDet_mul, hY0_det, one_mul]; exact hg)
      (by rw [mConj_comp (by rw [hY0_det]; exact h1ne) hg, hX, mConj_neg, hY0_X, hnn])
      (by rw [mConj_comp (by rw [hY0_det]; exact h1ne) hg, hY, hY0_Y])
    rwa [mDet_mul, hY0_det, one_mul] at h
  · have h := hred (mMul Z0 g) (by rw [mDet_mul, hZ0_det, one_mul]; exact hg)
      (by rw [mConj_comp (by rw [hZ0_det]; exact h1ne) hg, hX, mConj_neg, hZ0_X, hnn])
      (by rw [mConj_comp (by rw [hZ0_det]; exact h1ne) hg, hY, mConj_neg, hZ0_Y, hnn])
    rwa [mDet_mul, hZ0_det, one_mul] at h

def flipMat (u : V) : Mat2 := mAdd (mSmul 3 mOne) (mSmul 25 (mat u))

lemma det_flipMat (u : V) : mDet (flipMat u) = -1 := by
  have htr : (mat u).d = -(mat u).a := eq_neg_of_add_eq_zero_right (mat_tr u)
  have hdet : mDet (mat u) = 1 := mat_det u
  have hbc : -(mat u).a * (mat u).a - (mat u).b * (mat u).c = 1 := by
    simpa [mDet, htr] using hdet
  have hcirc := base_circle
  simp only [flipMat, mDet, mAdd, mSmul, mOne, htr]
  linear_combination 625 * hbc + hcirc

lemma det_flipMat_ne_zero (u : V) : mDet (flipMat u) ≠ 0 := by
  rw [det_flipMat]; decide

lemma conj_flipMat_self (u : V) : mConj (flipMat u) (mat u) = mat u := by
  rw [mConj_eq_iff (det_flipMat_ne_zero u)]
  apply Mat2.ext <;> simp [flipMat, mAdd, mSmul, mOne, mMul] <;> ring

lemma act_flipMat_self (u : V) : act (flipMat u) (det_flipMat_ne_zero u) u = u := by
  apply mat_inj_pm
  rcases mat_act (flipMat u) (det_flipMat_ne_zero u) u with h | h
  · left; rw [h, conj_flipMat_self]
  · right; rw [h, conj_flipMat_self]

lemma isRedPair_flip_iff {u v : V} (huv : Adj u v) :
    IsRedPair u (act (flipMat u) (det_flipMat_ne_zero u) v) ↔ ¬ IsRedPair u v := by
  let f := flipMat u
  have hf : mDet f ≠ 0 := det_flipMat_ne_zero u
  have hfd : mDet f = -1 := det_flipMat u
  have hfu : mConj f (mat u) = mat u := conj_flipMat_self u
  have hnn : ∀ M : Mat2, mNeg (mNeg M) = M := by intro M; apply Mat2.ext <;> simp [mNeg]
  constructor
  · rintro ⟨g, hg, hsqg, hX1, hY1⟩ ⟨h, hh, hsqh, hX2, hY2⟩
    have hfh : mDet (mMul f h) ≠ 0 := by rw [mDet_mul]; exact f_mul_ne_zero hf hh
    have hgi : mDet (mInv g) ≠ 0 := by rw [mDet_inv hg]; exact f_inv_ne_zero hg
    let k := mMul (mInv g) (mMul f h)
    have hk : mDet k ≠ 0 := by rw [mDet_mul]; exact f_mul_ne_zero hgi hfh
    have hkX : mConj k X0 = X0 ∨ mConj k X0 = mNeg X0 := by
      rw [mConj_comp hgi hfh, mConj_comp hf hh]
      have h1 : mConj f (mConj h X0) = mat u ∨ mConj f (mConj h X0) = mNeg (mat u) := by
        rcases hX2 with hX2 | hX2
        · left; rw [hX2, hfu]
        · right; rw [hX2, mConj_neg, hfu]
      rcases h1 with h1 | h1 <;> rcases hX1 with hX1 | hX1
      · left; rw [h1, ← hX1, mConj_inv_cancel hg]
      · right; rw [h1, ← hnn (mat u), ← hX1, mConj_neg, mConj_inv_cancel hg]
      · right; rw [h1, ← hX1, mConj_neg, mConj_inv_cancel hg]
      · left; rw [h1, ← hX1, mConj_inv_cancel hg]
    have hkY : mConj k Y0 = Y0 ∨ mConj k Y0 = mNeg Y0 := by
      rw [mConj_comp hgi hfh, mConj_comp hf hh]
      have h1 : mConj f (mConj h Y0) = mat (act f hf v) ∨
          mConj f (mConj h Y0) = mNeg (mat (act f hf v)) := by
        rcases mat_act f hf v with hact | hact <;> rcases hY2 with hY2 | hY2
        · left; rw [hY2, hact]
        · right; rw [hY2, mConj_neg, hact]
        · right; rw [hY2, hact, hnn]
        · left; rw [hY2, mConj_neg, hact]
      rcases h1 with h1 | h1 <;> rcases hY1 with hY1 | hY1
      · left; rw [h1, ← hY1, mConj_inv_cancel hg]
      · right; rw [h1, ← hnn (mat (act f hf v)), ← hY1, mConj_neg, mConj_inv_cancel hg]
      · right; rw [h1, ← hY1, mConj_neg, mConj_inv_cancel hg]
      · left; rw [h1, ← hY1, mConj_inv_cancel hg]
    have hsqk : IsSq (mDet k) := stab_T0_isSq hk hkX hkY
    have hdk : mDet k = -(mDet g)⁻¹ * mDet h := by
      simp only [k, mDet_mul, mDet_inv hg, hfd]; ring
    have hneg1 : mDet (mMul k (mMul g (mInv h))) = -1 := by
      rw [mDet_mul k _, mDet_mul g (mInv h), mDet_inv hh, hdk]
      calc -(mDet g)⁻¹ * mDet h * (mDet g * (mDet h)⁻¹)
          = -((mDet g * (mDet g)⁻¹) * (mDet h * (mDet h)⁻¹)) := by ring
        _ = -1 := by rw [f_mul_inv hg, f_mul_inv hh]; ring
    have hsq_neg1 : IsSq (-1 : F) := by
      rw [← hneg1, mDet_mul k _, mDet_mul g (mInv h), mDet_inv hh]
      exact isSq_mul hsqk (isSq_mul hsqg (isSq_inv hsqh))
    exact not_isSq_neg_one hsq_neg1
  · intro hnot
    obtain ⟨h, hh, hX, hY⟩ := gl2_trans_adj huv
    have hnot_sq : ¬ IsSq (mDet h) := fun hsq => hnot ⟨h, hh, hsq, Or.inl hX, Or.inl hY⟩
    have hsq_fh : IsSq (mDet (mMul f h)) := by
      rw [mDet_mul, hfd, neg_one_mul]
      exact (isSq_neg_iff hh).mpr hnot_sq
    refine ⟨mMul f h, by rw [mDet_mul]; exact f_mul_ne_zero hf hh, hsq_fh, ?_, ?_⟩
    · left; rw [mConj_comp hf hh, hX, hfu]
    · rw [mConj_comp hf hh, hY]
      rcases mat_act f hf v with hact | hact
      · left; exact hact.symm
      · right; rw [hact, hnn]

noncomputable def colorDec (u v : V) : Bool := by
  classical exact decide (IsRedPair u v)

lemma deg_color_all (u : V) (col : Bool) :
    (Finset.univ.filter (fun v : V => Adj u v ∧ colorDec u v = col)).card = 32 := by
  classical
  let U := Finset.univ.filter (fun v : V => Adj u v)
  let R := Finset.univ.filter (fun v : V => Adj u v ∧ colorDec u v = true)
  let B := Finset.univ.filter (fun v : V => Adj u v ∧ colorDec u v = false)
  let f := flipMat u
  have hf := det_flipMat_ne_zero u
  have hfi : mDet (mInv f) ≠ 0 := by rw [mDet_inv hf]; exact f_inv_ne_zero hf
  have hcolT : ∀ x y, colorDec x y = true ↔ IsRedPair x y := by
    intro x y; unfold colorDec; simp
  have hcolF : ∀ x y, colorDec x y = false ↔ ¬ IsRedPair x y := by
    intro x y; unfold colorDec; simp
  have hinj : Function.Injective (act f hf) := by
    intro x y hxy
    calc x = act (mInv f) hfi (act f hf x) := (act_inv_act f hf x).symm
      _ = act (mInv f) hfi (act f hf y) := by rw [hxy]
      _ = y := act_inv_act f hf y
  have hsplit := card_eq_of_bij_split U R B (act f hf) hinj
    (by
      intro w
      simp only [R, B, Finset.mem_filter, Finset.mem_univ, true_and, hcolT, hcolF]
      constructor
      · rintro ⟨huw, hnb⟩
        let v := act (mInv f) hfi w
        have hv_eq : act f hf v = w := act_act_inv f hf w
        have huv : Adj u v := by
          have h1 : Adj (act f hf u) (act f hf v) := by rw [act_flipMat_self, hv_eq]; exact huw
          exact (adj_act_iff f hf u v).mp h1
        refine ⟨v, ⟨huv, ?_⟩, hv_eq⟩
        by_contra hnr
        have hfl := (isRedPair_flip_iff huv).mpr hnr
        rw [hv_eq] at hfl
        exact hnb hfl
      · rintro ⟨v, ⟨huv, hred⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← act_flipMat_self u]; exact (adj_act_iff f hf u v).mpr huv
        · intro hred'
          exact ((isRedPair_flip_iff huv).mp hred') hred)
    (by
      intro v h
      simp only [R, B, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [h.1.2] at h; cases h.2.2)
    (by
      intro v
      simp only [U, R, B, Finset.mem_filter, Finset.mem_univ, true_and]
      cases colorDec u v <;> simp)
  have hU : U.card = 64 := deg_all u
  cases col
  · change B.card = 32; omega
  · change R.card = 32; omega

lemma colorDec_symm (u v : V) : colorDec u v = colorDec v u := by
  classical
  simp only [colorDec]
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact ⟨isRedPair_symm, isRedPair_symm⟩)

lemma colorDec_third {u v : V} (huv : Adj u v) : colorDec u (third u v huv) = colorDec u v := by
  classical
  simp only [colorDec]
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have h2 := isRedPair_third (adj_left_third huv) h
      rwa [third_invol huv] at h2
    · exact isRedPair_third huv)

lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

lemma card_le_half_of_inj_compl {α : Type*} [DecidableEq α] (C : Finset α) (p : α → Prop)
    [DecidablePred p] (f : α → α)
    (hmaps : ∀ x ∈ C, p x → f x ∈ C ∧ ¬ p (f x))
    (hinj : ∀ x ∈ C, p x → ∀ y ∈ C, p y → f x = f y → x = y) :
    2 * (C.filter p).card ≤ C.card := by
  have hsub : (C.filter p).image f ⊆ C.filter (fun x => ¬ p x) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_filter.mp hx
    have hfx := hmaps x hx'.1 hx'.2
    exact Finset.mem_filter.mpr hfx
  have hinjon : Set.InjOn f (C.filter p) := by
    intro x hx y hy heq
    have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    exact hinj x hx'.1 hx'.2 y hy'.1 hy'.2 heq
  have hle : (C.filter p).card ≤ (C.filter (fun x => ¬ p x)).card := by
    rw [← Finset.card_image_of_injOn hinjon]
    exact Finset.card_le_card hsub
  have hsum := card_filter_add_not C p
  omega

lemma color_indep_deg_le_gen {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (colFn : α → α → Bool) (col : Bool)
    (I : Finset α) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y) (u : α)
    (hdeg : (Finset.univ.filter (fun v : α => R u v ∧ colFn u v = col)).card = 32)
    (pairFn : α → α)
    (hmaps : ∀ v : α, R u v → colFn u v = col →
      R u (pairFn v) ∧ colFn u (pairFn v) = col ∧ R v (pairFn v))
    (hinvol : ∀ v : α, R u v → pairFn (pairFn v) = v) :
    (Finset.univ.filter (fun v : α => R u v ∧ colFn u v = col ∧ v ∈ I)).card ≤ 16 := by
  let C := Finset.univ.filter (fun v : α => R u v ∧ colFn u v = col)
  have hA_eq : C.filter (fun v => v ∈ I) =
      Finset.univ.filter (fun v : α => R u v ∧ colFn u v = col ∧ v ∈ I) := by
    ext v; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  rw [← hA_eq]
  have h2 := card_le_half_of_inj_compl C (fun v => v ∈ I) pairFn
    (by
      intro v hv hvI
      have hv' := (Finset.mem_filter.mp hv).2
      have hm := hmaps v hv'.1 hv'.2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1, hm.2.1⟩,
        fun hmem => hI v hvI (pairFn v) hmem hm.2.2⟩)
    (by
      intro v₁ hv₁ _ v₂ hv₂ _ heq
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      calc v₁ = pairFn (pairFn v₁) := (hinvol v₁ h1.1).symm
        _ = pairFn (pairFn v₂) := congrArg pairFn heq
        _ = v₂ := hinvol v₂ h2.1)
  have hC : C.card = 32 := hdeg
  omega

lemma color_indep_deg_le (col : Bool) (I : Finset V)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) (u : V) :
    (Finset.univ.filter (fun v : V => Adj u v ∧ colorDec u v = col ∧ v ∈ I)).card ≤ 16 := by
  refine color_indep_deg_le_gen Adj colorDec col I hI u (deg_color_all u col)
    (fun v => if h : Adj u v then third u v h else v) ?_ ?_
  · intro v huv hcol
    simp only [huv, ↓reduceDIte]
    exact ⟨adj_left_third huv, by rw [colorDec_third huv]; exact hcol, adj_right_third huv⟩
  · intro v huv
    simp only [huv, adj_left_third huv, ↓reduceDIte]
    exact third_invol huv

def ZPred (u : V) (z : F × F × F) : Prop :=
  mTr (mMul (mat u) ⟨z.1, z.2.1, z.2.2, -z.1⟩) = 0

instance (u : V) : DecidablePred (ZPred u) := fun z => by unfold ZPred; infer_instance

lemma card_ZPred_eq (u : V) : (Finset.univ.filter (ZPred u)).card = 127 * 127 := by
  obtain ⟨g, hg, hgu⟩ := conj_to_u0 u
  have hgi : mDet (mInv g) ≠ 0 := by rw [mDet_inv hg]; exact f_inv_ne_zero hg
  let toM : F × F × F → Mat2 := fun z => ⟨z.1, z.2.1, z.2.2, -z.1⟩
  let ofM : Mat2 → F × F × F := fun M => (M.a, M.b, M.c)
  let phi : F × F × F → F × F × F := fun z => ofM (mConj g (toM z))
  let psi : F × F × F → F × F × F := fun z => ofM (mConj (mInv g) (toM z))
  have hto_of : ∀ M : Mat2, mTr M = 0 → toM (ofM M) = M := by
    intro M htr
    have hd : M.d = -M.a := eq_neg_of_add_eq_zero_right htr
    apply Mat2.ext <;> simp [toM, ofM, hd]
  have htr_toM : ∀ z, mTr (toM z) = 0 := fun z => by simp [toM, mTr]
  have hpsi_phi : ∀ z, psi (phi z) = z := by
    intro z
    simp only [psi, phi]
    rw [hto_of _ (by rw [mTr_conj hg, htr_toM]), mConj_inv_cancel hg]
  have hphi_psi : ∀ z, phi (psi z) = z := by
    intro z
    simp only [psi, phi]
    rw [hto_of _ (by rw [mTr_conj hgi, htr_toM]), mConj_cancel_inv hg]
  have hpred : ∀ z, ZPred u (phi z) ↔ ZPred u0 z := by
    intro z
    unfold ZPred
    change mTr (mMul (mat u) (toM (phi z))) = 0 ↔ mTr (mMul X0 (toM z)) = 0
    simp only [phi]
    rw [hto_of _ (by rw [mTr_conj hg, htr_toM]), ← hgu, ← mConj_mul_mat hg, mTr_conj hg]
  have himg : (Finset.univ.filter (ZPred u0)).image phi = Finset.univ.filter (ZPred u) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hpred z).mpr hz
    · intro hw; refine ⟨psi w, (hpred (psi w)).mp (by rwa [hphi_psi]), hphi_psi w⟩
  rw [← himg, Finset.card_image_of_injective _ (Function.LeftInverse.injective hpsi_phi)]
  have h0 : Finset.univ.filter (ZPred u0) =
      (Finset.univ : Finset (F × F)).image (fun p => (p.1, p.2, p.2)) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ZPred]
    change mTr (mMul X0 ⟨a, b, c, -a⟩) = 0 ↔ _
    rw [X0_eq]
    simp only [mTr, mMul, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨(a, b), rfl, rfl, ?_⟩
      linear_combination -h
    · rintro ⟨⟨a', b'⟩, rfl, rfl, rfl⟩
      ring
  rw [h0, Finset.card_image_of_injective]
  · simp [Fintype.card_prod, ZMod.card]
  · intro p₁ p₂ h
    dsimp only at h
    exact Prod.ext (congrArg (Prod.fst : F × F × F → F) h) (congrArg (fun x : F × F × F => x.2.1) h)

lemma card_ZPred_inter {u v : V} (huv : u ≠ v) :
    (Finset.univ.filter (fun z => ZPred u z ∧ ZPred v z)).card = 127 := by
  obtain ⟨g, hg, hgu⟩ := conj_to_u0 u
  have hgi : mDet (mInv g) ≠ 0 := by rw [mDet_inv hg]; exact f_inv_ne_zero hg
  let v' := act (mInv g) hgi v
  have huv' : u0 ≠ v' := by
    intro heq
    apply huv
    have hu' : act (mInv g) hgi u = u0 := by
      apply mat_inj_pm
      rcases mat_act (mInv g) hgi u with h | h
      · left; rw [h, ← hgu, mConj_inv_cancel hg]; rfl
      · right; rw [h, ← hgu, mConj_inv_cancel hg]; rfl
    calc u = act g hg (act (mInv g) hgi u) := (act_act_inv g hg u).symm
      _ = act g hg u0 := by rw [hu']
      _ = act g hg v' := by rw [heq]
      _ = v := act_act_inv g hg v
  let toM : F × F × F → Mat2 := fun z => ⟨z.1, z.2.1, z.2.2, -z.1⟩
  let ofM : Mat2 → F × F × F := fun M => (M.a, M.b, M.c)
  let phi : F × F × F → F × F × F := fun z => ofM (mConj g (toM z))
  let psi : F × F × F → F × F × F := fun z => ofM (mConj (mInv g) (toM z))
  have hto_of : ∀ M : Mat2, mTr M = 0 → toM (ofM M) = M := by
    intro M htr
    have hd : M.d = -M.a := eq_neg_of_add_eq_zero_right htr
    apply Mat2.ext <;> simp [toM, ofM, hd]
  have htr_toM : ∀ z, mTr (toM z) = 0 := fun z => by simp [toM, mTr]
  have hpsi_phi : ∀ z, psi (phi z) = z := by
    intro z; simp only [psi, phi]
    rw [hto_of _ (by rw [mTr_conj hg, htr_toM]), mConj_inv_cancel hg]
  have hphi_psi : ∀ z, phi (psi z) = z := by
    intro z; simp only [psi, phi]
    rw [hto_of _ (by rw [mTr_conj hgi, htr_toM]), mConj_cancel_inv hg]
  have hpredU : ∀ z, ZPred u (phi z) ↔ ZPred u0 z := by
    intro z; unfold ZPred
    change mTr (mMul (mat u) (toM (phi z))) = 0 ↔ mTr (mMul X0 (toM z)) = 0
    simp only [phi]
    rw [hto_of _ (by rw [mTr_conj hg, htr_toM]), ← hgu, ← mConj_mul_mat hg, mTr_conj hg]
  have hpredV : ∀ z, ZPred v (phi z) ↔ ZPred v' z := by
    intro z; unfold ZPred
    change mTr (mMul (mat v) (toM (phi z))) = 0 ↔ mTr (mMul (mat v') (toM z)) = 0
    simp only [phi]
    rw [hto_of _ (by rw [mTr_conj hg, htr_toM])]
    have hv_rel : mat v = mConj g (mat v') ∨ mat v = mNeg (mConj g (mat v')) := by
      rcases mat_act (mInv g) hgi v with h | h
      · left; rw [h, mConj_cancel_inv hg]
      · right; rw [h, mConj_neg, mConj_cancel_inv hg]
        apply Mat2.ext <;> simp [mNeg]
    rcases hv_rel with h | h
    · rw [h, ← mConj_mul_mat hg, mTr_conj hg]
    · rw [h]
      have : mTr (mMul (mNeg (mConj g (mat v'))) (mConj g (toM z))) =
          -mTr (mMul (mConj g (mat v')) (mConj g (toM z))) := by simp [mTr, mMul, mNeg]; ring
      rw [this, neg_eq_zero, ← mConj_mul_mat hg, mTr_conj hg]
  have himg : (Finset.univ.filter (fun z => ZPred u0 z ∧ ZPred v' z)).image phi =
      Finset.univ.filter (fun z => ZPred u z ∧ ZPred v z) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨(hpredU z).mpr hz1, (hpredV z).mpr hz2⟩
    · rintro ⟨hw1, hw2⟩
      refine ⟨psi w, ⟨(hpredU _).mp (by rwa [hphi_psi]), (hpredV _).mp (by rwa [hphi_psi])⟩, hphi_psi w⟩
  rw [← himg, Finset.card_image_of_injective _ (Function.LeftInverse.injective hpsi_phi)]
  let A := 2 * (mat v').a
  let B := (mat v').b + (mat v').c
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have ha0 : (mat v').a = 0 := (f_mul_eq_zero.mp hboth.1).resolve_left two_ne_zero
    have hbc0 : (mat v').c = -(mat v').b := eq_neg_of_add_eq_zero_right hboth.2
    have hdv : (mat v').d = 0 := by have := mat_tr v'; simp [mTr, ha0] at this; exact this
    have hbsq : (mat v').b * (mat v').b = 1 := by
      have hdet := mat_det v'; simp only [mDet, ha0, hdv, hbc0] at hdet; linear_combination hdet
    have hb1 : (mat v').b = 1 ∨ (mat v').b = -1 := by
      have : ((mat v').b - 1) * ((mat v').b + 1) = 0 := by linear_combination hbsq
      rcases f_mul_eq_zero.mp this with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    apply huv'
    apply mat_inj_pm
    rcases hb1 with hb1 | hb1
    · left; change X0 = mat v'; rw [X0_eq]; apply Mat2.ext <;> simp [ha0, hdv, hbc0, hb1]
    · right; change X0 = mNeg (mat v'); rw [X0_eq]; apply Mat2.ext <;> simp [mNeg, ha0, hdv, hbc0, hb1]
  have hchar : ∀ z : F × F × F, (ZPred u0 z ∧ ZPred v' z) ↔ z.2.2 = z.2.1 ∧ A * z.1 + B * z.2.1 = 0 := by
    intro ⟨a, b, c⟩
    have hdv : (mat v').d = -(mat v').a := eq_neg_of_add_eq_zero_right (mat_tr v')
    constructor
    · rintro ⟨h1, h2⟩
      have hcb : c = b := by
        unfold ZPred at h1
        change mTr (mMul X0 ⟨a, b, c, -a⟩) = 0 at h1
        rw [X0_eq] at h1; simp only [mTr, mMul] at h1; linear_combination h1
      refine ⟨hcb, ?_⟩
      unfold ZPred at h2
      simp only [mTr, mMul, hdv, hcb] at h2
      simp only [A, B]; linear_combination h2
    · rintro ⟨hcb, hlin⟩
      dsimp only at hcb hlin
      refine ⟨?_, ?_⟩
      · unfold ZPred; change mTr (mMul X0 ⟨a, b, c, -a⟩) = 0
        rw [X0_eq]; simp only [mTr, mMul, hcb]; ring
      · unfold ZPred; simp only [mTr, mMul, hdv, hcb]
        simp only [A, B] at hlin; linear_combination hlin
  rcases hAB with hA | hB
  · have hEq : Finset.univ.filter (fun z => ZPred u0 z ∧ ZPred v' z) =
        (Finset.univ : Finset F).image (fun b => (-B * A⁻¹ * b, b, b)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hchar]
      constructor
      · rintro ⟨hcb, hlin⟩
        refine ⟨z.2.1, ?_⟩
        have ha : -B * A⁻¹ * z.2.1 = z.1 := by
          have : A * z.1 = -(B * z.2.1) := eq_neg_of_add_eq_zero_left hlin
          calc -B * A⁻¹ * z.2.1 = -(B * z.2.1) * A⁻¹ := by ring
            _ = (A * z.1) * A⁻¹ := by rw [this]
            _ = z.1 := by rw [mul_comm A z.1, mul_assoc, f_mul_inv hA, mul_one]
        exact Prod.ext ha (Prod.ext rfl hcb.symm)
      · rintro ⟨b, rfl⟩
        refine ⟨rfl, ?_⟩
        calc A * (-B * A⁻¹ * b) + B * b = -(A * A⁻¹) * (B * b) + B * b := by ring
          _ = -1 * (B * b) + B * b := by rw [f_mul_inv hA]
          _ = 0 := by ring
    rw [hEq, Finset.card_image_of_injective]
    · exact ZMod.card 127
    · intro b₁ b₂ h; exact congrArg (fun x => x.2.1) h
  · have hEq : Finset.univ.filter (fun z => ZPred u0 z ∧ ZPred v' z) =
        (Finset.univ : Finset F).image (fun a => (a, -A * B⁻¹ * a, -A * B⁻¹ * a)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hchar]
      constructor
      · rintro ⟨hcb, hlin⟩
        refine ⟨z.1, ?_⟩
        have hb : -A * B⁻¹ * z.1 = z.2.1 := by
          have : B * z.2.1 = -(A * z.1) := eq_neg_of_add_eq_zero_right hlin
          calc -A * B⁻¹ * z.1 = -(A * z.1) * B⁻¹ := by ring
            _ = (B * z.2.1) * B⁻¹ := by rw [this]
            _ = z.2.1 := by rw [mul_comm B z.2.1, mul_assoc, f_mul_inv hB, mul_one]
        exact Prod.ext rfl (Prod.ext hb (hb.trans hcb.symm))
      · rintro ⟨a, rfl⟩
        refine ⟨rfl, ?_⟩
        calc A * a + B * (-A * B⁻¹ * a) = A * a - (B * B⁻¹) * (A * a) := by ring
          _ = A * a - 1 * (A * a) := by rw [f_mul_inv hB]
          _ = 0 := by ring
    rw [hEq, Finset.card_image_of_injective]
    · exact ZMod.card 127
    · intro a₁ a₂ h; exact congrArg Prod.fst h

lemma quad_cs_gen {α : Type*} [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (f : α → ℚ)
    (hnorm_le : ∑ w : α, (∑ u ∈ Finset.univ.filter (fun u => R u w), f u) ^ 2 ≤
      127 * ∑ u : α, f u ^ 2) :
    -12 * ∑ u : α, f u ^ 2 ≤
      ∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u ∧
    ∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u ≤
      12 * ∑ u : α, f u ^ 2 := by
  have hcs : (∑ w : α, f w * ∑ u ∈ Finset.univ.filter (fun u => R u w), f u) ^ 2 ≤
      (∑ w : α, f w ^ 2) * ∑ w : α, (∑ u ∈ Finset.univ.filter (fun u => R u w), f u) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f
      (fun w => ∑ u ∈ Finset.univ.filter (fun u => R u w), f u)
  have hsq_nonneg : 0 ≤ ∑ u : α, f u ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
  have hsq_le : (∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u) ^ 2 ≤
      (12 * ∑ u : α, f u ^ 2) ^ 2 := by
    have hrew : (∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u) =
        ∑ w : α, f w * ∑ u ∈ Finset.univ.filter (fun u => R u w), f u := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
    rw [hrew]
    calc (∑ w : α, f w * ∑ u ∈ Finset.univ.filter (fun u => R u w), f u) ^ 2
        ≤ (∑ w : α, f w ^ 2) * ∑ w : α, (∑ u ∈ Finset.univ.filter (fun u => R u w), f u) ^ 2 := hcs
      _ ≤ (∑ w : α, f w ^ 2) * (127 * ∑ u : α, f u ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_le hsq_nonneg
      _ ≤ (12 * ∑ u : α, f u ^ 2) ^ 2 := by nlinarith
  have habs : |∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u| ≤
      12 * ∑ u : α, f u ^ 2 := by
    have hnonneg : 0 ≤ 12 * ∑ u : α, f u ^ 2 := by linarith
    have := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg hnonneg] at this
  have h := abs_le.mp habs
  constructor <;> linarith

lemma card_ne_zero_gen {K : Type*} [Fintype K] [DecidableEq K] (z : K) :
    Fintype.card {r : K // r ≠ z} = Fintype.card K - 1 := by
  have h1 : Fintype.card {r : K // r ≠ z} = (Finset.univ.erase z).card := by
    rw [Fintype.card_subtype]
    congr 1; ext r; simp
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]

lemma quad_form_bound (f : V → ℚ) (hsum : ∑ u : V, f u = 0) :
    -12 * ∑ u : V, f u ^ 2 ≤
      ∑ w : V, ∑ u ∈ Finset.univ.filter (fun u => Adj u w), f w * f u ∧
    ∑ w : V, ∑ u ∈ Finset.univ.filter (fun u => Adj u w), f w * f u ≤
      12 * ∑ u : V, f u ^ 2 := by
  have hZsum : ∑ z : F × F × F, (∑ u ∈ Finset.univ.filter (fun u => ZPred u z), f u) ^ 2 =
      (127 * 126 : ℚ) * ∑ u : V, f u ^ 2 := by
    have hexp : ∀ z : F × F × F,
        (∑ u ∈ Finset.univ.filter (fun u => ZPred u z), f u) ^ 2 =
        ∑ u : V, ∑ v : V, if ZPred u z ∧ ZPred v z then f u * f v else 0 := by
      intro z
      rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : ZPred u z
      · simp only [hu, ↓reduceIte, true_and]
        rw [Finset.sum_filter]
      · simp [hu]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ u : V,
        ∑ z : F × F × F, ∑ v : V, (if ZPred u z ∧ ZPred v z then f u * f v else 0) =
        ∑ v : V, (Finset.univ.filter (fun z => ZPred u z ∧ ZPred v z)).card * (f u * f v) := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hswap]
    have hval : ∀ u v : V,
        ((Finset.univ.filter (fun z => ZPred u z ∧ ZPred v z)).card : ℚ) =
        (if u = v then (127 * 126 : ℚ) else 0) + 127 := by
      intro u v
      by_cases huv : u = v
      · subst huv
        have : Finset.univ.filter (fun z => ZPred u z ∧ ZPred u z) =
            Finset.univ.filter (ZPred u) := by ext z; simp
        rw [this, card_ZPred_eq u]
        simp; norm_num
      · rw [card_ZPred_inter huv]
        simp [huv]
    simp_rw [hval, add_mul, Finset.sum_add_distrib]
    have hdiag : ∑ u : V, ∑ v : V, (if u = v then (127 * 126 : ℚ) else 0) * (f u * f v) =
        (127 * 126 : ℚ) * ∑ u : V, f u ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [sq]
    have hzero : ∑ u : V, ∑ v : V, (127 : ℚ) * (f u * f v) = 0 := by
      calc ∑ u : V, ∑ v : V, (127 : ℚ) * (f u * f v)
          = ∑ u : V, (127 * f u) * ∑ v : V, f v := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
        _ = (∑ u : V, (127 : ℚ) * f u) * ∑ v : V, f v := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [hsum, mul_zero]
    rw [hdiag, hzero, add_zero]
  let embed : {r : F // r ≠ 0} × V → F × F × F := fun p =>
    (p.1.1 * (mat p.2).a, p.1.1 * (mat p.2).b, p.1.1 * (mat p.2).c)
  have hembed_inj : Function.Injective embed := by
    rintro ⟨⟨r₁, hr₁⟩, w₁⟩ ⟨⟨r₂, hr₂⟩, w₂⟩ heq
    have ha : r₁ * (mat w₁).a = r₂ * (mat w₂).a := congrArg (Prod.fst : F × F × F → F) heq
    have hb : r₁ * (mat w₁).b = r₂ * (mat w₂).b := congrArg (fun x : F × F × F => x.2.1) heq
    have hc : r₁ * (mat w₁).c = r₂ * (mat w₂).c := congrArg (fun x : F × F × F => x.2.2) heq
    have hdet1 := mat_det w₁
    have hdet2 := mat_det w₂
    have hd1 : (mat w₁).d = -(mat w₁).a := eq_neg_of_add_eq_zero_right (mat_tr w₁)
    have hd2 : (mat w₂).d = -(mat w₂).a := eq_neg_of_add_eq_zero_right (mat_tr w₂)
    have hrsq : r₁ * r₁ = r₂ * r₂ := by
      have h1 : r₁ * r₁ * mDet (mat w₁) = -(r₁ * (mat w₁).a) * (r₁ * (mat w₁).a) -
          (r₁ * (mat w₁).b) * (r₁ * (mat w₁).c) := by simp [mDet, hd1]; ring
      have h2 : r₂ * r₂ * mDet (mat w₂) = -(r₂ * (mat w₂).a) * (r₂ * (mat w₂).a) -
          (r₂ * (mat w₂).b) * (r₂ * (mat w₂).c) := by simp [mDet, hd2]; ring
      rw [hdet1, mul_one] at h1
      rw [hdet2, mul_one] at h2
      rw [h1, h2, ha, hb, hc]
    have hreq : r₁ = r₂ ∨ r₁ = -r₂ := by
      have : (r₁ - r₂) * (r₁ + r₂) = 0 := by linear_combination hrsq
      rcases f_mul_eq_zero.mp this with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    rcases hreq with rfl | rfl
    · have hw : w₁ = w₂ := by
        apply mat_inj_pm; left
        apply Mat2.ext
        · exact f_mul_left_cancel hr₁ ha
        · exact f_mul_left_cancel hr₁ hb
        · exact f_mul_left_cancel hr₁ hc
        · rw [hd1, hd2, f_mul_left_cancel hr₁ ha]
      exact Prod.ext rfl hw
    · have hbn : (mat w₁).b = -(mat w₂).b := by
        have : (-r₂) * (mat w₁).b = (-r₂) * (-(mat w₂).b) := by linear_combination hb
        exact f_mul_left_cancel hr₁ this
      exact (bVal_ne_neg w₁.2 w₂.2 hbn).elim
  have hZpred_embed : ∀ (r : {r : F // r ≠ 0}) (w u : V), ZPred u (embed (r, w)) ↔ Adj u w := by
    intro ⟨r, hr⟩ w u
    unfold ZPred Adj
    have hdu : (mat u).d = -(mat u).a := eq_neg_of_add_eq_zero_right (mat_tr u)
    have hdw : (mat w).d = -(mat w).a := eq_neg_of_add_eq_zero_right (mat_tr w)
    have hfact : mTr (mMul (mat u) ⟨r * (mat w).a, r * (mat w).b, r * (mat w).c, -(r * (mat w).a)⟩) =
        r * mTr (mMul (mat u) (mat w)) := by
      simp [mTr, mMul, hdu, hdw]; ring
    rw [show embed (⟨r, hr⟩, w) = (r * (mat w).a, r * (mat w).b, r * (mat w).c) from rfl, hfact]
    exact ⟨fun h => (f_mul_eq_zero.mp h).resolve_left hr, fun h => by rw [h, mul_zero]⟩
  have hle_sub : ∑ p : {r : F // r ≠ 0} × V,
      (∑ u ∈ Finset.univ.filter (fun u => ZPred u (embed p)), f u) ^ 2 ≤
      ∑ z : F × F × F, (∑ u ∈ Finset.univ.filter (fun u => ZPred u z), f u) ^ 2 := by
    rw [← Finset.sum_image (f := fun z => (∑ u ∈ Finset.univ.filter (fun u => ZPred u z), f u) ^ 2)
      (by intro x _ y _ h; exact hembed_inj h)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun z => sq_nonneg _)
  have hcard_r : (Fintype.card {r : F // r ≠ 0} : ℚ) = 126 := by
    have h1 := card_ne_zero_gen (0 : F)
    rw [ZMod.card] at h1
    rw [h1]
    norm_num
  have hsub_eq : ∑ p : {r : F // r ≠ 0} × V,
      (∑ u ∈ Finset.univ.filter (fun u => ZPred u (embed p)), f u) ^ 2 =
      126 * ∑ w : V, (∑ u ∈ Finset.univ.filter (fun u => Adj u w), f u) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ (r : {r : F // r ≠ 0}) (w : V),
        Finset.univ.filter (fun u => ZPred u (embed (r, w))) =
        Finset.univ.filter (fun u => Adj u w) := by
      intro r w; ext u; simp [hZpred_embed]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_r]
  have hnorm_le : ∑ w : V, (∑ u ∈ Finset.univ.filter (fun u => Adj u w), f u) ^ 2 ≤
      127 * ∑ u : V, f u ^ 2 := by
    rw [hsub_eq, hZsum] at hle_sub
    linarith
  exact quad_cs_gen Adj f hnorm_le

lemma card_V : Fintype.card V = 8001 := by
  simp [V, Fintype.card_prod, ZMod.card]

lemma hoffman_bound_gen {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R]
    (hcard : Fintype.card α = 8001)
    (hsym : ∀ x y, R x y → R y x)
    (hdeg : ∀ x, (Finset.univ.filter (fun y => R x y)).card = 64)
    (hquad_lb : ∀ f : α → ℚ, ∑ u : α, f u = 0 →
      -12 * ∑ u : α, f u ^ 2 ≤ ∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u)
    (I : Finset α) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y) :
    19 * (I.card : ℚ) ≤ 3 * (8001 : ℚ) := by
  let N : ℚ := 8001
  let b : ℚ := I.card
  let f : α → ℚ := fun u => if u ∈ I then N - b else -b
  have hsum : ∑ u : α, f u = 0 := by
    have h1 : ∑ u : α, f u = ∑ u : α, ((if u ∈ I then N else 0) - b) := by
      refine Finset.sum_congr rfl fun u _ => by simp only [f]; split_ifs <;> ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, nsmul_eq_mul]
    simp [N, b]; ring
  have hsq : ∑ u : α, f u ^ 2 = b * (N - b) * N := by
    have h1 : ∑ u : α, f u ^ 2 = ∑ u : α, ((if u ∈ I then N ^ 2 - 2 * N * b else 0) + b ^ 2) := by
      refine Finset.sum_congr rfl fun u _ => by simp only [f]; split_ifs <;> ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, nsmul_eq_mul]
    simp [N, b]; ring
  have hquad : ∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u = -64 * N * b ^ 2 := by
    have hsplit : ∀ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u =
        (if w ∈ I then N else 0) * (∑ u ∈ Finset.univ.filter (fun u => R u w), if u ∈ I then N else 0)
        - b * (∑ u ∈ Finset.univ.filter (fun u => R u w), if u ∈ I then N else 0)
        - (if w ∈ I then N else 0) * (64 * b)
        + 64 * b ^ 2 := by
      intro w
      have hdegw : ((Finset.univ.filter (fun u : α => R u w)).card : ℚ) = 64 := by
        have : Finset.univ.filter (fun u : α => R u w) =
            Finset.univ.filter (fun u : α => R w u) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hsym u w, hsym w u⟩
        rw [this, hdeg w]; norm_num
      have h1 : ∀ u, f w * f u =
          (if w ∈ I then N else 0) * (if u ∈ I then N else 0)
          - b * (if u ∈ I then N else 0)
          - (if w ∈ I then N else 0) * b + b ^ 2 := by
        intro u; simp only [f]; split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
               ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hdegw]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h0 : ∑ w : α, (if w ∈ I then N else 0) *
        (∑ u ∈ Finset.univ.filter (fun u => R u w), if u ∈ I then N else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w ∈ I
      · simp only [hw, ↓reduceIte]
        have : ∑ u ∈ Finset.univ.filter (fun u => R u w), (if u ∈ I then N else 0) = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hni : u ∉ I := fun hui => hI u hui w hw hu
          simp [hni]
        rw [this, mul_zero]
      · simp [hw]
    have hdouble : ∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), (if u ∈ I then N else 0) =
        64 * N * b := by
      have : ∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), (if u ∈ I then N else 0) =
          ∑ w : α, ∑ u : α, if R u w then (if u ∈ I then N else 0) else 0 := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_filter _ _
      rw [this, Finset.sum_comm]
      have hinner : ∀ u : α,
          ∑ w : α, (if R u w then (if u ∈ I then N else 0) else 0) =
          if u ∈ I then 64 * N else 0 := by
        intro u
        by_cases hu : u ∈ I
        · simp only [hu, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, hdeg u, nsmul_eq_mul]
          norm_num
        · simp [hu]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      simp [b]; ring
    have hterm2 : ∑ w : α, b * ∑ u ∈ Finset.univ.filter (fun u => R u w), (if u ∈ I then N else 0) =
        64 * N * b ^ 2 := by
      rw [← Finset.mul_sum, hdouble]; ring
    have hterm3 : ∑ w : α, (if w ∈ I then N else 0) * (64 * b) = 64 * N * b ^ 2 := by
      rw [← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      simp [b]; ring
    have hterm4 : ∑ _w : α, (64 * b ^ 2 : ℚ) = 64 * N * b ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      simp [N]; ring
    rw [h0, hterm2, hterm3, hterm4]
    ring
  have hlb := hquad_lb f hsum
  rw [hsq, hquad] at hlb
  have hNpos : (0 : ℚ) < N := by norm_num [N]
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  by_cases hbz : b = 0
  · simp [b] at hbz; simp [hbz]
  · have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    nlinarith

lemma hoffman_bound (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) :
    19 * (I.card : ℚ) ≤ 3 * (8001 : ℚ) :=
  hoffman_bound_gen Adj card_V (fun _ _ h => adj_symm h) deg_all
    (fun f hf => (quad_form_bound f hf).1) I hI

lemma internal_edges_bound_gen {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R]
    (hcard : Fintype.card α = 8001)
    (hsym : ∀ x y, R x y → R y x)
    (hdeg : ∀ x, (Finset.univ.filter (fun y => R x y)).card = 64)
    (hquad_ub : ∀ f : α → ℚ, ∑ u : α, f u = 0 →
      ∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u ≤ 12 * ∑ u : α, f u ^ 2)
    (S : Finset α) :
    ((∑ w ∈ S, (S.filter (fun u => R u w)).card : ℕ) : ℚ) * (8001 : ℚ) ≤
      52 * (S.card : ℚ) ^ 2 + 12 * (8001 : ℚ) * (S.card : ℚ) := by
  let N : ℚ := 8001
  let s : ℚ := S.card
  let f : α → ℚ := fun u => if u ∈ S then N - s else -s
  have hsum : ∑ u : α, f u = 0 := by
    have h1 : ∑ u : α, f u = ∑ u : α, ((if u ∈ S then N else 0) - s) := by
      refine Finset.sum_congr rfl fun u _ => by simp only [f]; split_ifs <;> ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, nsmul_eq_mul]
    simp [N, s]; ring
  have hsq : ∑ u : α, f u ^ 2 = s * (N - s) * N := by
    have h1 : ∑ u : α, f u ^ 2 = ∑ u : α, ((if u ∈ S then N ^ 2 - 2 * N * s else 0) + s ^ 2) := by
      refine Finset.sum_congr rfl fun u _ => by simp only [f]; split_ifs <;> ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, nsmul_eq_mul]
    simp [N, s]; ring
  let e2 : ℚ := ((∑ w ∈ S, (S.filter (fun u => R u w)).card : ℕ) : ℚ)
  have hquad : ∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u =
      N ^ 2 * e2 - 64 * N * s ^ 2 := by
    have hsplit : ∀ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), f w * f u =
        (if w ∈ S then N else 0) * (∑ u ∈ Finset.univ.filter (fun u => R u w), if u ∈ S then N else 0)
        - s * (∑ u ∈ Finset.univ.filter (fun u => R u w), if u ∈ S then N else 0)
        - (if w ∈ S then N else 0) * (64 * s)
        + 64 * s ^ 2 := by
      intro w
      have hdegw : ((Finset.univ.filter (fun u : α => R u w)).card : ℚ) = 64 := by
        have : Finset.univ.filter (fun u : α => R u w) =
            Finset.univ.filter (fun u : α => R w u) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hsym u w, hsym w u⟩
        rw [this, hdeg w]; norm_num
      have h1 : ∀ u, f w * f u =
          (if w ∈ S then N else 0) * (if u ∈ S then N else 0)
          - s * (if u ∈ S then N else 0)
          - (if w ∈ S then N else 0) * s + s ^ 2 := by
        intro u; simp only [f]; split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
               ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hdegw]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hterm1 : ∑ w : α, (if w ∈ S then N else 0) *
        (∑ u ∈ Finset.univ.filter (fun u => R u w), if u ∈ S then N else 0) = N ^ 2 * e2 := by
      have h1 : ∀ w : α, (if w ∈ S then N else 0) *
          (∑ u ∈ Finset.univ.filter (fun u => R u w), if u ∈ S then N else 0) =
          if w ∈ S then N ^ 2 * ((S.filter (fun u => R u w)).card : ℚ) else 0 := by
        intro w
        by_cases hw : w ∈ S
        · simp only [hw, ↓reduceIte]
          have hfS : (Finset.univ.filter (fun u => R u w)) ∩ S = S.filter (fun u => R u w) := by
            ext u; simp [and_comm]
          rw [Finset.sum_ite_mem, hfS, Finset.sum_const, nsmul_eq_mul]
          ring
        · simp [hw]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      simp [e2, Nat.cast_sum]
    have hdouble : ∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), (if u ∈ S then N else 0) =
        64 * N * s := by
      have : ∑ w : α, ∑ u ∈ Finset.univ.filter (fun u => R u w), (if u ∈ S then N else 0) =
          ∑ w : α, ∑ u : α, if R u w then (if u ∈ S then N else 0) else 0 := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_filter _ _
      rw [this, Finset.sum_comm]
      have hinner : ∀ u : α,
          ∑ w : α, (if R u w then (if u ∈ S then N else 0) else 0) =
          if u ∈ S then 64 * N else 0 := by
        intro u
        by_cases hu : u ∈ S
        · simp only [hu, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, hdeg u, nsmul_eq_mul]
          norm_num
        · simp [hu]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      simp [s]; ring
    have hterm2 : ∑ w : α, s * ∑ u ∈ Finset.univ.filter (fun u => R u w), (if u ∈ S then N else 0) =
        64 * N * s ^ 2 := by
      rw [← Finset.mul_sum, hdouble]; ring
    have hterm3 : ∑ w : α, (if w ∈ S then N else 0) * (64 * s) = 64 * N * s ^ 2 := by
      rw [← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      simp [s]; ring
    have hterm4 : ∑ _w : α, (64 * s ^ 2 : ℚ) = 64 * N * s ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      simp [N]; ring
    rw [hterm1, hterm2, hterm3, hterm4]
    ring
  have hub := hquad_ub f hsum
  rw [hsq, hquad] at hub
  have hNpos : (0 : ℚ) < N := by norm_num [N]
  nlinarith

lemma internal_edges_bound (S : Finset V) :
    ((∑ w ∈ S, (S.filter (fun u => Adj u w)).card : ℕ) : ℚ) * (8001 : ℚ) ≤
      52 * (S.card : ℚ) ^ 2 + 12 * (8001 : ℚ) * (S.card : ℚ) :=
  internal_edges_bound_gen Adj card_V (fun _ _ h => adj_symm h) deg_all
    (fun f hf => (quad_form_bound f hf).2) S

def edgeFinsetGen {α : Type*} [Fintype α] [LinearOrder α]
    (R : α → α → Prop) [DecidableRel R] : Finset (α × α) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ R p.1 p.2)

def colorEdgesGen {α : Type*} [Fintype α] [LinearOrder α]
    (R : α → α → Prop) [DecidableRel R] (C : α → α → Bool) (col : Bool) : Finset (α × α) :=
  (edgeFinsetGen R).filter (fun e => C e.1 e.2 = col)

def cWeightGen {α : Type*} (C : α → α → Bool) (e : α × α) : ℚ :=
  if C e.1 e.2 = true then 1 else -1

lemma transport_deg_col {β α : Type*} [Fintype β] [DecidableEq β] [Fintype α] [DecidableEq α]
    (e : β ≃ α) (R : β → β → Prop) [DecidableRel R] (C : β → β → Bool)
    (hdeg : ∀ (u : β) (col : Bool),
      (Finset.univ.filter (fun v : β => R u v ∧ C u v = col)).card = 32)
    (x : α) (col : Bool) :
    (Finset.univ.filter (fun y : α => R (e.symm x) (e.symm y) ∧ C (e.symm x) (e.symm y) = col)).card = 32 := by
  have himg : (Finset.univ.filter (fun v : β => R (e.symm x) v ∧ C (e.symm x) v = col)).image e =
      Finset.univ.filter (fun y : α => R (e.symm x) (e.symm y) ∧ C (e.symm x) (e.symm y) = col) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩; simpa using hv
    · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  rw [← himg, Finset.card_image_of_injective _ e.injective]
  exact hdeg (e.symm x) col

lemma transport_col_indep {β α : Type*} [Fintype β] [DecidableEq β] [Fintype α] [DecidableEq α]
    (e : β ≃ α) (R : β → β → Prop) [DecidableRel R] (C : β → β → Bool)
    (hind : ∀ (col : Bool) (I : Finset β), (∀ u ∈ I, ∀ v ∈ I, ¬ R u v) → ∀ u : β,
      (Finset.univ.filter (fun v : β => R u v ∧ C u v = col ∧ v ∈ I)).card ≤ 16)
    (col : Bool) (I : Finset α) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R (e.symm x) (e.symm y)) (x : α) :
    (Finset.univ.filter (fun y : α => R (e.symm x) (e.symm y) ∧
      C (e.symm x) (e.symm y) = col ∧ y ∈ I)).card ≤ 16 := by
  let IB : Finset β := I.image e.symm
  have hIB : ∀ u ∈ IB, ∀ v ∈ IB, ¬ R u v := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    exact hI i hi j hj
  have himg : (Finset.univ.filter (fun y : α => R (e.symm x) (e.symm y) ∧
        C (e.symm x) (e.symm y) = col ∧ y ∈ I)).image e.symm =
      Finset.univ.filter (fun v : β => R (e.symm x) v ∧ C (e.symm x) v = col ∧ v ∈ IB) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, IB]
    constructor
    · rintro ⟨y, ⟨hR, hC, hyI⟩, rfl⟩
      exact ⟨hR, hC, ⟨y, hyI, rfl⟩⟩
    · rintro ⟨hR, hC, ⟨y, hyI, rfl⟩⟩
      exact ⟨y, ⟨hR, hC, hyI⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ e.symm.injective, himg]
  exact hind col IB hIB (e.symm x)

lemma transport_hoffman {β α : Type*} [Fintype β] [DecidableEq β] [Fintype α] [DecidableEq α]
    (e : β ≃ α) (R : β → β → Prop)
    (hhoff : ∀ (I : Finset β), (∀ u ∈ I, ∀ v ∈ I, ¬ R u v) → 19 * (I.card : ℚ) ≤ 3 * (8001 : ℚ))
    (I : Finset α) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R (e.symm x) (e.symm y)) :
    19 * (I.card : ℚ) ≤ 3 * (8001 : ℚ) := by
  let IB : Finset β := I.image e.symm
  have hIB : ∀ u ∈ IB, ∀ v ∈ IB, ¬ R u v := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    exact hI i hi j hj
  have hcard : IB.card = I.card := Finset.card_image_of_injective _ e.symm.injective
  rw [← hcard]
  exact hhoff IB hIB

lemma transport_internal {β α : Type*} [Fintype β] [DecidableEq β] [Fintype α] [DecidableEq α]
    (e : β ≃ α) (R : β → β → Prop) [DecidableRel R]
    (hint : ∀ (S : Finset β),
      ((∑ w ∈ S, (S.filter (fun u => R u w)).card : ℕ) : ℚ) * (8001 : ℚ) ≤
        52 * (S.card : ℚ) ^ 2 + 12 * (8001 : ℚ) * (S.card : ℚ))
    (S : Finset α) :
    ((∑ w ∈ S, (S.filter (fun u => R (e.symm u) (e.symm w))).card : ℕ) : ℚ) * (8001 : ℚ) ≤
      52 * (S.card : ℚ) ^ 2 + 12 * (8001 : ℚ) * (S.card : ℚ) := by
  let SB : Finset β := S.image e.symm
  have hcard : SB.card = S.card := Finset.card_image_of_injective _ e.symm.injective
  have hsum : ∑ w ∈ SB, (SB.filter (fun u => R u w)).card =
      ∑ w ∈ S, (S.filter (fun u => R (e.symm u) (e.symm w))).card := by
    rw [Finset.sum_image (by intro x _ y _ h; exact e.symm.injective h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have himg : (S.filter (fun u => R (e.symm u) (e.symm w))).image e.symm =
        SB.filter (fun u => R u (e.symm w)) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, SB]
      constructor
      · rintro ⟨i, ⟨hi, hR⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hR⟩
      · rintro ⟨⟨i, hi, rfl⟩, hR⟩; exact ⟨i, ⟨hi, hR⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ e.symm.injective]
  have h := hint SB
  rwa [hcard, hsum] at h

lemma sum_deg_color_edges_gen {α : Type*} [Fintype α] [LinearOrder α]
    (R : α → α → Prop) [DecidableRel R] (C : α → α → Bool)
    (hR_irrefl : ∀ x, ¬ R x x) (hR_symm : ∀ x y, R x y → R y x)
    (hC_symm : ∀ x y, C x y = C y x)
    (hdeg_col : ∀ (x : α) (col : Bool),
      (Finset.univ.filter (fun y : α => R x y ∧ C x y = col)).card = 32)
    (col : Bool) (S : Finset α) :
    2 * ((colorEdgesGen R C col).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card +
    ((colorEdgesGen R C col).filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card =
    32 * S.card := by
  have hdegS : ∑ x ∈ S, (Finset.univ.filter (fun y : α => R x y ∧ C x y = col)).card =
      32 * S.card := by
    simp_rw [hdeg_col, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hdegS]
  let P := (S ×ˢ (Finset.univ : Finset α)).filter (fun p : α × α => R p.1 p.2 ∧ C p.1 p.2 = col)
  have hP_card : P.card =
      ∑ x ∈ S, (Finset.univ.filter (fun y : α => R x y ∧ C x y = col)).card := by
    have hprod : ∀ x ∈ S, (Finset.univ.filter (fun y : α => R x y ∧ C x y = col)).card =
        ∑ y : α, if R x y ∧ C x y = col then 1 else 0 := by
      intro x _; simp [Finset.sum_boole]
    have hP2 : P.card = ∑ p ∈ S ×ˢ (Finset.univ : Finset α),
        if R p.1 p.2 ∧ C p.1 p.2 = col then 1 else 0 := by
      simp [P, Finset.sum_boole]
    rw [hP2, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => (hprod x hx).symm
  rw [← hP_card]
  let P_lt := P.filter (fun p => p.1 < p.2)
  let P_gt := P.filter (fun p => p.2 < p.1)
  have hP_part : P = P_lt ∪ P_gt := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, P_lt, P_gt, P, Finset.mem_filter, Finset.mem_product,
               Finset.mem_univ, and_true]
    constructor
    · rintro ⟨ha, hadj, hcol⟩
      have hne : a ≠ b := fun h => hR_irrefl _ (h ▸ hadj)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨⟨ha, hadj, hcol⟩, hlt⟩
      · right; exact ⟨⟨ha, hadj, hcol⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hP_disj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hP_lt_eq : P_lt = (colorEdgesGen R C col).filter (fun e => e.1 ∈ S) := by
    ext ⟨a, b⟩
    simp only [P_lt, P, colorEdgesGen, edgeFinsetGen, Finset.mem_filter, Finset.mem_product,
               Finset.mem_univ, true_and, and_true]
    tauto
  have hP_gt_img : P_gt.image Prod.swap = (colorEdgesGen R C col).filter (fun e => e.2 ∈ S) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, P_gt, P, colorEdgesGen, edgeFinsetGen, Finset.mem_filter,
               Finset.mem_product, Finset.mem_univ, true_and, and_true, Prod.exists,
               Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨⟨hx, hadj, hcol⟩, hlt⟩, rfl, rfl⟩
      exact ⟨⟨⟨hlt, hR_symm _ _ hadj⟩, by rw [hC_symm]; exact hcol⟩, hx⟩
    · rintro ⟨⟨⟨hlt, hadj⟩, hcol⟩, hb⟩
      exact ⟨b, a, ⟨⟨hb, hR_symm _ _ hadj, by rw [hC_symm]; exact hcol⟩, hlt⟩, rfl, rfl⟩
  have h1 : P.card = ((colorEdgesGen R C col).filter (fun e => e.1 ∈ S)).card +
      ((colorEdgesGen R C col).filter (fun e => e.2 ∈ S)).card := by
    rw [hP_part, Finset.card_union_of_disjoint hP_disj, hP_lt_eq, ← hP_gt_img,
        Finset.card_image_of_injective _ Prod.swap_injective]
  rw [h1]
  let E11 := (colorEdgesGen R C col).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)
  let E10 := (colorEdgesGen R C col).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S)
  let E01 := (colorEdgesGen R C col).filter (fun e => e.1 ∉ S ∧ e.2 ∈ S)
  have hE1 : (colorEdgesGen R C col).filter (fun e => e.1 ∈ S) = E11 ∪ E10 := by
    ext e; simp only [Finset.mem_union, E11, E10, Finset.mem_filter]; tauto
  have hE2 : (colorEdgesGen R C col).filter (fun e => e.2 ∈ S) = E11 ∪ E01 := by
    ext e; simp only [Finset.mem_union, E11, E01, Finset.mem_filter]; tauto
  have hEc : (colorEdgesGen R C col).filter
      (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)) = E10 ∪ E01 := by
    ext e; simp only [Finset.mem_union, E10, E01, Finset.mem_filter]; tauto
  have hd1 : Disjoint E11 E10 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [E11, E10, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
  have hd2 : Disjoint E11 E01 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [E11, E01, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
  have hdc : Disjoint E10 E01 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [E10, E01, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
  rw [hE1, hE2, hEc, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hdc]
  change 2 * E11.card + (E10.card + E01.card) = (E11.card + E10.card) + (E11.card + E01.card)
  omega

lemma card_colorEdges_eq_gen {α : Type*} [Fintype α] [LinearOrder α]
    (R : α → α → Prop) [DecidableRel R] (C : α → α → Bool)
    (hR_irrefl : ∀ x, ¬ R x x) (hR_symm : ∀ x y, R x y → R y x)
    (hC_symm : ∀ x y, C x y = C y x)
    (hdeg_col : ∀ (x : α) (col : Bool),
      (Finset.univ.filter (fun y : α => R x y ∧ C x y = col)).card = 32) :
    (colorEdgesGen R C true).card = (colorEdgesGen R C false).card := by
  have hT := sum_deg_color_edges_gen R C hR_irrefl hR_symm hC_symm hdeg_col true Finset.univ
  have hF := sum_deg_color_edges_gen R C hR_irrefl hR_symm hC_symm hdeg_col false Finset.univ
  have h1 : ∀ col, (colorEdgesGen R C col).filter
      (fun e => e.1 ∈ (Finset.univ : Finset α) ∧ e.2 ∈ (Finset.univ : Finset α)) =
      colorEdgesGen R C col := fun col => by ext e; simp
  have h2 : ∀ col, (colorEdgesGen R C col).filter
      (fun e => (e.1 ∈ (Finset.univ : Finset α) ∧ e.2 ∉ (Finset.univ : Finset α)) ∨
        (e.1 ∉ (Finset.univ : Finset α) ∧ e.2 ∈ (Finset.univ : Finset α))) = ∅ :=
    fun col => by ext e; simp
  rw [h1, h2, Finset.card_empty, add_zero] at hT hF
  omega

lemma cut_ineq_small_gen {α : Type*} [Fintype α] [LinearOrder α]
    (R : α → α → Prop) [DecidableRel R] (C : α → α → Bool)
    (hcard : Fintype.card α = 8001)
    (hR_irrefl : ∀ x, ¬ R x x) (hR_symm : ∀ x y, R x y → R y x)
    (hC_symm : ∀ x y, C x y = C y x)
    (hdeg_col : ∀ (x : α) (col : Bool),
      (Finset.univ.filter (fun y : α => R x y ∧ C x y = col)).card = 32)
    (hcol_indep : ∀ (col : Bool) (I : Finset α), (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) → ∀ x : α,
      (Finset.univ.filter (fun y : α => R x y ∧ C x y = col ∧ y ∈ I)).card ≤ 16)
    (hhoffman : ∀ (I : Finset α), (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) →
      19 * (I.card : ℚ) ≤ 3 * (8001 : ℚ))
    (hinternal : ∀ (S : Finset α),
      ((∑ w ∈ S, (S.filter (fun u => R u w)).card : ℕ) : ℚ) * (8001 : ℚ) ≤
        52 * (S.card : ℚ) ^ 2 + 12 * (8001 : ℚ) * (S.card : ℚ))
    (col : Bool) (I S : Finset α)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y)
    (hdisj : Disjoint S I) (hsmall : 2 * S.card ≤ 8001 - I.card) :
    ((colorEdgesGen R C col).filter (fun e => (e.1 ∈ S ∨ e.1 ∈ I) ∧ (e.2 ∈ S ∨ e.2 ∈ I))).card ≤
    ((colorEdgesGen R C (!col)).filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card := by
  let A_col := (colorEdgesGen R C col).filter (fun e => (e.1 ∈ S ∨ e.1 ∈ I) ∧ (e.2 ∈ S ∨ e.2 ∈ I))
  let B_opp := (colorEdgesGen R C (!col)).filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)
  let E_col_SS := (colorEdgesGen R C col).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)
  let E_opp_SS := (colorEdgesGen R C (!col)).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)
  let E_col_SI := (colorEdgesGen R C col).filter
    (fun e => (e.1 ∈ S ∧ e.2 ∈ I) ∨ (e.1 ∈ I ∧ e.2 ∈ S))
  have hA_eq : A_col = E_col_SS ∪ E_col_SI := by
    ext e
    simp only [Finset.mem_union, A_col, E_col_SS, E_col_SI, colorEdgesGen, edgeFinsetGen,
               Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hlt, hadj⟩, hcol⟩, h1, h2⟩
      rcases h1 with h1S | h1I <;> rcases h2 with h2S | h2I
      · left; exact ⟨⟨⟨hlt, hadj⟩, hcol⟩, h1S, h2S⟩
      · right; exact ⟨⟨⟨hlt, hadj⟩, hcol⟩, Or.inl ⟨h1S, h2I⟩⟩
      · right; exact ⟨⟨⟨hlt, hadj⟩, hcol⟩, Or.inr ⟨h1I, h2S⟩⟩
      · exact (hI e.1 h1I e.2 h2I hadj).elim
    · rintro (⟨h, h1, h2⟩ | ⟨h, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)
      · exact ⟨h, Or.inl h1, Or.inl h2⟩
      · exact ⟨h, Or.inl h1, Or.inr h2⟩
      · exact ⟨h, Or.inr h1, Or.inl h2⟩
  have hA_disj : Disjoint E_col_SS E_col_SI := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [E_col_SS, E_col_SI, Finset.mem_filter] at h1 h2
    rcases h2.2 with ⟨_, h2I⟩ | ⟨h1I, _⟩
    · exact Finset.disjoint_left.mp hdisj h1.2.2 h2I
    · exact Finset.disjoint_left.mp hdisj h1.2.1 h1I
  have hA_card : A_col.card = E_col_SS.card + E_col_SI.card := by
    rw [hA_eq, Finset.card_union_of_disjoint hA_disj]
  have hB_card : B_opp.card + E_opp_SS.card = 32 * S.card := by
    have hsum := sum_deg_color_edges_gen R C hR_irrefl hR_symm hC_symm hdeg_col (!col) S
    let E_opp_cross := (colorEdgesGen R C (!col)).filter
      (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))
    have hBu : B_opp = E_opp_SS ∪ E_opp_cross := by
      ext e; simp only [Finset.mem_union, B_opp, E_opp_SS, E_opp_cross, Finset.mem_filter]; tauto
    have hBd : Disjoint E_opp_SS E_opp_cross := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [E_opp_SS, E_opp_cross, Finset.mem_filter] at h1 h2
      rcases h2.2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h h1.2.2
      · exact h h1.2.1
    rw [hBu, Finset.card_union_of_disjoint hBd]
    change 2 * E_opp_SS.card + E_opp_cross.card = 32 * S.card at hsum
    omega
  change A_col.card ≤ B_opp.card
  suffices hgoal : E_col_SS.card + E_opp_SS.card + E_col_SI.card ≤ 32 * S.card by omega
  have hG_SS : 2 * (E_col_SS.card + E_opp_SS.card) =
      ∑ w ∈ S, (S.filter (fun u => R u w)).card := by
    have hES : E_col_SS ∪ E_opp_SS = (edgeFinsetGen R).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S) := by
      ext e
      simp only [Finset.mem_union, E_col_SS, E_opp_SS, colorEdgesGen, Finset.mem_filter]
      cases col <;> cases C e.1 e.2 <;> simp
    have hEd : Disjoint E_col_SS E_opp_SS := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [E_col_SS, E_opp_SS, colorEdgesGen, Finset.mem_filter] at h1 h2
      cases col <;> simp_all
    rw [← Finset.card_union_of_disjoint hEd, hES]
    let E_SS := (edgeFinsetGen R).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)
    let P_SS := (S ×ˢ S).filter (fun p => R p.1 p.2)
    have hP_part : P_SS = E_SS ∪ E_SS.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_image, P_SS, E_SS, edgeFinsetGen, Finset.mem_filter,
                 Finset.mem_product, Finset.mem_univ, true_and, Prod.exists,
                 Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hadj⟩
        have hne : a ≠ b := fun h => hR_irrefl _ (h ▸ hadj)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨⟨hlt, hadj⟩, ha, hb⟩
        · right; exact ⟨b, a, ⟨⟨hgt, hR_symm _ _ hadj⟩, hb, ha⟩, rfl, rfl⟩
      · rintro (⟨⟨_, hadj⟩, ha, hb⟩ | ⟨x, y, ⟨⟨_, hadj⟩, hx, hy⟩, rfl, rfl⟩)
        · exact ⟨⟨ha, hb⟩, hadj⟩
        · exact ⟨⟨hy, hx⟩, hR_symm _ _ hadj⟩
    have hP_disj : Disjoint E_SS (E_SS.image Prod.swap) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
      simp only [E_SS, edgeFinsetGen, Finset.mem_filter] at h1 hq
      exact lt_asymm h1.1.2.1 hq.1.2.1
    have hP_card : P_SS.card = 2 * E_SS.card := by
      rw [hP_part, Finset.card_union_of_disjoint hP_disj,
          Finset.card_image_of_injective _ Prod.swap_injective]
      omega
    rw [← hP_card]
    have h1 : P_SS.card = ∑ p ∈ S ×ˢ S, if R p.1 p.2 then 1 else 0 := by
      simp [P_SS, Finset.sum_boole]
    rw [h1, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.sum_boole]
  have hSI_eq_sum : E_col_SI.card =
      ∑ x ∈ S, (I.filter (fun y => R x y ∧ C x y = col)).card := by
    let P_SI := (S ×ˢ I).filter (fun p => R p.1 p.2 ∧ C p.1 p.2 = col)
    have hP_sum : P_SI.card = ∑ x ∈ S, (I.filter (fun y => R x y ∧ C x y = col)).card := by
      have h1 : P_SI.card = ∑ p ∈ S ×ˢ I, if R p.1 p.2 ∧ C p.1 p.2 = col then 1 else 0 := by
        simp [P_SI, Finset.sum_boole]
      rw [h1, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => by simp [Finset.sum_boole]
    rw [← hP_sum]
    let toEdge : α × α → α × α := fun p => if p.1 < p.2 then p else (p.2, p.1)
    have himg : P_SI.image toEdge = E_col_SI := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, P_SI, E_col_SI, colorEdgesGen, edgeFinsetGen, Finset.mem_filter,
                 Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨x, y, ⟨⟨hx, hy⟩, hadj, hcol⟩, heq⟩
        have hne : x ≠ y := fun h => hR_irrefl _ (h ▸ hadj)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp only [toEdge, hlt, ↓reduceIte, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hlt, hadj⟩, hcol⟩, Or.inl ⟨hx, hy⟩⟩
        · have hnl : ¬ x < y := not_lt.mpr (le_of_lt hgt)
          simp only [toEdge, hnl, ↓reduceIte, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hgt, hR_symm _ _ hadj⟩, by rw [hC_symm]; exact hcol⟩, Or.inr ⟨hy, hx⟩⟩
      · rintro ⟨⟨⟨hlt, hadj⟩, hcol⟩, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩
        · refine ⟨a, b, ⟨⟨ha, hb⟩, hadj, hcol⟩, by simp [toEdge, hlt]⟩
        · refine ⟨b, a, ⟨⟨hb, ha⟩, hR_symm _ _ hadj, by rw [hC_symm]; exact hcol⟩, ?_⟩
          have hnl : ¬ b < a := not_lt.mpr (le_of_lt hlt)
          simp [toEdge, hnl]
    have hinj : Set.InjOn toEdge P_SI := by
      rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      simp only [Finset.mem_coe, P_SI, Finset.mem_filter, Finset.mem_product] at h1 h2
      by_cases hlt1 : x₁ < y₁ <;> by_cases hlt2 : x₂ < y₂
      · simp [toEdge, hlt1, hlt2] at heq; exact Prod.ext heq.1 heq.2
      · simp only [toEdge, hlt1, hlt2, ↓reduceIte, Prod.mk.injEq] at heq
        exact (Finset.disjoint_left.mp hdisj h1.1.1 (heq.1 ▸ h2.1.2)).elim
      · simp only [toEdge, hlt1, hlt2, ↓reduceIte, Prod.mk.injEq] at heq
        exact (Finset.disjoint_left.mp hdisj h2.1.1 (heq.1 ▸ h1.1.2)).elim
      · simp [toEdge, hlt1, hlt2] at heq; exact Prod.ext heq.2 heq.1
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hSI_le_16S : E_col_SI.card ≤ 16 * S.card := by
    rw [hSI_eq_sum]
    calc ∑ x ∈ S, (I.filter (fun y => R x y ∧ C x y = col)).card
        ≤ ∑ _x ∈ S, 16 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hsub : I.filter (fun y => R x y ∧ C x y = col) ⊆
              Finset.univ.filter (fun y : α => R x y ∧ C x y = col ∧ y ∈ I) := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨hy.2.1, hy.2.2, hy.1⟩
          exact le_trans (Finset.card_le_card hsub) (hcol_indep col I hI x)
      _ = 16 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hSI_le_32I : E_col_SI.card ≤ 32 * I.card := by
    have hsumI := sum_deg_color_edges_gen R C hR_irrefl hR_symm hC_symm hdeg_col col I
    have hsub : E_col_SI ⊆ (colorEdgesGen R C col).filter
        (fun e => (e.1 ∈ I ∧ e.2 ∉ I) ∨ (e.1 ∉ I ∧ e.2 ∈ I)) := by
      intro e he
      simp only [E_col_SI, Finset.mem_filter] at he ⊢
      refine ⟨he.1, ?_⟩
      rcases he.2 with ⟨h1S, h2I⟩ | ⟨h1I, h2S⟩
      · right; exact ⟨fun h1I => Finset.disjoint_left.mp hdisj h1S h1I, h2I⟩
      · left; exact ⟨h1I, fun h2I => Finset.disjoint_left.mp hdisj h2S h2I⟩
    have hle := Finset.card_le_card hsub
    omega
  have hhoff : 19 * (I.card : ℚ) ≤ 3 * (8001 : ℚ) := hhoffman I hI
  have hint : (2 * ((E_col_SS.card + E_opp_SS.card : ℕ) : ℚ)) * (8001 : ℚ) ≤
      52 * (S.card : ℚ) ^ 2 + 12 * (8001 : ℚ) * (S.card : ℚ) := by
    have h := hinternal S
    rw [← hG_SS] at h
    simpa [Nat.cast_mul] using h
  have hs_le : 2 * (S.card : ℚ) ≤ 8001 - (I.card : ℚ) := by
    have hI_le : I.card ≤ 8001 := by rw [← hcard]; exact Finset.card_le_univ I
    have hnat : 2 * S.card + I.card ≤ 8001 := by omega
    have hq : 2 * (S.card : ℚ) + (I.card : ℚ) ≤ 8001 := by exact_mod_cast hnat
    linarith
  have hSI1 : (E_col_SI.card : ℚ) ≤ 16 * (S.card : ℚ) := by exact_mod_cast hSI_le_16S
  have hSI2 : (E_col_SI.card : ℚ) ≤ 32 * (I.card : ℚ) := by exact_mod_cast hSI_le_32I
  have hQ : ((E_col_SS.card + E_opp_SS.card + E_col_SI.card : ℕ) : ℚ) ≤ 32 * (S.card : ℚ) := by
    have hs0 : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
    have hb0 : (0 : ℚ) ≤ I.card := Nat.cast_nonneg _
    have hcast : ((E_col_SS.card + E_opp_SS.card + E_col_SI.card : ℕ) : ℚ) =
        ((E_col_SS.card + E_opp_SS.card : ℕ) : ℚ) + (E_col_SI.card : ℚ) := by push_cast; ring
    rw [hcast]
    by_cases hcase : (S.card : ℚ) ≤ 2 * (I.card : ℚ)
    · nlinarith
    · push Not at hcase
      have hquad_pos : ((S.card : ℚ) - 2 * (I.card : ℚ)) *
          ((8001 : ℚ) - (S.card : ℚ) - 2 * (I.card : ℚ)) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  exact_mod_cast hQ

lemma cut_ineq_all_gen {α : Type*} [Fintype α] [LinearOrder α]
    (R : α → α → Prop) [DecidableRel R] (C : α → α → Bool)
    (hcard : Fintype.card α = 8001)
    (hR_irrefl : ∀ x, ¬ R x x) (hR_symm : ∀ x y, R x y → R y x)
    (hC_symm : ∀ x y, C x y = C y x)
    (hdeg_col : ∀ (x : α) (col : Bool),
      (Finset.univ.filter (fun y : α => R x y ∧ C x y = col)).card = 32)
    (hcol_indep : ∀ (col : Bool) (I : Finset α), (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) → ∀ x : α,
      (Finset.univ.filter (fun y : α => R x y ∧ C x y = col ∧ y ∈ I)).card ≤ 16)
    (hhoffman : ∀ (I : Finset α), (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) →
      19 * (I.card : ℚ) ≤ 3 * (8001 : ℚ))
    (hinternal : ∀ (S : Finset α),
      ((∑ w ∈ S, (S.filter (fun u => R u w)).card : ℕ) : ℚ) * (8001 : ℚ) ≤
        52 * (S.card : ℚ) ^ 2 + 12 * (8001 : ℚ) * (S.card : ℚ))
    (I S : Finset α) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y) (hdisj : Disjoint S I) :
    ((colorEdgesGen R C true).filter (fun e => (e.1 ∈ S ∨ e.1 ∈ I) ∧ (e.2 ∈ S ∨ e.2 ∈ I))).card ≤
    ((colorEdgesGen R C false).filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card := by
  by_cases hsmall : 2 * S.card ≤ 8001 - I.card
  · exact cut_ineq_small_gen R C hcard hR_irrefl hR_symm hC_symm hdeg_col hcol_indep
      hhoffman hinternal true I S hI hdisj hsmall
  · let U := (Finset.univ \ I) \ S
    have hUI : Disjoint U I := by
      rw [Finset.disjoint_left]; intro x hx; simp [U] at hx; exact hx.1
    have hUcard : U.card + S.card = 8001 - I.card := by
      have hsub : S ⊆ Finset.univ \ I := by
        intro x hx; simp [Finset.disjoint_left.mp hdisj hx]
      have h1 : U.card + S.card = (Finset.univ \ I).card :=
        Finset.card_sdiff_add_card_eq_card hsub
      have h2 : (Finset.univ \ I).card + I.card = 8001 := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ, hcard]
      omega
    have hUsmall : 2 * U.card ≤ 8001 - I.card := by omega
    have hdual := cut_ineq_small_gen R C hcard hR_irrefl hR_symm hC_symm hdeg_col hcol_indep
      hhoffman hinternal false I U hI hUI hUsmall
    simp only [Bool.not_false] at hdual
    have hpart : ∀ col : Bool,
        ((colorEdgesGen R C col).filter (fun e => (e.1 ∈ S ∨ e.1 ∈ I) ∧ (e.2 ∈ S ∨ e.2 ∈ I))).card +
        ((colorEdgesGen R C col).filter (fun e => e.1 ∈ U ∨ e.2 ∈ U)).card =
        (colorEdgesGen R C col).card := by
      intro col
      have hcomp : ∀ e : α × α,
          (e.1 ∈ U ∨ e.2 ∈ U) ↔ ¬ ((e.1 ∈ S ∨ e.1 ∈ I) ∧ (e.2 ∈ S ∨ e.2 ∈ I)) := by
        intro e; simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have hfilt : (colorEdgesGen R C col).filter (fun e => e.1 ∈ U ∨ e.2 ∈ U) =
          (colorEdgesGen R C col).filter (fun e => ¬ ((e.1 ∈ S ∨ e.1 ∈ I) ∧ (e.2 ∈ S ∨ e.2 ∈ I))) := by
        ext e; simp only [Finset.mem_filter, hcomp]
      rw [hfilt]
      exact card_filter_add_not _ _
    have hpartU : ∀ col : Bool,
        ((colorEdgesGen R C col).filter (fun e => (e.1 ∈ U ∨ e.1 ∈ I) ∧ (e.2 ∈ U ∨ e.2 ∈ I))).card +
        ((colorEdgesGen R C col).filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card =
        (colorEdgesGen R C col).card := by
      intro col
      have hcomp : ∀ e : α × α,
          (e.1 ∈ S ∨ e.2 ∈ S) ↔ ¬ ((e.1 ∈ U ∨ e.1 ∈ I) ∧ (e.2 ∈ U ∨ e.2 ∈ I)) := by
        intro e
        have hd1 : e.1 ∈ S → e.1 ∉ I := fun h => Finset.disjoint_left.mp hdisj h
        have hd2 : e.2 ∈ S → e.2 ∉ I := fun h => Finset.disjoint_left.mp hdisj h
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have hfilt : (colorEdgesGen R C col).filter (fun e => e.1 ∈ S ∨ e.2 ∈ S) =
          (colorEdgesGen R C col).filter (fun e => ¬ ((e.1 ∈ U ∨ e.1 ∈ I) ∧ (e.2 ∈ U ∨ e.2 ∈ I))) := by
        ext e; simp only [Finset.mem_filter, hcomp]
      rw [hfilt]
      exact card_filter_add_not _ _
    have hT := hpart true
    have hF := hpartU false
    have hEq := card_colorEdges_eq_gen R C hR_irrefl hR_symm hC_symm hdeg_col
    omega

lemma exists_balanced_orient_gen {α : Type*} [Fintype α] [LinearOrder α]
    (R : α → α → Prop) [DecidableRel R] (C : α → α → Bool)
    (hcard : Fintype.card α = 8001)
    (hR_irrefl : ∀ x, ¬ R x x) (hR_symm : ∀ x y, R x y → R y x)
    (hC_symm : ∀ x y, C x y = C y x)
    (hdeg_col : ∀ (x : α) (col : Bool),
      (Finset.univ.filter (fun y : α => R x y ∧ C x y = col)).card = 32)
    (hcol_indep : ∀ (col : Bool) (I : Finset α), (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) → ∀ x : α,
      (Finset.univ.filter (fun y : α => R x y ∧ C x y = col ∧ y ∈ I)).card ≤ 16)
    (hhoffman : ∀ (I : Finset α), (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) →
      19 * (I.card : ℚ) ≤ 3 * (8001 : ℚ))
    (hinternal : ∀ (S : Finset α),
      ((∑ w ∈ S, (S.filter (fun u => R u w)).card : ℕ) : ℚ) * (8001 : ℚ) ≤
        52 * (S.card : ℚ) ^ 2 + 12 * (8001 : ℚ) * (S.card : ℚ))
    (I : Finset α) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y) :
    ∃ o : α × α → α,
      (∀ e ∈ (edgeFinsetGen R).toList, (o e = e.1 ∨ o e = e.2) ∧ o e ∉ I) ∧
      (∀ v : α, ((((edgeFinsetGen R).toList).filter (fun e => o e = v)).map (cWeightGen C)).sum = 0) := by
  classical
  let ER := {e : α × α // e ∈ colorEdgesGen R C true}
  let EB := {e : α × α // e ∈ colorEdgesGen R C false}
  let rel : ER → EB → Prop := fun e f =>
    ∃ v : α, v ∉ I ∧ (v = e.1.1 ∨ v = e.1.2) ∧ (v = f.1.1 ∨ v = f.1.2)
  have hHall : ∀ A : Finset ER, A.card ≤ (Finset.univ.filter (fun b : EB => ∃ a ∈ A, rel a b)).card := by
    intro A
    let S : Finset α :=
      Finset.univ.filter (fun v => v ∉ I ∧ ∃ a ∈ A, v = a.1.1 ∨ v = a.1.2)
    have hdisj : Disjoint S I := by
      rw [Finset.disjoint_left]; intro v hv; simp [S] at hv; exact hv.1
    have hA_sub : A.image Subtype.val ⊆
        (colorEdgesGen R C true).filter (fun e => (e.1 ∈ S ∨ e.1 ∈ I) ∧ (e.2 ∈ S ∨ e.2 ∈ I)) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
      simp only [Finset.mem_filter, a.2, true_and]
      constructor
      · by_cases h1 : a.1.1 ∈ I
        · right; exact h1
        · left; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h1, a, ha, Or.inl rfl⟩
      · by_cases h2 : a.1.2 ∈ I
        · right; exact h2
        · left; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h2, a, ha, Or.inr rfl⟩
    have hB_sub : (colorEdgesGen R C false).filter (fun e => e.1 ∈ S ∨ e.2 ∈ S) ⊆
        (Finset.univ.filter (fun b : EB => ∃ a ∈ A, rel a b)).image Subtype.val := by
      intro f hf
      simp only [Finset.mem_filter] at hf
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨f, hf.1⟩, ?_, rfl⟩
      rcases hf.2 with h1 | h2
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        rcases h1.2 with ⟨a, ha, hae⟩
        exact ⟨a, ha, f.1, h1.1, hae, Or.inl rfl⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        rcases h2.2 with ⟨a, ha, hae⟩
        exact ⟨a, ha, f.2, h2.1, hae, Or.inr rfl⟩
    calc A.card = (A.image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((colorEdgesGen R C true).filter
            (fun e => (e.1 ∈ S ∨ e.1 ∈ I) ∧ (e.2 ∈ S ∨ e.2 ∈ I))).card :=
          Finset.card_le_card hA_sub
      _ ≤ ((colorEdgesGen R C false).filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card :=
          cut_ineq_all_gen R C hcard hR_irrefl hR_symm hC_symm hdeg_col hcol_indep
            hhoffman hinternal I S hI hdisj
      _ ≤ ((Finset.univ.filter (fun b : EB => ∃ a ∈ A, rel a b)).image Subtype.val).card :=
          Finset.card_le_card hB_sub
      _ = (Finset.univ.filter (fun b : EB => ∃ a ∈ A, rel a b)).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
  obtain ⟨phi, hphi_inj, hphi_rel⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hHall
  have hcard_eq : Fintype.card ER = Fintype.card EB := by
    simp only [ER, EB, Fintype.card_coe]
    exact card_colorEdges_eq_gen R C hR_irrefl hR_symm hC_symm hdeg_col
  have hphi_bij : Function.Bijective phi :=
    (Fintype.bijective_iff_injective_and_card phi).mpr ⟨hphi_inj, hcard_eq⟩
  let phiEquiv : ER ≃ EB := Equiv.ofBijective phi hphi_bij
  let sharedV : ER → α := fun a => Classical.choose (hphi_rel a)
  have hshared : ∀ a : ER, sharedV a ∉ I ∧ (sharedV a = a.1.1 ∨ sharedV a = a.1.2) ∧
      (sharedV a = (phi a).1.1 ∨ sharedV a = (phi a).1.2) :=
    fun a => Classical.choose_spec (hphi_rel a)
  let o : α × α → α := fun e =>
    if hR : e ∈ colorEdgesGen R C true then sharedV ⟨e, hR⟩
    else if hB : e ∈ colorEdgesGen R C false then sharedV (phiEquiv.symm ⟨e, hB⟩)
    else e.1
  refine ⟨o, ?_, ?_⟩
  · intro e he
    have heF : e ∈ edgeFinsetGen R := (Finset.mem_toList).mp he
    by_cases hcol : C e.1 e.2 = true
    · have hR : e ∈ colorEdgesGen R C true := Finset.mem_filter.mpr ⟨heF, hcol⟩
      simp only [o, hR, ↓reduceDIte]
      exact ⟨(hshared ⟨e, hR⟩).2.1, (hshared ⟨e, hR⟩).1⟩
    · have hcolF : C e.1 e.2 = false := Bool.eq_false_iff.mpr hcol
      have hR : e ∉ colorEdgesGen R C true := fun h => hcol (Finset.mem_filter.mp h).2
      have hB : e ∈ colorEdgesGen R C false := Finset.mem_filter.mpr ⟨heF, hcolF⟩
      simp only [o, hR, hB, ↓reduceDIte]
      have hspec := hshared (phiEquiv.symm ⟨e, hB⟩)
      have happly : phi (phiEquiv.symm ⟨e, hB⟩) = ⟨e, hB⟩ := phiEquiv.apply_symm_apply ⟨e, hB⟩
      rw [happly] at hspec
      exact ⟨hspec.2.2, hspec.1⟩
  · intro v
    have hsum_eq : ((((edgeFinsetGen R).toList).filter (fun e => o e = v)).map (cWeightGen C)).sum =
        ∑ e ∈ (edgeFinsetGen R).filter (fun e => o e = v), cWeightGen C e := by
      have hnodup : (((edgeFinsetGen R).toList).filter (fun e => o e = v)).Nodup :=
        (Finset.nodup_toList _).filter _
      have hto : (((edgeFinsetGen R).toList).filter (fun e => o e = v)).toFinset =
          (edgeFinsetGen R).filter (fun e => o e = v) := by
        ext e; simp
      rw [← hto, List.sum_toFinset _ hnodup]
    rw [hsum_eq]
    have hpart : (edgeFinsetGen R).filter (fun e => o e = v) =
        ((colorEdgesGen R C true).filter (fun e => o e = v)) ∪
        ((colorEdgesGen R C false).filter (fun e => o e = v)) := by
      ext e
      simp only [Finset.mem_union, colorEdgesGen, Finset.mem_filter]
      cases C e.1 e.2 <;> simp
    have hdisjRB : Disjoint ((colorEdgesGen R C true).filter (fun e => o e = v))
        ((colorEdgesGen R C false).filter (fun e => o e = v)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [colorEdgesGen, Finset.mem_filter] at h1 h2
      rw [h1.1.2] at h2; cases h2.1.2
    rw [hpart, Finset.sum_union hdisjRB]
    have hRsum : ∑ e ∈ (colorEdgesGen R C true).filter (fun e => o e = v), cWeightGen C e =
        (((colorEdgesGen R C true).filter (fun e => o e = v)).card : ℚ) := by
      have h1 : ∀ e ∈ (colorEdgesGen R C true).filter (fun e => o e = v), cWeightGen C e = 1 := by
        intro e he
        have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        simp [cWeightGen, hc]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hBsum : ∑ e ∈ (colorEdgesGen R C false).filter (fun e => o e = v), cWeightGen C e =
        -(((colorEdgesGen R C false).filter (fun e => o e = v)).card : ℚ) := by
      have h1 : ∀ e ∈ (colorEdgesGen R C false).filter (fun e => o e = v), cWeightGen C e = -1 := by
        intro e he
        have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        simp [cWeightGen, hc]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hRsum, hBsum]
    suffices hcard_v : ((colorEdgesGen R C true).filter (fun e => o e = v)).card =
        ((colorEdgesGen R C false).filter (fun e => o e = v)).card by
      rw [hcard_v]; ring
    let fR := (Finset.univ : Finset ER).filter (fun a => sharedV a = v)
    let fB := (Finset.univ : Finset EB).filter (fun b => sharedV (phiEquiv.symm b) = v)
    have hR_eq : fR.image Subtype.val = (colorEdgesGen R C true).filter (fun e => o e = v) := by
      ext e
      simp only [Finset.mem_image, fR, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e', he'⟩, hsh, rfl⟩
        refine ⟨he', ?_⟩
        simp only [o, he', ↓reduceDIte]; exact hsh
      · rintro ⟨he, hov⟩
        refine ⟨⟨e, he⟩, ?_, rfl⟩
        simp only [o, he, ↓reduceDIte] at hov; exact hov
    have hB_eq : fB.image Subtype.val = (colorEdgesGen R C false).filter (fun e => o e = v) := by
      ext e
      simp only [Finset.mem_image, fB, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e', he'⟩, hsh, rfl⟩
        refine ⟨he', ?_⟩
        have hnotR : e' ∉ colorEdgesGen R C true := by
          intro hR
          have h1 := (Finset.mem_filter.mp hR).2
          have h2 := (Finset.mem_filter.mp he').2
          rw [h1] at h2; cases h2
        simp only [o, hnotR, he', ↓reduceDIte]; exact hsh
      · rintro ⟨he, hov⟩
        have hnotR : e ∉ colorEdgesGen R C true := by
          intro hR
          have h1 := (Finset.mem_filter.mp hR).2
          have h2 := (Finset.mem_filter.mp he).2
          rw [h1] at h2; cases h2
        refine ⟨⟨e, he⟩, ?_, rfl⟩
        simp only [o, hnotR, he, ↓reduceDIte] at hov; exact hov
    have hphi_img : fR.image phiEquiv = fB := by
      ext b
      simp only [Finset.mem_image, fR, fB, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
      · intro hb
        exact ⟨phiEquiv.symm b, hb, phiEquiv.apply_symm_apply b⟩
    rw [← hR_eq, ← hB_eq,
        Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective,
        ← hphi_img, Finset.card_image_of_injective _ phiEquiv.injective]

noncomputable def vEquiv : V ≃ Fin 8001 := Fintype.equivFinOfCardEq card_V

noncomputable abbrev adjF (i j : Fin 8001) : Prop := Adj (vEquiv.symm i) (vEquiv.symm j)

noncomputable abbrev colF (i j : Fin 8001) : Bool := colorDec (vEquiv.symm i) (vEquiv.symm j)

noncomputable def edgeFinset : Finset (Fin 8001 × Fin 8001) :=
  edgeFinsetGen adjF

noncomputable def edgeList : PEqualNP.MetaComplexity.SingleLevel.Edges 8001 :=
  edgeFinset.toList

noncomputable def cWeight : Fin 8001 × Fin 8001 → ℚ :=
  cWeightGen colF

lemma mem_edgeList_iff (e : Fin 8001 × Fin 8001) :
    e ∈ edgeList ↔ e.1 < e.2 ∧ adjF e.1 e.2 := by
  simp [edgeList, edgeFinset, edgeFinsetGen]

lemma edgeList_nodup : edgeList.Nodup := Finset.nodup_toList edgeFinset

lemma edgeList_wf : PEqualNP.MetaComplexity.SingleLevel.WF edgeList := by
  constructor
  · intro e he
    exact ne_of_lt ((mem_edgeList_iff e).mp he).1
  · refine edgeList_nodup.imp_of_mem ?_
    intro e f he hf hne hsame
    have he' := (mem_edgeList_iff e).mp he
    have hf' := (mem_edgeList_iff f).mp hf
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (Prod.ext h1 h2)
    · have hlt1 : e.1 < e.2 := he'.1
      have hlt2 : f.1 < f.2 := hf'.1
      rw [h1, h2] at hlt1
      exact lt_asymm hlt1 hlt2

lemma mem_or_swap_iff (a b : Fin 8001) :
    ((a, b) ∈ edgeList ∨ (b, a) ∈ edgeList) ↔ adjF a b := by
  simp only [mem_edgeList_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact adj_symm h
  · intro h
    have hne : a ≠ b := by
      intro heq; subst heq; exact adj_irrefl _ h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; exact ⟨hlt, h⟩
    · right; exact ⟨hgt, adj_symm h⟩

lemma edgeList_c4_free :
    ∀ a b c d : Fin 8001, a ≠ c → b ≠ d →
      ¬ (((a, b) ∈ edgeList ∨ (b, a) ∈ edgeList) ∧
         ((b, c) ∈ edgeList ∨ (c, b) ∈ edgeList) ∧
         ((c, d) ∈ edgeList ∨ (d, c) ∈ edgeList) ∧
         ((d, a) ∈ edgeList ∨ (a, d) ∈ edgeList)) := by
  intro a b c d hac hbd ⟨hab, hbc, hcd, hda⟩
  rw [mem_or_swap_iff] at hab hbc hcd hda
  have hac' : vEquiv.symm a ≠ vEquiv.symm c := fun h => hac (vEquiv.symm.injective h)
  have hbd' : vEquiv.symm b = vEquiv.symm d :=
    unique_common_neighbor hac' hab (adj_symm hbc) (adj_symm hda) hcd
  exact hbd (vEquiv.symm.injective hbd')

lemma exists_nonzero_edge : ∃ e ∈ edgeList, cWeight e ≠ 0 := by
  have h := (mem_or_swap_iff (vEquiv u0) (vEquiv v0)).mpr (by
    simp only [adjF, Equiv.symm_apply_apply]; exact adj_u0_v0)
  rcases h with h1 | h2
  · refine ⟨(vEquiv u0, vEquiv v0), h1, ?_⟩
    unfold cWeight cWeightGen; split_ifs <;> norm_num
  · refine ⟨(vEquiv v0, vEquiv u0), h2, ?_⟩
    unfold cWeight cWeightGen; split_ifs <;> norm_num

lemma exists_balanced_orient (I : Finset (Fin 8001))
    (hI : ∀ f ∈ edgeList, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) :
    ∃ o : Fin 8001 × Fin 8001 → Fin 8001,
      (∀ e ∈ edgeList, (o e = e.1 ∨ o e = e.2) ∧ o e ∉ I) ∧
      (∀ v : Fin 8001, ((edgeList.filter (fun e => o e = v)).map cWeight).sum = 0) := by
  have hI_adj : ∀ x ∈ I, ∀ y ∈ I, ¬ adjF x y := by
    intro x hx y hy hadj
    rcases (mem_or_swap_iff x y).mpr hadj with h1 | h2
    · exact hI (x, y) h1 ⟨hx, hy⟩
    · exact hI (y, x) h2 ⟨hy, hx⟩
  exact exists_balanced_orient_gen adjF colF (Fintype.card_fin 8001)
    (fun x => adj_irrefl (vEquiv.symm x))
    (fun _ _ h => adj_symm h)
    (fun x y => colorDec_symm (vEquiv.symm x) (vEquiv.symm y))
    (transport_deg_col vEquiv Adj colorDec deg_color_all)
    (transport_col_indep vEquiv Adj colorDec color_indep_deg_le)
    (transport_hoffman vEquiv Adj hoffman_bound)
    (transport_internal vEquiv Adj internal_edges_bound)
    I hI_adj

end PEqualNP.Outside.L_meta_465

open PEqualNP.Outside.L_meta_465

theorem PEqualNP.Outside.L_meta_465 :
¬ (∀ (n : ℕ) (E : PEqualNP.MetaComplexity.SingleLevel.Edges n), PEqualNP.MetaComplexity.SingleLevel.WF E → (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (((a, b) ∈ E ∨ (b, a) ∈ E) ∧ ((b, c) ∈ E ∨ (c, b) ∈ E) ∧ ((c, d) ∈ E ∨ (d, c) ∈ E) ∧ ((d, a) ∈ E ∨ (a, d) ∈ E))) → ∀ τ : Fin n × Fin n → Finset (Fin n) → Fin n, (∀ e ∈ E, ∀ I : Finset (Fin n), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → (τ e I = e.1 ∨ τ e I = e.2) ∧ τ e I ∉ I) → ∀ c : Fin n × Fin n → ℚ, (∀ I : Finset (Fin n), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → ∀ v : Fin n, ((E.filter (fun e => τ e I = v)).map c).sum = 0) → ∀ e ∈ E, c e = 0) := by
  classical
  intro hAll
  let tau : Fin 8001 × Fin 8001 → Finset (Fin 8001) → Fin 8001 := fun e I =>
    if hI : ∀ f ∈ edgeList, ¬ (f.1 ∈ I ∧ f.2 ∈ I) then
      Classical.choose (exists_balanced_orient I hI) e
    else e.1
  have htau : ∀ e ∈ edgeList, ∀ I : Finset (Fin 8001),
      (∀ f ∈ edgeList, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) →
      (tau e I = e.1 ∨ tau e I = e.2) ∧ tau e I ∉ I := by
    intro e he I hI
    dsimp only [tau]
    split_ifs
    exact (Classical.choose_spec (exists_balanced_orient I hI)).1 e he
  have hc : ∀ I : Finset (Fin 8001), (∀ f ∈ edgeList, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) →
      ∀ v : Fin 8001, ((edgeList.filter (fun e => tau e I = v)).map cWeight).sum = 0 := by
    intro I hI v
    have hfilt : edgeList.filter (fun e => tau e I = v) =
        edgeList.filter (fun e => Classical.choose (exists_balanced_orient I hI) e = v) := by
      apply List.filter_congr
      intro e _
      dsimp only [tau]
      split_ifs
      rfl
    rw [hfilt]
    exact (Classical.choose_spec (exists_balanced_orient I hI)).2 v
  have hzero := hAll 8001 edgeList edgeList_wf edgeList_c4_free tau htau cWeight hc
  obtain ⟨e0, he0, hne0⟩ := exists_nonzero_edge
  exact hne0 (hzero e0 he0)
