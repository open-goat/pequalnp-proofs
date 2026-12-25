import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- OpenGoat 7e350cf4763a. The all-thirds point, and the exact ranks of the wheel cut.
namespace OG.OddWheel_7e350cf4763a

variable {ι : Type} [Fintype ι]

noncomputable def score (a : ι → ℤ) (x : ι → ℝ) : ℝ := ∑ i, (a i : ℝ) * x i

-- Round down the right hand side of every valid inequality with integral normal.
def CG (P : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x ∈ P ∧ ∀ (a : ι → ℤ) (b : ℝ), (∀ y ∈ P, score a y ≤ b) →
    score a x ≤ (⌊b⌋ : ℝ)}

def sides (P : Set (ι → ℝ)) (a : ι → ℤ) (r : ℤ) : Set (ι → ℝ) :=
  {x | x ∈ P ∧ (score a x ≤ r ∨ (r : ℝ) + 1 ≤ score a x)}

def Split (P : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x ∈ P ∧ ∀ (a : ι → ℤ) (r : ℤ), x ∈ convexHull ℝ (sides P a r)}

lemma score_linear (a : ι → ℤ) : IsLinearMap ℝ (score a) := by
  constructor
  · intro x y
    simp [score, mul_add, Finset.sum_add_distrib]
  · intro t x
    simp [score, Finset.mul_sum, mul_left_comm]

lemma split_le_cg {P Q : Set (ι → ℝ)} (hp : P ⊆ Q) : Split P ⊆ CG Q := by
  rintro x ⟨hx, h⟩
  refine ⟨hp hx, fun a b hb => ?_⟩
  have hs : sides P a ⌊b⌋ ⊆ {y | score a y ≤ (⌊b⌋ : ℝ)} := by
    rintro y ⟨hy, hle | hge⟩
    · exact hle
    · exact ((Int.lt_floor_add_one b).not_ge (hge.trans (hb y (hp hy)))).elim
  exact convexHull_min hs (convex_halfSpace_le (score_linear a) _) (h a ⌊b⌋)

lemma score_const (a : ι → ℤ) (t : ℝ) :
    score a (fun _ => t) = (↑(∑ i, a i) : ℝ) * t := by
  simp [score, ← Finset.sum_mul]

variable [DecidableEq ι]

-- For each nonnegative threshold either the all-thirds point is already on a
-- side, or it is a mixture of two feasible points on opposite sides.
lemma thirds_nonneg {P : Set (ι → ℝ)}
    (box : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1 / 2) → x ∈ P)
    (unit : ∀ j : ι, (fun i => if i = j then (1 : ℝ) else 0) ∈ P)
    (a : ι → ℤ) (r : ℤ) (hr : 0 ≤ r) :
    (fun _ => (1 : ℝ) / 3) ∈ convexHull ℝ (sides P a r) := by
  let s := ∑ i, a i
  have mix (y z : ι → ℝ) (hy : y ∈ sides P a r) (hz : z ∈ sides P a r)
      (hm : ∀ i, y i + 2 * z i = 1) :
      (fun _ => (1 : ℝ) / 3) ∈ convexHull ℝ (sides P a r) := by
    have eq : (fun _ : ι => (1 : ℝ) / 3) = (1 / 3 : ℝ) • y + (2 / 3 : ℝ) • z := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hm i]
    rw [eq]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hy) (subset_convexHull ℝ _ hz)
      (by norm_num) (by norm_num) (by norm_num)
  by_cases small : s ≤ 3 * r
  · refine subset_convexHull ℝ _ ⟨box _ (fun i => by norm_num), Or.inl ?_⟩
    rw [score_const]
    have h : (s : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast small
    change (s : ℝ) * _ ≤ _
    linarith
  by_cases large : 2 * (r + 1) ≤ s
  · refine mix (fun _ => 0) (fun _ => 1 / 2) ⟨box _ (fun _ => by norm_num), Or.inl ?_⟩
      ⟨box _ (fun _ => by norm_num), Or.inr ?_⟩ (fun _ => by norm_num)
    · rw [score_const, mul_zero]
      exact_mod_cast hr
    · rw [score_const]
      have h : 2 * ((r : ℝ) + 1) ≤ (s : ℝ) := by exact_mod_cast large
      change _ ≤ (s : ℝ) * _
      linarith
  have hs : s = 1 := by omega
  have hr0 : r = 0 := by omega
  subst r
  obtain ⟨j, hj⟩ : ∃ j, 0 < a j := by
    by_contra! h
    have : s ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    omega
  let y : ι → ℝ := fun i => if i = j then 1 else 0
  let z : ι → ℝ := fun i => (1 - y i) / 2
  have hy : score a y = (a j : ℝ) := by simp [score, y]
  have hpos : (1 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast (show 1 ≤ a j by omega)
  refine mix y z ⟨unit j, Or.inr ?_⟩ ⟨box _ ?_, Or.inl ?_⟩ ?_
  · simpa [hy] using hpos
  · intro i
    dsimp [z, y]
    split <;> norm_num
  · have hz : score a z = ((s : ℝ) - score a y) / 2 := by
      simp [score, s, z, div_eq_mul_inv, ← mul_assoc, mul_sub, ← Finset.sum_mul, Finset.sum_sub_distrib]
    rw [hz, hs, hy]
    push_cast
    linarith
  · intro i
    dsimp [z]
    ring

lemma thirds_split {P : Set (ι → ℝ)}
    (box : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1 / 2) → x ∈ P)
    (unit : ∀ j : ι, (fun i => if i = j then (1 : ℝ) else 0) ∈ P) :
    (fun _ => (1 : ℝ) / 3) ∈ Split P := by
  refine ⟨box _ (fun _ => by norm_num), fun a r => ?_⟩
  by_cases hr : 0 ≤ r
  · exact thirds_nonneg box unit a r hr
  have sub : sides P (-a) (-r - 1) ⊆ sides P a r := by
    rintro x ⟨hx, h⟩
    have neg : score (-a) x = -score a x := by simp [score, Finset.sum_neg_distrib]
    rw [neg] at h
    push_cast at h
    refine ⟨hx, ?_⟩
    rcases h with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  exact convexHull_mono sub (thirds_nonneg box unit (-a) (-r - 1) (by omega))

-- None denotes the hub. The rim edges join i to its cyclic successor.
abbrev Rim (k : ℕ) := Fin (2 * k + 1)
abbrev Vertex (k : ℕ) := Option (Rim k)

def wheel (k : ℕ) : Set (Vertex k → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∀ i, x none + x (some i) ≤ 1) ∧
    ∀ i, x (some i) + x (some (finRotate (2 * k + 1) i)) ≤ 1}

noncomputable def lhs (k : ℕ) (x : Vertex k → ℝ) : ℝ :=
  (k : ℝ) * x none + ∑ i : Rim k, x (some i)

lemma thirds_wheel (k : ℕ) (hk : 2 ≤ k) :
    (fun _ => (1 : ℝ) / 3) ∈ Split (wheel k) := by
  apply thirds_split
  · intro x hx
    refine ⟨fun v => (hx v).1, fun i => ?_, fun i => ?_⟩
    · linarith [(hx none).2, (hx (some i)).2]
    · linarith [(hx (some i)).2, (hx (some (finRotate (2 * k + 1) i))).2]
  · intro j
    have edge (u v : Vertex k) (hne : u ≠ v) :
        (if u = j then (1 : ℝ) else 0) + (if v = j then 1 else 0) ≤ 1 := by
      by_cases h : u = j
      · subst j
        simp [hne.symm]
      · simp [h]
        split <;> norm_num
    refine ⟨fun v => ?_, fun i => edge _ _ (by simp), fun i => edge _ _ ?_⟩
    · dsimp only; split <;> norm_num
    · intro he
      have hh := Option.some.inj he
      rw [finRotate_apply] at hh
      have h1 : (1 : Fin (2 * k + 1)) = 0 := add_left_cancel (hh.symm.trans (add_zero i).symm)
      have := congrArg Fin.val h1
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)] at this

lemma violation (k : ℕ) : (k : ℝ) < lhs k (fun _ => (1 : ℝ) / 3) := by
  simp [lhs, Rim]
  linarith

omit [DecidableEq ι] in
lemma score_add (a b : ι → ℤ) (x : ι → ℝ) :
    score (a + b) x = score a x + score b x := by
  simp [score, add_mul, Finset.sum_add_distrib]

def coord (j : ι) : ι → ℤ := fun i => if i = j then 1 else 0

lemma score_coord (j : ι) (x : ι → ℝ) : score (coord j) x = x j := by
  simp [score, coord]

-- Each triangle is a first round cut: half the sum of its three edges.
lemma triangle {k : ℕ} {x : Vertex k → ℝ} (hx : x ∈ CG (wheel k)) (i : Rim k) :
    x none + x (some i) + x (some (finRotate (2 * k + 1) i)) ≤ 1 := by
  let j := finRotate (2 * k + 1) i
  let a : Vertex k → ℤ := coord none + coord (some i) + coord (some j)
  have cut := hx.2 a (3 / 2) (by
    intro y hy
    simp only [a, score_add, score_coord]
    have h : y (some i) + y (some j) ≤ 1 := hy.2.2 i
    linarith [hy.2.1 i, hy.2.1 j])
  have hr : ⌊(3 : ℝ) / 2⌋ = 1 := by
    exact Int.floor_eq_iff.mpr (by norm_num)
  rw [hr] at cut
  simpa only [a, score_add, score_coord, Int.cast_one] using cut

-- The rim terms occur twice, and the hub occurs once per rim edge.
lemma before_rounding {k : ℕ} {x : Vertex k → ℝ} (hx : x ∈ CG (wheel k)) :
    lhs k x ≤ (k : ℝ) + 1 / 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => triangle hx i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Rim, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have rot := Equiv.sum_comp (finRotate (2 * k + 1)) (fun i => x (some i))
  rw [rot] at h
  push_cast at h
  unfold lhs
  linarith [hx.1.1 none]

lemma round_two {k : ℕ} {x : Vertex k → ℝ} (hx : x ∈ CG (CG (wheel k))) :
    lhs k x ≤ k := by
  let a : Vertex k → ℤ := fun v => match v with
    | none => k
    | some _ => 1
  have eq (y : Vertex k → ℝ) : score a y = lhs k y := by
    simp [score, a, lhs, Fintype.sum_option]
  have cut := hx.2 a ((k : ℝ) + 1 / 2) (fun y hy => by rw [eq]; exact before_rounding hy)
  have hr : ⌊(k : ℝ) + 1 / 2⌋ = (k : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rwa [eq, hr, Int.cast_natCast] at cut

-- State the original separation explicitly, together with the split
-- separation and the matching second round upper bounds.
lemma exact_ranks (k : ℕ) (hk : 2 ≤ k) :
    (∃ x : Vertex k → ℝ, x ∈ wheel k ∧ x ∈ CG (wheel k) ∧ x ∈ Split (wheel k) ∧
      (k : ℝ) < lhs k x) ∧
    (∀ x ∈ CG (CG (wheel k)), lhs k x ≤ k) ∧
    (∀ x ∈ Split (Split (wheel k)), lhs k x ≤ k) := by
  have sub : Split (wheel k) ⊆ CG (wheel k) := split_le_cg (fun _ hx => hx)
  have hw := thirds_wheel k hk
  exact ⟨⟨_, hw.1, sub hw, hw, violation k⟩, fun _ hx => round_two hx,
    fun _ hx => round_two (split_le_cg sub hx)⟩

end OG.OddWheel_7e350cf4763a

open OG.OddWheel_7e350cf4763a

theorem OG.OddWheel_7e350cf4763a (k : ℕ) (hk : 2 ≤ k) :
    let x : Vertex k → ℝ := fun _ => 1 / 3
    x ∈ CG (wheel k) ∧ (k : ℝ) < (∑ i : Rim k, x (some i)) + k * x none := by
  refine ⟨split_le_cg (fun _ hx => hx) (thirds_wheel k hk), ?_⟩
  rw [add_comm]
  exact violation k
