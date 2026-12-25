import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OG.S80c90f66ac0233384260bea8930818cd

-- The fifteen signed matching coefficients in the order of the question.
def coeff (b : Fin 6 → Fin 6 → ℚ) : Fin 15 → ℚ :=
  ![
    b 0 1 * b 2 3 * b 4 5, -(b 0 1 * b 2 4 * b 3 5), b 0 1 * b 2 5 * b 3 4,
    -(b 0 2 * b 1 3 * b 4 5), b 0 2 * b 1 4 * b 3 5, -(b 0 2 * b 1 5 * b 3 4),
    b 0 3 * b 1 2 * b 4 5, -(b 0 3 * b 1 4 * b 2 5), b 0 3 * b 1 5 * b 2 4,
    -(b 0 4 * b 1 2 * b 3 5), b 0 4 * b 1 3 * b 2 5, -(b 0 4 * b 1 5 * b 2 3),
    b 0 5 * b 1 2 * b 3 4, -(b 0 5 * b 1 3 * b 2 4), b 0 5 * b 1 4 * b 2 3]

-- Pairing vertex zero with j selects a block of three coefficients.
-- The alternating first row makes each block read 1, -1, 1.
def base : Fin 6 → Fin 6 → ℚ :=
  ![![0, 1, -1, 1, -1, 1],
    ![0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0]]

-- On vertices 1 through 5 keep just the diagonals of the pentagon.
-- Each block has exactly one surviving pairing, the middle one.
def correction : Fin 6 → Fin 6 → ℚ :=
  ![![0, -2, 2, -2, 2, -2],
    ![0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0]]

lemma two_suffice (m : Fin 15) : coeff base m + coeff correction m = 1 := by
  fin_cases m <;> norm_num [coeff, base, correction]

-- On the six matchings between {0,1,2} and {3,4,5}, the two triples
-- use the same nine edges, but the products have opposite signs.
lemma one_impossible (b : Fin 6 → Fin 6 → ℚ) : ¬ ∀ m, coeff b m = 1 := by
  intro h
  have rel : coeff b 7 * coeff b 11 * coeff b 13 =
      -(coeff b 8 * coeff b 10 * coeff b 14) := by
    simp [coeff]
    ring
  simp only [h, one_mul] at rel
  exact (by norm_num : (1 : ℚ) ≠ -1) rel

lemma zero_coeff (m : Fin 15) : coeff 0 m = 0 := by
  fin_cases m <;> simp [coeff]

lemma sharp (n : ℕ) :
    (∃ B : Fin n → Fin 6 → Fin 6 → ℚ, ∀ m : Fin 15, ∑ i, coeff (B i) m = 1) ↔
      2 ≤ n := by
  match n with
  | 0 =>
    constructor
    · rintro ⟨B, h⟩
      simpa using h 0
    · intro h
      omega
  | 1 =>
    constructor
    · rintro ⟨B, h⟩
      exact (one_impossible (B 0) (by simpa only [Fin.sum_univ_one] using h)).elim
    · intro h
      omega
  | k + 2 =>
    refine ⟨fun _ => by omega, fun _ => ?_⟩
    refine ⟨Fin.cons base (Fin.cons correction (fun _ : Fin k => 0)), ?_⟩
    intro m
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_coeff,
      Finset.sum_const_zero, add_zero]
    exact two_suffice m

end OG.S80c90f66ac0233384260bea8930818cd

theorem OG.S80c90f66ac0233384260bea8930818cd :
    ¬ (let pf : (Fin 6 → Fin 6 → ℚ) → Fin 15 → ℚ := fun b =>
         ![
           b 0 1 * b 2 3 * b 4 5, -(b 0 1 * b 2 4 * b 3 5), b 0 1 * b 2 5 * b 3 4,
           -(b 0 2 * b 1 3 * b 4 5), b 0 2 * b 1 4 * b 3 5, -(b 0 2 * b 1 5 * b 3 4),
           b 0 3 * b 1 2 * b 4 5, -(b 0 3 * b 1 4 * b 2 5), b 0 3 * b 1 5 * b 2 4,
           -(b 0 4 * b 1 2 * b 3 5), b 0 4 * b 1 3 * b 2 5, -(b 0 4 * b 1 5 * b 2 3),
           b 0 5 * b 1 2 * b 3 4, -(b 0 5 * b 1 3 * b 2 4), b 0 5 * b 1 4 * b 2 3]
       ∀ B : Fin 4 → Fin 6 → Fin 6 → ℚ, ¬ ∀ m : Fin 15, ∑ i, pf (B i) m = 1) := by
  intro h
  obtain ⟨B, hB⟩ := (OG.S80c90f66ac0233384260bea8930818cd.sharp 4).mpr (by decide)
  exact h B hB
