import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

open Matrix

namespace OG.Sd6f2c9a3422b4ada9bf860be18c08936

-- A normalized solution of M v = t e₀ determines the determinant when the
-- submatrix left after deleting row zero and the last column is upper
-- triangular with diagonal -1.
lemma det_of_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (v : Fin (n + 1) → R) (t : R)
    (htri : (M.submatrix Fin.succ Fin.castSucc).IsUpperTriangular)
    (hdiag : ∀ i : Fin n, M i.succ i.castSucc = -1)
    (hlast : v (Fin.last n) = 1) (hv : M *ᵥ v = Pi.single 0 t) :
    M.det = t := by
  have hcof : M.adjugate (Fin.last n) 0 = 1 := by
    rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero,
      Fin.succAbove_last, det_of_isUpperTriangular htri]
    simp only [Fin.val_zero, zero_add, Fin.val_last, submatrix_apply, hdiag,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have h := congrArg (fun w => (M.adjugate *ᵥ w) (Fin.last n)) hv
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, hlast, mul_one, mulVec_single,
    col_apply, hcof] at h
  exact h.trans (one_mul t)

end OG.Sd6f2c9a3422b4ada9bf860be18c08936

theorem OG.Sd6f2c9a3422b4ada9bf860be18c08936 :
    ∀ (R : Type) [CommRing R] (B1 : Matrix (Fin 1) (Fin 2) R)
      (B2 : Matrix (Fin 2) (Fin 2) R) (B3 : Matrix (Fin 2) (Fin 1) R),
    Matrix.det !![B1 0 0, B1 0 1, 0, 0, 0;
      -1, 0, B2 0 0, B2 0 1, 0;
      0, -1, B2 1 0, B2 1 1, 0;
      0, 0, -1, 0, B3 0 0;
      0, 0, 0, -1, B3 1 0] = (B1 * B2 * B3) 0 0 := by
  intro R _ B1 B2 B3
  -- Propagate the last coordinate backwards through the three layers.
  let v : Fin 5 → R := ![(B2 * B3) 0 0, (B2 * B3) 1 0, B3 0 0, B3 1 0, 1]
  refine OG.Sd6f2c9a3422b4ada9bf860be18c08936.det_of_mulVec (n := 4) _ v _ ?_ ?_ rfl ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro i
    fin_cases i <;> rfl
  · rw [Matrix.mul_assoc]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_five, v,
      Matrix.mul_apply, Fin.sum_univ_two]
