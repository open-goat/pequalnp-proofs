import Mathlib

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_7532_aux

-- Rank bounds adapted from lean/PEqualNP/Outside/L_lib_7504.lean
-- at 54ee5e42f090f96467ed9488921cea347c1350f0, with local helper names.
private lemma matrixRankAddLe {K : Type} [Field K] {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) K) : (X + Y).rank ≤ X.rank + Y.rank := by
  have hsub : LinearMap.range (X + Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro v ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range X.mulVecLin) (LinearMap.range Y.mulVecLin)
  change Module.finrank K (LinearMap.range (X + Y).mulVecLin) ≤
    Module.finrank K (LinearMap.range X.mulVecLin) + Module.finrank K (LinearMap.range Y.mulVecLin)
  omega

lemma matrixRankSumLe {K : Type} [Field K] {m n k : ℕ}
    (s : Finset (Fin k)) (F : Fin k → Matrix (Fin m) (Fin n) K) :
    (∑ t ∈ s, F t).rank ≤ ∑ t ∈ s, (F t).rank := by
  induction s using Finset.induction with
  | empty => simp [Matrix.rank_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrixRankAddLe (F a) (∑ t ∈ s, F t)).trans (Nat.add_le_add_left ih _)

end PEqualNP.Outside.L_lib_7532_aux

theorem PEqualNP.Outside.L_lib_7532 : ∀ {K : Type} [Field K] (m n k : ℕ)
  (D : Matrix (Fin m) (Fin n) K)
  (A : Fin k → Fin m → Bool) (B : Fin k → Fin n → Bool),
  (∀ (i : Fin m) (j : Fin n), D i j ≠ 0 → ∃! t : Fin k, A t i = true ∧ B t j = true) →
  D.rank ≤ Finset.univ.sum (fun t : Fin k =>
    (Matrix.of fun (i : Fin m) (j : Fin n) =>
      if A t i = true ∧ B t j = true then D i j else 0).rank) := by
  intro K _ m n k D A B h
  let F : Fin k → Matrix (Fin m) (Fin n) K := fun t =>
    Matrix.of fun i j => if A t i = true ∧ B t j = true then D i j else 0
  have hD : D = ∑ t : Fin k, F t := by
    ext i j
    simp only [Matrix.sum_apply, F, Matrix.of_apply]
    by_cases hij : D i j = 0
    · simp [hij]
    · obtain ⟨t, ht, huniq⟩ := h i j hij
      symm
      calc
        (∑ u : Fin k, if A u i = true ∧ B u j = true then D i j else 0) =
            (if A t i = true ∧ B t j = true then D i j else 0) := by
          refine Finset.sum_eq_single t ?_ (by simp)
          intro u _ hut
          exact if_neg (fun hu => hut (huniq u hu))
        _ = D i j := if_pos ht
  calc
    D.rank = (∑ t : Fin k, F t).rank := congrArg Matrix.rank hD
    _ ≤ ∑ t : Fin k, (F t).rank :=
      PEqualNP.Outside.L_lib_7532_aux.matrixRankSumLe Finset.univ F
