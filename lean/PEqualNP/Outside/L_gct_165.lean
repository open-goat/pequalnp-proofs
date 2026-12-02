import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_165 : (∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ), (∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S), ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3) := by
  intro d q l h S _ _ ε u
  let L : Fin 3 → Fin q → MvPolynomial (Option (Fin d)) ℂ := fun i j =>
    MvPolynomial.X none + ∑ k, MvPolynomial.C (l k (i, j)) * MvPolynomial.X (some k)
  have hPQ : ∑ j, L 0 j * L 1 j * L 2 j =
      (q : MvPolynomial (Option (Fin d)) ℂ) * MvPolynomial.X none ^ 3 := by
    apply MvPolynomial.funext
    intro x
    have hx := h (x none) (fun k => x (some k))
    simp only [L, map_sum, map_mul, map_add, map_pow, map_natCast, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    simpa only [mul_comm] using hx
  have := congrArg (MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o ε u)) hPQ
  simpa only [L, map_sum, map_mul, map_add, map_pow, map_natCast, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Option.elim] using this
