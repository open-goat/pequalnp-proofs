import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_165 : (∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ), (∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S), ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3) := by
  intro d q l h S _ _ ε u
  classical
  let lin : Fin 3 → Fin q → MvPolynomial (Option (Fin d)) ℂ := fun r j =>
    MvPolynomial.X none + ∑ k, MvPolynomial.C (l k (r, j)) * MvPolynomial.X (some k)
  let P : MvPolynomial (Option (Fin d)) ℂ := ∑ j, lin 0 j * lin 1 j * lin 2 j
  let Q : MvPolynomial (Option (Fin d)) ℂ := (q : MvPolynomial (Option (Fin d)) ℂ) * MvPolynomial.X none ^ 3
  have hPQ : P = Q := by
    apply MvPolynomial.funext
    intro x
    have hx := h (x none) (fun k => x (some k))
    simp only [P, Q, lin, map_sum, map_mul, map_add, map_pow, map_natCast,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
    simpa only [mul_comm (x (some _))] using hx
  have hS := congrArg (MvPolynomial.aeval (fun o : Option (Fin d) => Option.elim o ε u)) hPQ
  simpa only [P, Q, lin, map_sum, map_mul, map_add, map_pow, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, Option.elim] using hS
