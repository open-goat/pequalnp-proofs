import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite

theorem PEqualNP.Outside.L_gct_165 : (∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ), (∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S), ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3) := by
  intro d q l h S _ _ ε u
  let P : MvPolynomial (Option (Fin d)) ℂ :=
    ∑ j : Fin q,
      (MvPolynomial.X none + ∑ k : Fin d, MvPolynomial.C (l k (0, j)) * MvPolynomial.X (some k)) *
      (MvPolynomial.X none + ∑ k : Fin d, MvPolynomial.C (l k (1, j)) * MvPolynomial.X (some k)) *
      (MvPolynomial.X none + ∑ k : Fin d, MvPolynomial.C (l k (2, j)) * MvPolynomial.X (some k))
  let Q : MvPolynomial (Option (Fin d)) ℂ :=
    MvPolynomial.C (q : ℂ) * MvPolynomial.X none ^ 3
  have hPQ : P = Q := by
    apply MvPolynomial.funext
    intro f
    have hf := h (f none) (fun k => f (some k))
    simpa [P, Q, map_sum, map_mul, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_comm] using hf
  have hS := congrArg (MvPolynomial.aeval (Option.elim' ε u)) hPQ
  simpa [P, Q, map_sum, map_mul, map_add, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_natCast] using hS
