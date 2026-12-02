import Mathlib

open scoped BigOperators

set_option maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_gct_165 :
    ∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ),
      (∀ (ε : ℂ) (u : Fin d → ℂ),
        ∑ j, (ε + ∑ k, u k * l k (0, j)) *
          (ε + ∑ k, u k * l k (1, j)) *
          (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) →
      ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S),
        ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) *
          (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) *
          (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3 := by
  classical
  intro d q l h S _ _ ε u
  let P : MvPolynomial (Option (Fin d)) ℂ :=
    ∑ j : Fin q,
      (MvPolynomial.X none + ∑ k : Fin d, MvPolynomial.C (l k (0, j)) *
        MvPolynomial.X (some k)) *
      (MvPolynomial.X none + ∑ k : Fin d, MvPolynomial.C (l k (1, j)) *
        MvPolynomial.X (some k)) *
      (MvPolynomial.X none + ∑ k : Fin d, MvPolynomial.C (l k (2, j)) *
        MvPolynomial.X (some k))
  have hp : P = MvPolynomial.C (q : ℂ) * MvPolynomial.X none ^ 3 := by
    apply MvPolynomial.funext
    intro x
    simpa [P, mul_comm] using h (x none) (fun k => x (some k))
  let v : Option (Fin d) → S := fun i => Option.elim i ε u
  have hv := congrArg (MvPolynomial.eval₂Hom (algebraMap ℂ S) v) hp
  simpa [P, v] using hv
