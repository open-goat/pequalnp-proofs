import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7592 : (∀ {R : Type} [CommRing R] (n m D : ℕ)
  (g : Fin n → MvPolynomial (Fin m) R)
  (p : MvPolynomial (Fin n) R),
  (∀ i : Fin n, (g i).totalDegree ≤ D) →
  (MvPolynomial.bind₁ g p).totalDegree ≤ D * p.totalDegree) := by
  intro R _ n m D g p hg
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hs' : s.degree ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
  calc (∑ i ∈ s.support, ((g i) ^ s i).totalDegree)
      ≤ ∑ i ∈ s.support, s i * D := Finset.sum_le_sum fun i _ =>
        (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ = D * s.degree := by
        rw [Finsupp.degree_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
    _ ≤ D * p.totalDegree := Nat.mul_le_mul_left _ hs'
