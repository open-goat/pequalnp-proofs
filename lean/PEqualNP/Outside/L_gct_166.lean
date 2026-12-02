import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_166

lemma one_mem_span (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ)
    (hq : 1 ≤ q) (hs : ∑ j, g j = MvPolynomial.C (q : ℂ)) :
    (1 : MvPolynomial (Fin d) ℂ) ∈ Submodule.span ℂ (Set.range g) := by
  let V := Submodule.span ℂ (Set.range g)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hsum : MvPolynomial.C (q : ℂ) ∈ V := by
    rw [← hs]
    exact V.sum_mem fun j _ => Submodule.subset_span ⟨j, rfl⟩
  have hsmul := V.smul_mem (q : ℂ)⁻¹ hsum
  rw [MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hq0, map_one] at hsmul
  exact hsmul

lemma centered_span_finrank_add_one_le
    (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ)
    (hq : 1 ≤ q)
    (hc : ∀ j, MvPolynomial.constantCoeff (g j) = 1)
    (hs : ∑ j, g j = MvPolynomial.C (q : ℂ)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun j => g j - 1)) + 1 ≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range g)) := by
  classical
  let V := Submodule.span ℂ (Set.range g)
  let W := Submodule.span ℂ (Set.range fun j => g j - 1)
  letI : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  letI : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range fun j => g j - 1)
  have hone : (1 : MvPolynomial (Fin d) ℂ) ∈ V := one_mem_span d q g hq hs
  have hWV : W ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact V.sub_mem (Submodule.subset_span (Set.mem_range_self j)) hone
  have hzero : ∀ p ∈ W, MvPolynomial.constantCoeff p = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
        rcases hp with ⟨j, rfl⟩
        simp [map_sub, hc j]
    | zero => simp
    | add x y hx hy ihx ihy => simp [map_add, ihx, ihy]
    | smul a x hx ih => simp [MvPolynomial.constantCoeff_smul, ih]
  have hstrict : W < V := by
    refine lt_of_le_of_ne hWV ?_
    intro heq
    have hz := hzero 1 (heq.symm ▸ hone)
    simpa using hz
  exact Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt hstrict)

lemma exists_ideal_generators_card_finrank
    (d q : ℕ) (f : Fin q → MvPolynomial (Fin d) ℂ) :
    ∃ s : Finset (MvPolynomial (Fin d) ℂ),
      Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range f) ∧
      s.card = Module.finrank ℂ (Submodule.span ℂ (Set.range f)) := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range f)
  have hbfinite : b.Finite := (Set.finite_range f).subset hb
  have hclosure (t : Set (MvPolynomial (Fin d) ℂ)) :
      Submodule.span ℂ t ≤ (Ideal.span t).restrictScalars ℂ :=
    Submodule.span_le.mpr (fun _ hx => Ideal.subset_span hx)
  have hideal : Ideal.span b = Ideal.span (Set.range f) := by
    apply le_antisymm
    · exact Ideal.span_mono hb
    · apply Ideal.span_le.mpr
      intro p hp
      have hp' : p ∈ Submodule.span ℂ b := by
        rw [hspan]
        exact Submodule.subset_span hp
      exact hclosure b hp'
  have hdim : Module.finrank ℂ (Submodule.span ℂ b) = b.ncard :=
    finrank_span_set_eq_ncard (show LinearIndepOn ℂ id b from hli)
  rw [hspan] at hdim
  refine ⟨hbfinite.toFinset, ?_, ?_⟩
  · simpa only [hbfinite.coe_toFinset] using hideal
  · exact (Set.ncard_eq_toFinset_card b hbfinite).symm.trans hdim.symm

end PEqualNP.Outside.L_gct_166

theorem PEqualNP.Outside.L_gct_166 :
    ∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q →
    (∀ j, MvPolynomial.constantCoeff (g j) = 1) →
    ∑ j, g j = MvPolynomial.C (q : ℂ) →
    ∃ s : Finset (MvPolynomial (Fin d) ℂ),
      Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) =
        Ideal.span (Set.range fun j => g j - 1) ∧
      s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g)) := by
  intro d q g hq hc hs
  obtain ⟨s, hideal, hcard⟩ :=
    PEqualNP.Outside.L_gct_166.exists_ideal_generators_card_finrank d q (fun j => g j - 1)
  refine ⟨s, hideal, ?_⟩
  rw [hcard]
  exact PEqualNP.Outside.L_gct_166.centered_span_finrank_add_one_le d q g hq hc hs
