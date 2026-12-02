import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7401 : (∀ (k : ℕ) (c₀ c : Fin k → Fin 3),
  (∃ cR : Fin 3 → Fin 3,
    (∀ x y : Fin 3, x ≠ y → cR x ≠ cR y) ∧
    (∀ (t : Fin k) (x : Fin 3), x ≠ c₀ t → c t ≠ cR x)) ↔
  (∃ σ : Equiv.Perm (Fin 3), ∀ t : Fin k, c t = σ (c₀ t))) := by
  intro k c₀ c
  constructor
  · rintro ⟨cR, hinj, havoid⟩
    have hInj : Function.Injective cR := by
      intro x y hxy
      by_contra hne
      exact hinj x y hne hxy
    have hBij : Function.Bijective cR := Finite.injective_iff_bijective.mp hInj
    refine ⟨Equiv.ofBijective cR hBij, ?_⟩
    intro t
    obtain ⟨x, hx⟩ := hBij.2 (c t)
    by_cases hxeq : x = c₀ t
    · subst hxeq
      exact hx.symm
    · exact absurd hx.symm (havoid t x hxeq)
  · rintro ⟨σ, hc⟩
    refine ⟨σ, ?_, ?_⟩
    · intro x y hxy hEq
      exact hxy (σ.injective hEq)
    · intro t x hne hEq
      rw [hc t] at hEq
      exact hne (σ.injective hEq).symm
