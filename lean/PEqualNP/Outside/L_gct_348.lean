import Mathlib
import PEqualNP.Outside.L_gct_349
import PEqualNP.Outside.L_gct_350

namespace PEqualNP.Outside.L_gct_348

open Module

theorem red348
    (h349 : ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ),
      (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) →
      Module.finrank ℂ L = 6 →
      ∃ i : Fin 3, Module.finrank ℂ
        (L ⊓ ⨅ j : Fin 5, LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 × Fin 5 => ℂ) (i, j)) :
          Submodule ℂ (Fin 3 × Fin 5 → ℂ)) ≤ 3)
    (h350 : ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ),
      (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) →
      Module.finrank ℂ L = 6 →
      ∀ i : Fin 3, 3 < Module.finrank ℂ
        (L ⊓ ⨅ j : Fin 5, LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 × Fin 5 => ℂ) (i, j)) :
          Submodule ℂ (Fin 3 × Fin 5 → ℂ))) :
    ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ),
      (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) →
      Module.finrank ℂ L ≤ 5 := by
  intro L hL
  by_contra hlt
  have h6 : 6 ≤ finrank ℂ L := by omega
  let b := Module.finBasis ℂ L
  let v : Fin 6 → (Fin 3 × Fin 5 → ℂ) := fun k => (b (Fin.castLE h6 k) : Fin 3 × Fin 5 → ℂ)
  have hv : LinearIndependent ℂ v := by
    have h1 : LinearIndependent ℂ (b ∘ Fin.castLE h6) :=
      b.linearIndependent.comp _ (Fin.castLE_injective h6)
    exact h1.map' L.subtype (Submodule.ker_subtype L)
  let L' := Submodule.span ℂ (Set.range v)
  have hL'le : L' ≤ L := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (b (Fin.castLE h6 k)).2
  have hL'6 : finrank ℂ L' = 6 := by
    simpa using finrank_span_eq_card hv
  have hL' : ∀ t ∈ L', (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60 :=
    fun t ht => hL t (hL'le ht)
  obtain ⟨i, hi⟩ := h349 L' hL' hL'6
  have := h350 L' hL' hL'6 i
  omega

end PEqualNP.Outside.L_gct_348

theorem PEqualNP.Outside.L_gct_348 :
    ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ),
      (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) →
      Module.finrank ℂ L ≤ 5 :=
  PEqualNP.Outside.L_gct_348.red348 PEqualNP.Outside.L_gct_349 PEqualNP.Outside.L_gct_350
