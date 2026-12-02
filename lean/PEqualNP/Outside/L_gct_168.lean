import Mathlib.RingTheory.Valuation.ValuationSubring
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_168 : (∀ (K : Type) [Field K] (O : ValuationSubring K) (a b c : K), a * b * c = 1 → (a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) → (a ∉ O ∨ b ∉ O ∨ c ∉ O)) := by
  intro K _ O a b c habc hnon
  by_contra h
  simp only [not_or, not_not] at h
  rcases h with ⟨ha, hb, hc⟩
  rcases hnon with hna | hnb | hnc
  · rcases O.mem_nonunits_iff_or.mp hna with rfl | hinv
    · simp at habc
    · have hi : a⁻¹ = b * c := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, habc])
      exact hinv (hi ▸ mul_mem hb hc)
  · rcases O.mem_nonunits_iff_or.mp hnb with rfl | hinv
    · simp at habc
    · have hi : b⁻¹ = a * c := inv_eq_of_mul_eq_one_right (by rw [mul_left_comm, ← mul_assoc, habc])
      exact hinv (hi ▸ mul_mem ha hc)
  · rcases O.mem_nonunits_iff_or.mp hnc with rfl | hinv
    · simp at habc
    · have hi : c⁻¹ = a * b := inv_eq_of_mul_eq_one_left habc
      exact hinv (hi ▸ mul_mem ha hb)
