import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_168_aux

theorem key {K : Type} [Field K] (O : ValuationSubring K) (x y : K) (h : x * y = 1)
    (hx : x ∈ O.nonunits) (hy : y ∈ O) : False := by
  have hlt : O.valuation x < 1 := (O.mem_nonunits_iff).1 hx
  have hle : O.valuation y ≤ 1 := (O.valuation_le_one_iff y).2 hy
  have h1 : O.valuation x * O.valuation y = 1 := by
    rw [← map_mul, h, map_one]
  have h2 : O.valuation x * O.valuation y ≤ O.valuation x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact absurd (lt_of_le_of_lt h2 hlt) (lt_irrefl 1)

end PEqualNP.Outside.L_gct_168_aux

theorem PEqualNP.Outside.L_gct_168 : (∀ (K : Type) [Field K] (O : ValuationSubring K) (a b c : K), a * b * c = 1 → (a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) → (a ∉ O ∨ b ∉ O ∨ c ∉ O)) := by
  intro K _ O a b c h hn
  by_contra hc
  push_neg at hc
  obtain ⟨ha, hb, hc'⟩ := hc
  rcases hn with h1 | h1 | h1
  · exact PEqualNP.Outside.L_gct_168_aux.key O a (b * c) (by rw [← mul_assoc]; exact h) h1 (mul_mem hb hc')
  · exact PEqualNP.Outside.L_gct_168_aux.key O b (a * c) (by rw [← h]; ring) h1 (mul_mem ha hc')
  · exact PEqualNP.Outside.L_gct_168_aux.key O c (a * b) (by rw [← h]; ring) h1 (mul_mem ha hb)
