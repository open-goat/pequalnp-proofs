import Mathlib

namespace PEqualNP.Outside.L_gct_168

lemma not_nonunit {K : Type} [Field K] (O : ValuationSubring K)
    (x y : K) (hy : y ∈ O) (hxy : x * y = 1) : x ∉ O.nonunits := by
  have hx : x ≠ 0 := by
    intro hx
    simp [hx] at hxy
  have hi : x⁻¹ = y := by
    calc
      x⁻¹ = x⁻¹ * (x * y) := by rw [hxy, mul_one]
      _ = y := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  rw [O.mem_nonunits_iff_or]
  rintro (hz | hn)
  · exact hx hz
  · exact hn (by simpa only [hi] using hy)
end PEqualNP.Outside.L_gct_168

theorem PEqualNP.Outside.L_gct_168 : ∀ (K : Type) [Field K] (O : ValuationSubring K) (a b c : K), a * b * c = 1 → (a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) → (a ∉ O ∨ b ∉ O ∨ c ∉ O) := by
  intro K inst O a b c habc hn
  by_contra hout
  push_neg at hout
  obtain ⟨ha, hb, hc⟩ := hout
  rcases hn with hn | hn | hn
  · exact L_gct_168.not_nonunit O a (b * c) (mul_mem hb hc)
      (by simpa only [mul_assoc] using habc) hn
  · exact L_gct_168.not_nonunit O b (a * c) (mul_mem ha hc)
      (by calc b * (a * c) = a * b * c := by ring
               _ = 1 := habc) hn
  · exact L_gct_168.not_nonunit O c (a * b) (mul_mem ha hb)
      (by calc c * (a * b) = a * b * c := by ring
               _ = 1 := habc) hn
