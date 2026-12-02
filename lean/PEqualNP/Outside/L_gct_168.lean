import Mathlib

namespace PEqualNP.Outside.L_gct_168

lemma not_all_in (K : Type) [Field K] (O : ValuationSubring K) (a b c : K)
    (hprod : a * b * c = 1) (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O) :
    a ∉ O.nonunits := by
  intro ha_non
  rw [O.mem_nonunits_iff_or] at ha_non
  rcases ha_non with ha0 | hainv
  · subst a
    norm_num at hprod
  · have ha_ne : a ≠ 0 := by
      intro hz
      subst a
      norm_num at hprod
    have hbc : b * c = a⁻¹ := by
      apply mul_left_cancel₀ ha_ne
      calc
        a * (b * c) = a * b * c := by rw [mul_assoc]
        _ = 1 := hprod
        _ = a * a⁻¹ := by rw [mul_inv_cancel₀ ha_ne]
    have hbc_mem : b * c ∈ O := O.mul_mem b c hb hc
    exact hainv (by simpa [hbc] using hbc_mem)

end PEqualNP.Outside.L_gct_168

open PEqualNP.Outside.L_gct_168

theorem PEqualNP.Outside.L_gct_168 {K : Type} [Field K] (O : ValuationSubring K) (a b c : K) :
    a * b * c = 1 → (a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) → (a ∉ O ∨ b ∉ O ∨ c ∉ O) := by
  intro hprod hnon
  rcases hnon with ha | hb | hc
  · by_contra h
    push Not at h
    rcases h with ⟨haO, hbO, hcO⟩
    exact (not_all_in K O a b c hprod haO hbO hcO) ha
  · by_contra h
    push Not at h
    rcases h with ⟨haO, hbO, hcO⟩
    have hprod' : b * a * c = 1 := by simpa [mul_assoc, mul_comm, mul_left_comm] using hprod
    exact (not_all_in K O b a c hprod' hbO haO hcO) hb
  · by_contra h
    push Not at h
    rcases h with ⟨haO, hbO, hcO⟩
    have hprod' : c * b * a = 1 := by simpa [mul_assoc, mul_comm, mul_left_comm] using hprod
    exact (not_all_in K O c b a hprod' hcO hbO haO) hc
