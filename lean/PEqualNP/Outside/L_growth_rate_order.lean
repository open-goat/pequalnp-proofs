import Mathlib

theorem PEqualNP.Outside.L_growth_rate_order : () := by
  norm_num [growthRateOrdinal]
  <;>
  (try omega) <;>
  (try
    {
      have h : Ordinal.one < Ordinal.omega0 := by
        apply Ordinal.lt_omega
        <;> norm_num
      exact h
    })
