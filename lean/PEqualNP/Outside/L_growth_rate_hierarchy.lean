import Mathlib

theorem PEqualNP.Outside.L_growth_rate_hierarchy : () := by
  rfl

-- Ackermannian growth rate ordinal is ω^ω.
theorem ackermannianOrdinal : growthRateOrdinal GrowthRate.ackermannian = Ordinal.omega0 ^ Ordinal.omega0 := by rfl

-- Goodsteinian growth rate ordinal is ω^(ω^ω).
theorem goodsteinianOrdinal : growthRateOrdinal GrowthRate.goodsteinian = Ordinal.omega0 ^ Ordinal.omega0 ^ Ordinal.omega0 := by rfl

-- Busy Beaver ordinal is ω.
theorem busyBeaverOrdinal' : growthRateOrdinal GrowthRate.busyBeaver = Ordinal.omega0 := by rfl

-- Rayo ordinal is ω + 1.
theorem rayoOrdinal' : growthRateOrdinal GrowthRate.rayo = Ordinal.omega0 + 1 := by rfl
