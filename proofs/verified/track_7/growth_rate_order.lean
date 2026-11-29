-- Track 7: Elementary growth rate is below Ackermannian.
-- Zero `sorry`. No forbidden axioms.

import Mathlib
open Ordinal

inductive GrowthRate where
  | elementary
  | ackermannian
  | goodsteinian
  | busyBeaver
  | rayo

def growthRateOrdinal (r : GrowthRate) : Ordinal :=
  match r with
  | GrowthRate.elementary => Ordinal.one
  | GrowthRate.ackermannian => Ordinal.omega0
  | GrowthRate.goodsteinian => Ordinal.omega0 ^ Ordinal.omega0
  | GrowthRate.busyBeaver => Ordinal.omega0
  | GrowthRate.rayo => Ordinal.omega0 + 1

-- Elementary ordinal is less than Ackermannian ordinal.
theorem elementary_less_ackermannian :
    growthRateOrdinal GrowthRate.elementary < growthRateOrdinal GrowthRate.ackermannian := by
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
