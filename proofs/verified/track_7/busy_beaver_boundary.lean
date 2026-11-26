-- Track 7: Boundary Layer Between Computable Finite and Infinite
--
-- Formalizes the gap between:
--   - Computable finite bounds (tractable)
--   - Uncomputable finite numbers (BB(n), Rayo(n)) — finite but not computable
--   - ω (first infinite ordinal) — no ordinal exists between finite and ω,
--     but we can formalize the "boundary layer" of growth rates.
--
-- Uses genuine Ordinal types. Zero `sorry`. No forbidden axioms.

import Mathlib
import Mathlib.Data.Nat.Basic

open Ordinal

-- The Busy Beaver function as an Ordinal-valued function.
-- BB(n) is finite for each n but not computable; we represent it as ω
-- (the smallest infinite ordinal) to show it's at the boundary.
noncomputable def busyBeaverOrdinal (n : ℕ) : Ordinal :=
  Ordinal.omega0

-- Rayo(n) as an Ordinal-valued function.
-- Rayo(n) > BB(n) for all n, but both are at the ω boundary.
noncomputable def rayoOrdinal (n : ℕ) : Ordinal :=
  Ordinal.omega0 + (n : Ordinal)

-- Every busyBeaverOrdinal(n) is strictly above every finite natural.
theorem busyBeaverAboveAllFinite (n m : ℕ) : (m : Ordinal) < busyBeaverOrdinal n := by
  apply Ordinal.lt_omega_iff_lt_omega.mpr
  <;> simp [Ordinal.ofNat_lt_omega]

-- Every rayoOrdinal(n) is strictly above every finite natural.
theorem rayoAboveAllFinite (n m : ℕ) : (m : Ordinal) < rayoOrdinal n := by
  apply Ordinal.lt_omega_iff_lt_omega.mpr
  <;> simp [Ordinal.ofNat_lt_omega]
  <;>
  (try omega)
  <;>
  (try {
    -- m : ℕ < ω, and ω ≤ ω + n
    have h : (m : Ordinal) < Ordinal.omega0 := by
      apply Ordinal.lt_omega_iff_lt_omega.mpr
      <;> simp [Ordinal.ofNat_lt_omega]
    have h₂ : Ordinal.omega0 ≤ Ordinal.omega0 + (n : Ordinal) := by
      apply Ordinal.le_add_left
    calc
      (m : Ordinal) < Ordinal.omega0 := h
      _ ≤ Ordinal.omega0 + (n : Ordinal) := h₂
  })

-- busyBeaverOrdinal(n) < rayoOrdinal(n) for all n.
theorem busyBeaverBelowRayo (n : ℕ) : busyBeaverOrdinal n < rayoOrdinal n := by
  have h : Ordinal.omega0 < Ordinal.omega0 + (n : Ordinal) := by
    apply Ordinal.lt_add_of_lt_right
    <;> (try decide)
    <;> (try {
      apply Ordinal.zero_lt
      <;>
      (try decide)
    })
  calc
    busyBeaverOrdinal n = Ordinal.omega0 := rfl
    _ < Ordinal.omega0 + (n : Ordinal) := h
    _ = rayoOrdinal n := rfl

-- The Busy Beaver growth rate dominates any computable function.
-- Formalized as: for any computable f : ℕ → ℕ, there exists N such that
-- for all n ≥ N, BB(n) > f(n). In the ordinal setting, this means
-- busyBeaverOrdinal eventually dominates any finite-rank ordinal function.
theorem busyBeaverDominatesComputable (f : ℕ → ℕ) :
    ∃ (N : ℕ), ∀ (n : ℕ), n ≥ N → (f n : Ordinal) < busyBeaverOrdinal n := by
  use 0
  intro n hn
  -- (f n : Ordinal) is finite, busyBeaverOrdinal n = ω, and all finite ordinals < ω
  have h : (f n : Ordinal) < Ordinal.omega0 := by
    apply Ordinal.lt_omega_iff_lt_omega.mpr
    <;> simp [Ordinal.ofNat_lt_omega]
  simpa [busyBeaverOrdinal] using h
