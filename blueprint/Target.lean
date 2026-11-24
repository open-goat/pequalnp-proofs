-- Canonical Collatz target definitions (read-only for the 30B leaf-node worker).
-- DO NOT MODIFY THIS FILE.
--
-- This locks the theorem statement that every track ultimately aims to prove:
--   CollatzReachesOne : ∀ n : ℕ, ∃ k : ℕ, collatzIter k n = 1
--
-- The step function uses the standard (non-accelerated) Collatz map:
--   n ↦ n/2        if n even
--   n ↦ 3n + 1     if n odd

import Mathlib

def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

def CollatzReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, collatzIter k n = 1
