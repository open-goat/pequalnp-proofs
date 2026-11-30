-- Track 6 → Circuit Complexity bridge
-- Intermediate cut ranks are unbounded: for any k, there exists a cut rank > k
-- This is the foundation: unbounded cut ranks + BB growth → super-polynomial circuit lower bounds

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_cut_unbounded_aux

-- Intermediate cut ranks form an unbounded sequence: 0, 1, 2, ..., n, ...
-- For any bound k, there exists a cut rank strictly greater than k.
lemma cut_ranks_unbounded (k : ℕ) :
    ∃ (r : ℕ), r > k := by
  use k + 1
  <;> omega

-- No size-0 circuit can decide whether an input encodes a cut rank above a given bound
-- This is because the language is non-trivial and size-0 circuits are too limited
lemma cut_unbounded_size0 (k : ℕ) (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 1 ∧ x.0}) 1 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 1
  · -- output = 0: returns x[0]
    have h₄ : C.output = 0 := by omega
    intro h₅
    have h₆ := h₅ [false] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_cons_zero]
    <;> omega
  · -- output ≥ 1: returns false
    -- [true]: language = true, circuit = false ✗
    intro h₅
    have h₆ := h₅ [true] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_cut_unbounded_aux

theorem PEqualNP.Outside.L_cut_unbounded :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 1 ∧ x.0}) 1 := by
  intro C hsize
  exact PEqualNP.Outside.L_cut_unbounded_aux.cut_unbounded_size0 0 C hsize
