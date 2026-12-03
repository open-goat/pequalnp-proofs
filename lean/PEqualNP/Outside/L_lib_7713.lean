import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2048 in
theorem PEqualNP.Outside.L_lib_7713 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (5 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x5.val = true ∧ (3 : Nat).testBit x6.val = true ∧ (keep = false ∨ a ≠ b) ∧ a ≠ x3 ∧ a ≠ x5 ∧ a ≠ x6 ∧ b ≠ x2 ∧ b ≠ x4 ∧ x2 ≠ x5 ∧ x3 ≠ x4 ∧ x3 ≠ x6; ∀ a b : Fin 3, (fits true a b ↔ (206 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (273 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide
