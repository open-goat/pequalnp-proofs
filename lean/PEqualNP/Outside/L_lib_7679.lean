import Mathlib

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_7679 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (6 : Nat).testBit b.val = true ∧ (3 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x4.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ a ≠ x5 ∧ b ≠ x2 ∧ b ≠ x3 ∧ b ≠ x4 ∧ b ≠ x5 ∧ x2 ≠ x3 ∧ (keep = false ∨ x2 ≠ x4); ∀ a b : Fin 3, (fits true a b ↔ (36 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (128 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp (config := { decide := true }) [Fin.exists_fin_succ, Fin.exists_fin_zero]
