import Mathlib

theorem PEqualNP.Outside.L_lib_7692 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit a.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ (keep = false ∨ a ≠ b) ∧ a ≠ x5 ∧ b ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x6 ∧ x3 ≠ x4 ∧ x5 ≠ x6; ∀ a b : Fin 3, (fits true a b ↔ (46 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (17 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp +decide [Fin.exists_fin_succ, Fin.exists_fin_zero]
