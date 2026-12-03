import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7676 :
  let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (3 : Nat).testBit a.val = true ∧ (5 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ a ≠ x4 ∧ b ≠ x2 ∧ (keep = false ∨ b ≠ x3) ∧ x2 ≠ x4; ∀ a b : Fin 3, (fits true a b ↔ (5 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (8 : Nat).testBit (3 * a.val + b.val) = true) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel
