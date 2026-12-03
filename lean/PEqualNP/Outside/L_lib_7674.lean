import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7674 :
  let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (6 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ (3 : Nat).testBit x5.val = true ∧ (keep = false ∨ a ≠ b) ∧ a ≠ x2 ∧ a ≠ x5 ∧ b ≠ x3 ∧ b ≠ x5 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4; ∀ a b : Fin 3, (fits true a b ↔ (164 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (16 : Nat).testBit (3 * a.val + b.val) = true) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel
