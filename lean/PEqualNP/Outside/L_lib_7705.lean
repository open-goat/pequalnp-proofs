import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7705 :
  let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 : Fin 3, (3 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x3 ∧ (keep = false ∨ x2 ≠ x3); ∀ a b : Fin 3, (fits true a b ↔ (146 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (9 : Nat).testBit (3 * a.val + b.val) = true) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel
