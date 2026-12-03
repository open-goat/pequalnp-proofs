import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7712 :
  let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (5 : Nat).testBit b.val = true ∧ (3 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x5.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ a ≠ x3 ∧ (keep = false ∨ b ≠ x2) ∧ x2 ≠ x3 ∧ x2 ≠ x5 ∧ x3 ≠ x4 ∧ x4 ≠ x5; ∀ a b : Fin 3, (fits true a b ↔ (36 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (72 : Nat).testBit (3 * a.val + b.val) = true) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel
