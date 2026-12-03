import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7656 :
  let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (5 : Nat).testBit a.val = true ∧ (3 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x2 ∧ b ≠ x4 ∧ (keep = false ∨ x2 ≠ x3) ∧ x2 ≠ x4; ∀ a b : Fin 3, (fits true a b ↔ (325 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (128 : Nat).testBit (3 * a.val + b.val) = true) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel
