import PEqualNP.Defs

namespace PEqualNP.Outside

set_option synthInstance.maxSize 2048 in
theorem L_lib_7699 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 : Fin 3, (3 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ a ≠ x3 ∧ b ≠ x2 ∧ (keep = false ∨ x2 ≠ x3); ∀ a b : Fin 3, (fits true a b ↔ (383 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (128 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  decide

end PEqualNP.Outside
