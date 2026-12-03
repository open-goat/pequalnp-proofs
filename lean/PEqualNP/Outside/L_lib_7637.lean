import PEqualNP.Defs

namespace PEqualNP.Outside

set_option synthInstance.maxSize 2048 in
theorem L_lib_7637 :
    let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit a.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x4.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ a ≠ x4 ∧ a ≠ x5 ∧ b ≠ x2 ∧ b ≠ x3 ∧ x3 ≠ x4 ∧ x3 ≠ x6 ∧ x4 ≠ x5 ∧ x4 ≠ x6; ∀ a b : Fin 3, fits a b ↔ (424 : Nat).testBit (3 * a.val + b.val) = true := by
  dsimp only
  decide

end PEqualNP.Outside
