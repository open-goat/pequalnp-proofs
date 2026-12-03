import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: f1b8284e60e70cf4860944ea7ee4a4daa200b317, lean/PEqualNP/Outside/L_meta_131030.lean.
-- The gate list and output wire are from the posted desk sketch for this truth table.
theorem PEqualNP.Outside.L_meta_132373 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6003952860525032384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 6]⟩,
      ⟨.and, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [12]⟩,
      ⟨.and, [3, 11]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [9, 16]⟩,
      ⟨.and, [13, 17]⟩], 18⟩
    (by decide +kernel)
