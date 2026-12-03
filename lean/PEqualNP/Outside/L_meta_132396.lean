import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Column replay pattern from f77730457535ed70169c492b8a287dfb53ac1273,
-- lean/PEqualNP/Outside/L_meta_131030.lean, with the assigned circuit.
theorem PEqualNP.Outside.L_meta_132396 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5905082448305848320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [1, 5]⟩,
      ⟨.and, [0, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [9]⟩,
      ⟨.or, [7, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [11, 16]⟩,
      ⟨.and, [14, 17]⟩], 18⟩
    (by decide +kernel)
