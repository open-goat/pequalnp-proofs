import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: 8099c5836c4c0de634012ce4b568d38a0ec8c27e,
-- lean/PEqualNP/Outside/L_meta_131030.lean; witness from this statement's desk sketch.
theorem PEqualNP.Outside.L_meta_134802 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (580331327587156036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [6]⟩,
      ⟨.and, [3, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [4, 8]⟩,
      ⟨.or, [9, 11]⟩, ⟨.or, [10, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 16]⟩,
      ⟨.and, [12, 17]⟩], 18⟩
    (by decide +kernel)
