import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: 39d00385002561aacec23c3a8b42f0b3c7dde568, lean/PEqualNP/Outside/L_meta_131030.lean.
-- The circuit and bound are those for the present truth table.
theorem PEqualNP.Outside.L_meta_132081 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653236207982878754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 6]⟩,
      ⟨.or, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [5, 10]⟩,
      ⟨.not, [6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [7, 16]⟩,
      ⟨.and, [9, 17]⟩], 18⟩
    (by decide +kernel)
