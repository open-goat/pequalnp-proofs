import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: aca341c35afd9eeaaee1ca983365dd15e603f18b, lean/PEqualNP/Outside/L_meta_131030.lean.
-- The circuit and output wire are those of this assignment.
theorem PEqualNP.Outside.L_meta_132502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084821099004318976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 7]⟩,
      ⟨.and, [5, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 11]⟩, ⟨.not, [8]⟩,
      ⟨.and, [4, 6]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
    (by decide +kernel)
