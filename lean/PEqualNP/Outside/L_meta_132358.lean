import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern from 20d97b1b3b335727296c10a344c4493420a997ec, lean/PEqualNP/Outside/L_meta_131030.lean.
-- The gate list and output wire are those of the posted witness.
theorem PEqualNP.Outside.L_meta_132358 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16933534598556730306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [0, 6]⟩,
      ⟨.or, [3, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 11]⟩,
      ⟨.not, [6]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [10, 16]⟩,
      ⟨.or, [15, 17]⟩], 18⟩
    (by decide +kernel)
