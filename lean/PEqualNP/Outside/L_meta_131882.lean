import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: lean/PEqualNP/Outside/L_meta_131030.lean at
-- 55bd63652e823e74f1bb83bf31f42b6e59e39c57, with the posted witness.
theorem PEqualNP.Outside.L_meta_131882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9847966112567503616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [8]⟩,
      ⟨.and, [6, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩,
      ⟨.or, [11, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
