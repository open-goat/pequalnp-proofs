import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: c92440988fc31cb13e0fe948f1ef8fa2195913be,
-- lean/PEqualNP/Outside/L_meta_131030.lean. Uses this statement's circuit.
theorem PEqualNP.Outside.L_meta_131984 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12313479944081702852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [8]⟩,
      ⟨.and, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [1, 10]⟩,
      ⟨.or, [9, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [11, 14]⟩,
      ⟨.or, [16, 17]⟩], 18⟩
    (by decide +kernel)
