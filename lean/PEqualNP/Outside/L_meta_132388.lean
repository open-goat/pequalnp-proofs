import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132388 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557313645960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 4]⟩,
      ⟨.or, [5, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [2, 4]⟩,
      ⟨.or, [5, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [13]⟩,
      ⟨.and, [7, 14]⟩, ⟨.not, [9]⟩, ⟨.or, [15, 16]⟩,
      ⟨.and, [10, 17]⟩], 18⟩
    (by decide +kernel)
