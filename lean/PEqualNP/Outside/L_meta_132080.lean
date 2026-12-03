import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132080 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9800097724217016533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 3]⟩,
      ⟨.and, [4, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 5]⟩,
      ⟨.not, [10]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [14, 15]⟩,
      ⟨.and, [16, 17]⟩], 18⟩
    (by decide +kernel)
