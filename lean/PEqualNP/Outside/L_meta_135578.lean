import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135578 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207380904809374991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 3]⟩,
      ⟨.or, [6, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 10]⟩,
      ⟨.not, [6]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩,
      ⟨.or, [13, 14]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
