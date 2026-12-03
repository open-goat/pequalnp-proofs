import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132354 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339246368429149967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 3]⟩,
      ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [2, 6]⟩,
      ⟨.not, [6]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 5]⟩,
      ⟨.and, [8, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 15]⟩,
      ⟨.or, [16, 17]⟩], 18⟩
    (by decide +kernel)
