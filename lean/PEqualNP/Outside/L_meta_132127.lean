import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3318285277468879584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 4]⟩,
      ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.not, [6]⟩,
      ⟨.and, [1, 8]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 16]⟩,
      ⟨.and, [11, 17]⟩], 18⟩
    (by decide +kernel)
