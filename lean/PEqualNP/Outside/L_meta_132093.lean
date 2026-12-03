import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16197416821173517307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩,
      ⟨.and, [2, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [1, 6]⟩,
      ⟨.not, [8]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
