import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131703 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360011773710616776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩,
      ⟨.or, [5, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [1, 11]⟩,
      ⟨.or, [9, 13]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [14, 16]⟩,
      ⟨.and, [6, 17]⟩], 18⟩
    (by decide +kernel)
