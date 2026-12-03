import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135537 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72605013422235872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩,
      ⟨.or, [4, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩,
      ⟨.and, [7, 8]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 11]⟩,
      ⟨.or, [2, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
