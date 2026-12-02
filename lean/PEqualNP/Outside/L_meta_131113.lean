import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131113 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465801494785426773 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 3]⟩,
      ⟨.and, [1, 5]⟩,
      ⟨.or, [0, 4]⟩,
      ⟨.not, [8]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.not, [10]⟩,
      ⟨.and, [2, 5]⟩,
      ⟨.or, [7, 9]⟩,
      ⟨.and, [0, 3]⟩,
      ⟨.or, [12, 14]⟩,
      ⟨.or, [11, 15]⟩,
      ⟨.and, [13, 16]⟩], 17⟩
  decide +kernel
