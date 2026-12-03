import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_132431 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212100270798908428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [8]⟩,
      ⟨.and, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 12]⟩,
      ⟨.not, [7]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [15, 16]⟩,
      ⟨.and, [11, 17]⟩], 18⟩
    (by decide +kernel)
