import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Uses the column replay pattern in lean/PEqualNP/Outside/L_meta_131030.lean
-- at b9a8f60afea75155c30c7df121585fe9740f2e5f, with the posted thirteen gates.
theorem PEqualNP.Outside.L_meta_132437 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15693060911188866042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩,
       ⟨.or, [1, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 2]⟩,
       ⟨.and, [3, 11]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩,
       ⟨.or, [12, 17]⟩], 18⟩
    (by decide +kernel)
