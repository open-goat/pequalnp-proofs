import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132455_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [11, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132455_aux

theorem PEqualNP.Outside.L_meta_132455 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11815193401819112320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132455_aux.witness (by decide +kernel)
