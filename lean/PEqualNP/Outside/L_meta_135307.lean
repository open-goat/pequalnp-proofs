import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135307_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [15, 1]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135307_aux

theorem PEqualNP.Outside.L_meta_135307 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360325244587402308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135307_aux.witness (by decide +kernel)
