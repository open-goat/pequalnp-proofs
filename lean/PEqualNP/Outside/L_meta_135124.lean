import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135124_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135124_aux

theorem PEqualNP.Outside.L_meta_135124 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216791810562521800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135124_aux.witness (by decide +kernel)
