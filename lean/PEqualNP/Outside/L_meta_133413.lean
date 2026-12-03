import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133413_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [15, 12]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_133413_aux

theorem PEqualNP.Outside.L_meta_133413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70988864653115306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133413_aux.witness (by decide +kernel)
