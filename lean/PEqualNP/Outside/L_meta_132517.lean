import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132517_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132517_aux

theorem PEqualNP.Outside.L_meta_132517 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67084498364202666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132517_aux.witness (by decide +kernel)
