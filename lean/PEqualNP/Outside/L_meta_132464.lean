import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132464_aux

theorem PEqualNP.Outside.L_meta_132464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3084117798659094664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132464_aux.witness (by decide +kernel)
