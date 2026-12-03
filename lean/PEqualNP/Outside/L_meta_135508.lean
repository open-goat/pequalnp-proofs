import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135508_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135508_aux

theorem PEqualNP.Outside.L_meta_135508 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8645836980036103404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135508_aux.witness (by decide +kernel)
