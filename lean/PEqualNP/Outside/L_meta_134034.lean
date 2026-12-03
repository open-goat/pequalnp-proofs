import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134034_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [16, 13]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134034_aux

theorem PEqualNP.Outside.L_meta_134034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4606900575309724320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134034_aux.witness (by decide +kernel)
