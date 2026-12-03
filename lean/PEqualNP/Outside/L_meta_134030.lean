import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134030_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134030_aux

theorem PEqualNP.Outside.L_meta_134030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5642459476910670076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134030_aux.witness (by decide +kernel)
