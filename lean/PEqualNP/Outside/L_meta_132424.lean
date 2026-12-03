import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [13, 6]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132424_aux

theorem PEqualNP.Outside.L_meta_132424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18359148183358887253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132424_aux.witness (by decide +kernel)
