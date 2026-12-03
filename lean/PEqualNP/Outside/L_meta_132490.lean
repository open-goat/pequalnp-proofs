import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132490_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132490_aux

theorem PEqualNP.Outside.L_meta_132490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940648722635025653 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132490_aux.witness (by decide +kernel)
