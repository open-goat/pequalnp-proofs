import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135268_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 4]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135268_aux

theorem PEqualNP.Outside.L_meta_135268 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872223699864390432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135268_aux.witness (by decide +kernel)
