import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135301_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [14, 0]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135301_aux

theorem PEqualNP.Outside.L_meta_135301 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12292875422766407455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135301_aux.witness (by decide +kernel)
