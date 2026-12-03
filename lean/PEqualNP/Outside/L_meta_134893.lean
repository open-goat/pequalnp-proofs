import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134893_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134893_aux

theorem PEqualNP.Outside.L_meta_134893 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974429023150791539 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134893_aux.witness (by decide +kernel)
