import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134805_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134805_aux

theorem PEqualNP.Outside.L_meta_134805 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4965832298206342656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134805_aux.witness (by decide +kernel)
