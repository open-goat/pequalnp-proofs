import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134611_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [15, 4]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134611_aux

theorem PEqualNP.Outside.L_meta_134611 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (51508815836151550 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134611_aux.witness (by decide +kernel)
