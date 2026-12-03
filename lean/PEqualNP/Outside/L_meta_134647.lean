import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134647_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134647_aux

theorem PEqualNP.Outside.L_meta_134647 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974291047339724542 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134647_aux.witness (by decide +kernel)
