import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132405_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132405_aux

theorem PEqualNP.Outside.L_meta_132405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12460524401540728695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132405_aux.witness (by decide +kernel)
