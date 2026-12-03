import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133442_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133442_aux

theorem PEqualNP.Outside.L_meta_133442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1322749327408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133442_aux.witness (by decide +kernel)
