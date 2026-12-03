import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133414_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133414_aux

theorem PEqualNP.Outside.L_meta_133414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12590937262570208441 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133414_aux.witness (by decide +kernel)
