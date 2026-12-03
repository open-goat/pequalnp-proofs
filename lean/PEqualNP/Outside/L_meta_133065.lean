import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133065_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133065_aux

theorem PEqualNP.Outside.L_meta_133065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629771803234593484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133065_aux.witness (by decide +kernel)
