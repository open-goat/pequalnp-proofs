import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133432_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.and, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_133432_aux

theorem PEqualNP.Outside.L_meta_133432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1069615505705098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133432_aux.witness (by decide +kernel)
