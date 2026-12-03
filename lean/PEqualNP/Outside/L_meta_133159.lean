import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133159_aux

theorem PEqualNP.Outside.L_meta_133159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699767122994601566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133159_aux.witness (by decide +kernel)
