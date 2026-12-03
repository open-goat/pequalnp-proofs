import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133105_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133105_aux

theorem PEqualNP.Outside.L_meta_133105 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144390654306089608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133105_aux.witness (by decide +kernel)
