import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133114_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [16, 9]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133114_aux

theorem PEqualNP.Outside.L_meta_133114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11595338482435735744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133114_aux.witness (by decide +kernel)
