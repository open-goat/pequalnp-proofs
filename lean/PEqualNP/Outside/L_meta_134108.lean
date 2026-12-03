import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134108_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134108_aux

theorem PEqualNP.Outside.L_meta_134108 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (936411038993015008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134108_aux.witness (by decide +kernel)
