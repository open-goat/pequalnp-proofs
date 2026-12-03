import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134544_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134544_aux

theorem PEqualNP.Outside.L_meta_134544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18277862401932526591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134544_aux.witness (by decide +kernel)
