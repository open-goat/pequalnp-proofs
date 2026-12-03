import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134591_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134591_aux

theorem PEqualNP.Outside.L_meta_134591 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12656527847751759671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134591_aux.witness (by decide +kernel)
