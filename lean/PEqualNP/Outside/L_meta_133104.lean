import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133104_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133104_aux

theorem PEqualNP.Outside.L_meta_133104 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9624057716969243904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133104_aux.witness (by decide +kernel)
