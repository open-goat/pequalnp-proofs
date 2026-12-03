import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135285_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135285_aux

theorem PEqualNP.Outside.L_meta_135285 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659513689032357879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135285_aux.witness (by decide +kernel)
