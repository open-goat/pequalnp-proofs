import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135298_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135298_aux

theorem PEqualNP.Outside.L_meta_135298 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915712618876936963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135298_aux.witness (by decide +kernel)
