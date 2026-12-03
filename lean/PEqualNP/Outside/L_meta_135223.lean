import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135223_aux

theorem PEqualNP.Outside.L_meta_135223 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15983799681163526143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135223_aux.witness (by decide +kernel)
