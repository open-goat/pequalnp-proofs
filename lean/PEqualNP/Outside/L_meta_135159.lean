import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [15, 8]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135159_aux

theorem PEqualNP.Outside.L_meta_135159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7128847244201083008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135159_aux.witness (by decide +kernel)
