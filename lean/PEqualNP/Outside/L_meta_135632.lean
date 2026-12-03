import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135632_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135632_aux

theorem PEqualNP.Outside.L_meta_135632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3963228137490887418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135632_aux.witness (by decide +kernel)
