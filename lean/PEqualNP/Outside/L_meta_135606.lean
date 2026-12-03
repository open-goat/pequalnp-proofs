import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135606_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135606_aux

theorem PEqualNP.Outside.L_meta_135606 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229630835441510595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135606_aux.witness (by decide +kernel)
