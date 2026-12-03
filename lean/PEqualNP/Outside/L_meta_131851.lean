import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131851_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131851_aux

theorem PEqualNP.Outside.L_meta_131851 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15985752059623261263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131851_aux.witness (by decide +kernel)
