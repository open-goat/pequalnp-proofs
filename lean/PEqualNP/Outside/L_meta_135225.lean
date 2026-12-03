import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135225_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135225_aux

theorem PEqualNP.Outside.L_meta_135225 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13850680066800331298 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135225_aux.witness (by decide +kernel)
