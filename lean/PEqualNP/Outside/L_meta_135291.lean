import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135291_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135291_aux

theorem PEqualNP.Outside.L_meta_135291 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974134236035831040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135291_aux.witness (by decide +kernel)
