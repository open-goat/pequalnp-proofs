import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135510_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [13, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_135510_aux

theorem PEqualNP.Outside.L_meta_135510 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920371757257703445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135510_aux.witness (by decide +kernel)
