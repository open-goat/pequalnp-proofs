import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135623_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135623_aux

theorem PEqualNP.Outside.L_meta_135623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11565524771002515349 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135623_aux.witness (by decide +kernel)
