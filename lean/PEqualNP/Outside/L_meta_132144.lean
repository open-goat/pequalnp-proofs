import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132144_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.or, [12, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132144_aux

theorem PEqualNP.Outside.L_meta_132144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406471595270138980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132144_aux.witness (by decide +kernel)
