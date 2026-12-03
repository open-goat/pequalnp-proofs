import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132112_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132112_aux

theorem PEqualNP.Outside.L_meta_132112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212945383991257805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132112_aux.witness (by decide +kernel)
