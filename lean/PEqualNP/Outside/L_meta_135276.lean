import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135276_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135276_aux

theorem PEqualNP.Outside.L_meta_135276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908714040159092157 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135276_aux.witness (by decide +kernel)
