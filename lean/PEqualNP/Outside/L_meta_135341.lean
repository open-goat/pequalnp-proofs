import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135341_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135341_aux

theorem PEqualNP.Outside.L_meta_135341 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3742586949321381632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135341_aux.witness (by decide +kernel)
