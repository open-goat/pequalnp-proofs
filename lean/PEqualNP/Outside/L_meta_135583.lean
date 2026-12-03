import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135583_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135583_aux

theorem PEqualNP.Outside.L_meta_135583 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15960907167016616707 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135583_aux.witness (by decide +kernel)
