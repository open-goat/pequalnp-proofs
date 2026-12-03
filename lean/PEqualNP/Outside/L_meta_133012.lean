import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133012_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [10, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133012_aux

theorem PEqualNP.Outside.L_meta_133012 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12611767591745484229 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133012_aux.witness (by decide +kernel)
