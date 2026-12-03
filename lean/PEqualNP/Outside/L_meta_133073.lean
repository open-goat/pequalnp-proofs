import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133073_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133073_aux

theorem PEqualNP.Outside.L_meta_133073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11869215925682503731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133073_aux.witness (by decide +kernel)
