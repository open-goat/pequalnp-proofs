import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135110_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [17, 10]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135110_aux

theorem PEqualNP.Outside.L_meta_135110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16186148167863304396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135110_aux.witness (by decide +kernel)
