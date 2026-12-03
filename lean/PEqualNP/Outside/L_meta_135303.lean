import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135303_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135303_aux

theorem PEqualNP.Outside.L_meta_135303 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838129933926797064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135303_aux.witness (by decide +kernel)
