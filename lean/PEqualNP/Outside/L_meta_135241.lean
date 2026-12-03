import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135241_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135241_aux

theorem PEqualNP.Outside.L_meta_135241 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16520506358320333570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135241_aux.witness (by decide +kernel)
