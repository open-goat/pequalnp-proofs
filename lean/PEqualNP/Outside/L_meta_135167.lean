import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135167_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [17, 12]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135167_aux

theorem PEqualNP.Outside.L_meta_135167 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207142350799387386 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135167_aux.witness (by decide +kernel)
