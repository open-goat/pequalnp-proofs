import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135245_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135245_aux

theorem PEqualNP.Outside.L_meta_135245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427510021879603376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135245_aux.witness (by decide +kernel)
