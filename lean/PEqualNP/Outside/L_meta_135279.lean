import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135279_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135279_aux

theorem PEqualNP.Outside.L_meta_135279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3057427790116438080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135279_aux.witness (by decide +kernel)
