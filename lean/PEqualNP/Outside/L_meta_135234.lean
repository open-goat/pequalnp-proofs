import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135234_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135234_aux

theorem PEqualNP.Outside.L_meta_135234 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659529494404135680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135234_aux.witness (by decide +kernel)
