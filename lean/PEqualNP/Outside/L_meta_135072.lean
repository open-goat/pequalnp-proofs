import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135072_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [15, 8]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.or, [10, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135072_aux

theorem PEqualNP.Outside.L_meta_135072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57597782133612704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135072_aux.witness (by decide +kernel)
