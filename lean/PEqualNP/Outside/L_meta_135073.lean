import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135073_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135073_aux

theorem PEqualNP.Outside.L_meta_135073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374345643130343175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135073_aux.witness (by decide +kernel)
