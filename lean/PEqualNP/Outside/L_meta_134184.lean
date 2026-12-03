import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134184_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134184_aux

theorem PEqualNP.Outside.L_meta_134184 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872268319225815200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134184_aux.witness (by decide +kernel)
