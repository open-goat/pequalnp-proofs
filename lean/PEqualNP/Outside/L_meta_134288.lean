import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134288_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134288_aux

theorem PEqualNP.Outside.L_meta_134288 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13905638180486004543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134288_aux.witness (by decide +kernel)
