import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133040_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133040_aux

theorem PEqualNP.Outside.L_meta_133040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505391414743955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133040_aux.witness (by decide +kernel)
