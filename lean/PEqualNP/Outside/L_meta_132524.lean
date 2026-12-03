import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132524_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132524_aux

theorem PEqualNP.Outside.L_meta_132524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189034468481309 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132524_aux.witness (by decide +kernel)
