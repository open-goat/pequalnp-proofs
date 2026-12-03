import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132498_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132498_aux

theorem PEqualNP.Outside.L_meta_132498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872211482554990540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132498_aux.witness (by decide +kernel)
