import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134598_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134598_aux

theorem PEqualNP.Outside.L_meta_134598 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67048218707423472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134598_aux.witness (by decide +kernel)
