import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133086_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 12]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133086_aux

theorem PEqualNP.Outside.L_meta_133086 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336631717090372 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133086_aux.witness (by decide +kernel)
