import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132406_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132406_aux

theorem PEqualNP.Outside.L_meta_132406 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11601271534700067488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132406_aux.witness (by decide +kernel)
