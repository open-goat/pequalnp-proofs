import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135635_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135635_aux

theorem PEqualNP.Outside.L_meta_135635 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216775508493530591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135635_aux.witness (by decide +kernel)
