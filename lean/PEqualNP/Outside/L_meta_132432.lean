import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132432_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132432_aux

theorem PEqualNP.Outside.L_meta_132432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653254005306753020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132432_aux.witness (by decide +kernel)
