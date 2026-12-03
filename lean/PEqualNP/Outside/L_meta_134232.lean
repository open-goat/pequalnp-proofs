import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134232_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134232_aux

theorem PEqualNP.Outside.L_meta_134232 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8825587183157037248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134232_aux.witness (by decide +kernel)
