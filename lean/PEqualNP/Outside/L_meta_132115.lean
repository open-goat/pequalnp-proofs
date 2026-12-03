import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132115_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [15, 12]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132115_aux

theorem PEqualNP.Outside.L_meta_132115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18080539262119448575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132115_aux.witness (by decide +kernel)
