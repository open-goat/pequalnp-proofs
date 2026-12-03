import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134799_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134799_aux

theorem PEqualNP.Outside.L_meta_134799 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014671415998951477 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134799_aux.witness (by decide +kernel)
