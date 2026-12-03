import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134561_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134561_aux

theorem PEqualNP.Outside.L_meta_134561 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293594671565129218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134561_aux.witness (by decide +kernel)
