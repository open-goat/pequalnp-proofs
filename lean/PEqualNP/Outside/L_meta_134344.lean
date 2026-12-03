import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134344_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134344_aux

theorem PEqualNP.Outside.L_meta_134344 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13905662094947822250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134344_aux.witness (by decide +kernel)
