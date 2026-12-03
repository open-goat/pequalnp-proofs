import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134648_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134648_aux

theorem PEqualNP.Outside.L_meta_134648 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157652626083286766 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134648_aux.witness (by decide +kernel)
