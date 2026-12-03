import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134641_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134641_aux

theorem PEqualNP.Outside.L_meta_134641 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642309288258248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134641_aux.witness (by decide +kernel)
