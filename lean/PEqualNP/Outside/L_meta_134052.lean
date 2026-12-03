import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134052_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [15, 8]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134052_aux

theorem PEqualNP.Outside.L_meta_134052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6331876220100201600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134052_aux.witness (by decide +kernel)
