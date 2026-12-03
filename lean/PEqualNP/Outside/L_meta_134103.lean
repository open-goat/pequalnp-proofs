import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134103_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134103_aux

theorem PEqualNP.Outside.L_meta_134103 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152739716891433096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134103_aux.witness (by decide +kernel)
