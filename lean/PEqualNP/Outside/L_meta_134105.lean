import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134105_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134105_aux

theorem PEqualNP.Outside.L_meta_134105 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6659799569248878572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134105_aux.witness (by decide +kernel)
