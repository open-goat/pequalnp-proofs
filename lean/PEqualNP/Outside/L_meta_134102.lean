import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134102_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [13, 2]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134102_aux

theorem PEqualNP.Outside.L_meta_134102 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196671613631085114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134102_aux.witness (by decide +kernel)
