import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134040_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134040_aux

theorem PEqualNP.Outside.L_meta_134040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301838526577979692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134040_aux.witness (by decide +kernel)
