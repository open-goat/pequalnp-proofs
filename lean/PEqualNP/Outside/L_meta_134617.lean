import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134617_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 3]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [8, 16]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134617_aux

theorem PEqualNP.Outside.L_meta_134617 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15099111164363149587 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134617_aux.witness (by decide +kernel)
