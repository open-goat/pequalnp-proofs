import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134624_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134624_aux

theorem PEqualNP.Outside.L_meta_134624 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542123381131127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134624_aux.witness (by decide +kernel)
