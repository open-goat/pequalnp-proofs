import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134801_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134801_aux

theorem PEqualNP.Outside.L_meta_134801 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297922111406081280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134801_aux.witness (by decide +kernel)
