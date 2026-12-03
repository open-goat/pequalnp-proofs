import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134882_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134882_aux

theorem PEqualNP.Outside.L_meta_134882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11592441732077213013 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134882_aux.witness (by decide +kernel)
