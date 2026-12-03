import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134595_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [14, 6]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 12]⟩,
    ⟨.or, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134595_aux

theorem PEqualNP.Outside.L_meta_134595 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14722495192241983472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134595_aux.witness (by decide +kernel)
