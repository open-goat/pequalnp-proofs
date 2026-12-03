import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134912_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 10]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134912_aux

theorem PEqualNP.Outside.L_meta_134912 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192718869942039552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134912_aux.witness (by decide +kernel)
