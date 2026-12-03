import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134861_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134861_aux

theorem PEqualNP.Outside.L_meta_134861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17649822997977637546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134861_aux.witness (by decide +kernel)
