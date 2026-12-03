import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134051_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134051_aux

theorem PEqualNP.Outside.L_meta_134051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17329992657612381469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134051_aux.witness (by decide +kernel)
