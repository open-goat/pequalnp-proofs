import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134018_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134018_aux

theorem PEqualNP.Outside.L_meta_134018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433977099953237453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134018_aux.witness (by decide +kernel)
