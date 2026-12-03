import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132479_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.and, [16, 9]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132479_aux

theorem PEqualNP.Outside.L_meta_132479 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (713037579454592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132479_aux.witness (by decide +kernel)
