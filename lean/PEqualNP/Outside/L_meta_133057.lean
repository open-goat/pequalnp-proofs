import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133057_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133057_aux

theorem PEqualNP.Outside.L_meta_133057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69182097125132480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133057_aux.witness (by decide +kernel)
