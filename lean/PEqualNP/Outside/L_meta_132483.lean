import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132483_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132483_aux

theorem PEqualNP.Outside.L_meta_132483 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (230545594948669434 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132483_aux.witness (by decide +kernel)
