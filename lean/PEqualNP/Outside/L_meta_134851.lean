import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134851_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134851_aux

theorem PEqualNP.Outside.L_meta_134851 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1128729607653689480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134851_aux.witness (by decide +kernel)
