import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132462_aux

theorem PEqualNP.Outside.L_meta_132462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14423340939281891391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132462_aux.witness (by decide +kernel)
