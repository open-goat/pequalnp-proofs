import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132469_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132469_aux

theorem PEqualNP.Outside.L_meta_132469 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19196880521805438 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132469_aux.witness (by decide +kernel)
