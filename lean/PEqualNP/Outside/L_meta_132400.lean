import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132400_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [10, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132400_aux

theorem PEqualNP.Outside.L_meta_132400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223569070631985247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132400_aux.witness (by decide +kernel)
