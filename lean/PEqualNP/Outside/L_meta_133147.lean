import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133147_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [13, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133147_aux

theorem PEqualNP.Outside.L_meta_133147 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3974142619837442216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133147_aux.witness (by decide +kernel)
