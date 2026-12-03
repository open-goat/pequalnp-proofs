import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133115_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133115_aux

theorem PEqualNP.Outside.L_meta_133115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (737458846936727586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133115_aux.witness (by decide +kernel)
