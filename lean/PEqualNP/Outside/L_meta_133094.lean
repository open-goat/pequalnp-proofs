import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133094_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133094_aux

theorem PEqualNP.Outside.L_meta_133094 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1137949223832715002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133094_aux.witness (by decide +kernel)
