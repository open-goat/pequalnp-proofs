import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133143_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133143_aux

theorem PEqualNP.Outside.L_meta_133143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699969110977399039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133143_aux.witness (by decide +kernel)
