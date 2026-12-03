import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135117_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135117_aux

theorem PEqualNP.Outside.L_meta_135117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617298735953869448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135117_aux.witness (by decide +kernel)
