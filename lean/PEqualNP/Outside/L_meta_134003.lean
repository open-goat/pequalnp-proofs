import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134003_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [14, 2]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [13, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134003_aux

theorem PEqualNP.Outside.L_meta_134003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432069591087119408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134003_aux.witness (by decide +kernel)
