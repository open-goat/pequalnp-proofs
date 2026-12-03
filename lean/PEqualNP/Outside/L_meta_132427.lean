import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132427_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132427_aux

theorem PEqualNP.Outside.L_meta_132427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3332432827873442304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132427_aux.witness (by decide +kernel)
