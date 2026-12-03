import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132408_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132408_aux

theorem PEqualNP.Outside.L_meta_132408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13975093031975616512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132408_aux.witness (by decide +kernel)
