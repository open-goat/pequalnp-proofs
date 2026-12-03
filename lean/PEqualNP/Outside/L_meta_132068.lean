import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132068_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132068_aux

theorem PEqualNP.Outside.L_meta_132068 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339274074763038719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132068_aux.witness (by decide +kernel)
