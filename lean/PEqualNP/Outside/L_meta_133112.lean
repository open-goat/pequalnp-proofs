import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133112_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133112_aux

theorem PEqualNP.Outside.L_meta_133112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14761862793187207930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133112_aux.witness (by decide +kernel)
