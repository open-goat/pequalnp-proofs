import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133132_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133132_aux

theorem PEqualNP.Outside.L_meta_133132 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18300565118062406403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133132_aux.witness (by decide +kernel)
