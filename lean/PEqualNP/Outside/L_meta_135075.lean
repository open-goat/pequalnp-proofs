import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135075_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [13, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135075_aux

theorem PEqualNP.Outside.L_meta_135075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6289276670684229824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135075_aux.witness (by decide +kernel)
