import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132440_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [15, 1]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132440_aux

theorem PEqualNP.Outside.L_meta_132440 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (379428543572278508 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132440_aux.witness (by decide +kernel)
