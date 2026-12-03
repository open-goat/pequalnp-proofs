import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134546_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134546_aux

theorem PEqualNP.Outside.L_meta_134546 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (576734462972460002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134546_aux.witness (by decide +kernel)
