import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134616_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134616_aux

theorem PEqualNP.Outside.L_meta_134616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394370362030681834 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134616_aux.witness (by decide +kernel)
