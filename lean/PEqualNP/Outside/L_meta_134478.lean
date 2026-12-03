import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134478_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134478_aux

theorem PEqualNP.Outside.L_meta_134478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71963589010762368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134478_aux.witness (by decide +kernel)
