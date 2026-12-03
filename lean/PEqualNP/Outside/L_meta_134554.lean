import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134554_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134554_aux

theorem PEqualNP.Outside.L_meta_134554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17053161463975881643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134554_aux.witness (by decide +kernel)
