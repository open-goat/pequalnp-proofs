import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134012_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [14, 4]⟩,
    ⟨.and, [15, 7]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134012_aux

theorem PEqualNP.Outside.L_meta_134012 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13834791823627521228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134012_aux.witness (by decide +kernel)
