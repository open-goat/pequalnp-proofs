import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132461_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.and, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132461_aux

theorem PEqualNP.Outside.L_meta_132461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557414417347915844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132461_aux.witness (by decide +kernel)
