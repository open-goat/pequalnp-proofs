import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132433_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132433_aux

theorem PEqualNP.Outside.L_meta_132433 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17194931118384676799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132433_aux.witness (by decide +kernel)
