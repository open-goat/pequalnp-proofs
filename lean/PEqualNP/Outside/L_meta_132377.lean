import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132377_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132377_aux

theorem PEqualNP.Outside.L_meta_132377 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699992544352373506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132377_aux.witness (by decide +kernel)
