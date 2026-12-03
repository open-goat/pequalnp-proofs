import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132491_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [12, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132491_aux

theorem PEqualNP.Outside.L_meta_132491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15132025113402851498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132491_aux.witness (by decide +kernel)
