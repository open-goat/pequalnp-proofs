import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132442_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132442_aux

theorem PEqualNP.Outside.L_meta_132442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3529757776860160746 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132442_aux.witness (by decide +kernel)
