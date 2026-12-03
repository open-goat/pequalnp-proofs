import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132525_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132525_aux

theorem PEqualNP.Outside.L_meta_132525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506092379858971340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132525_aux.witness (by decide +kernel)
