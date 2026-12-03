import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132381_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132381_aux

theorem PEqualNP.Outside.L_meta_132381 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392676692948021189 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132381_aux.witness (by decide +kernel)
