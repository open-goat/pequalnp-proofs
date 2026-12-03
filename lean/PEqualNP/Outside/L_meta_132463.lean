import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132463_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132463_aux

theorem PEqualNP.Outside.L_meta_132463 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6339946395579450248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132463_aux.witness (by decide +kernel)
