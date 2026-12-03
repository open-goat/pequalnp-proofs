import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134593_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134593_aux

theorem PEqualNP.Outside.L_meta_134593 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152710190789802752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134593_aux.witness (by decide +kernel)
