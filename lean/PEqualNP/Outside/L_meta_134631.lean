import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134631_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [10, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134631_aux

theorem PEqualNP.Outside.L_meta_134631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18269128969480237311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134631_aux.witness (by decide +kernel)
