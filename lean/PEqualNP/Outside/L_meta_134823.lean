import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134823_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134823_aux

theorem PEqualNP.Outside.L_meta_134823 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003950049643613 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134823_aux.witness (by decide +kernel)
