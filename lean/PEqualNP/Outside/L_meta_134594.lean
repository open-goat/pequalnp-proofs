import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134594_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134594_aux

theorem PEqualNP.Outside.L_meta_134594 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957001707994279424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134594_aux.witness (by decide +kernel)
