import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135596_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135596_aux

theorem PEqualNP.Outside.L_meta_135596 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10196305139636174590 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135596_aux.witness (by decide +kernel)
