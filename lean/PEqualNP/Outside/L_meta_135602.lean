import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135602_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 6]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135602_aux

theorem PEqualNP.Outside.L_meta_135602 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546603377245095373 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135602_aux.witness (by decide +kernel)
