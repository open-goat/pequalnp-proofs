import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134918_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134918_aux

theorem PEqualNP.Outside.L_meta_134918 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6157546729479211562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134918_aux.witness (by decide +kernel)
