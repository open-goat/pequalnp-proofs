import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133027_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133027_aux

theorem PEqualNP.Outside.L_meta_133027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746975829142931978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133027_aux.witness (by decide +kernel)
