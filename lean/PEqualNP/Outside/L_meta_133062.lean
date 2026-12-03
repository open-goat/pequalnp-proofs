import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133062_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 11]⟩,
    ⟨.or, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133062_aux

theorem PEqualNP.Outside.L_meta_133062 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444591612190849752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133062_aux.witness (by decide +kernel)
