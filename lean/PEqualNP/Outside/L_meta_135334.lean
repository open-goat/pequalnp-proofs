import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135334_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135334_aux

theorem PEqualNP.Outside.L_meta_135334 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14906011315611689200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135334_aux.witness (by decide +kernel)
