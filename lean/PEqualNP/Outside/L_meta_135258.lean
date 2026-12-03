import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135258_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.and, [11, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135258_aux

theorem PEqualNP.Outside.L_meta_135258 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249895440591388467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135258_aux.witness (by decide +kernel)
