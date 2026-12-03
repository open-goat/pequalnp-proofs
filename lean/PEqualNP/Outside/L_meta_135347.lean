import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135347_aux

theorem PEqualNP.Outside.L_meta_135347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (375774827693406936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135347_aux.witness (by decide +kernel)
