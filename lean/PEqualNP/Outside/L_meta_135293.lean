import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135293_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [13, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_135293_aux

theorem PEqualNP.Outside.L_meta_135293 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4593883552930261738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135293_aux.witness (by decide +kernel)
