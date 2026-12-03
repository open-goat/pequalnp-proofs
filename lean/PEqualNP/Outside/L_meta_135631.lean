import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135631_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135631_aux

theorem PEqualNP.Outside.L_meta_135631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1097945566732353536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135631_aux.witness (by decide +kernel)
