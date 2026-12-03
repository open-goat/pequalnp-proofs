import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134828_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134828_aux

theorem PEqualNP.Outside.L_meta_134828 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289360705601492258 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134828_aux.witness (by decide +kernel)
