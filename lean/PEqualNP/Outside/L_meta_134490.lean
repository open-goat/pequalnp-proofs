import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134490_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134490_aux

theorem PEqualNP.Outside.L_meta_134490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12322881399643436887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134490_aux.witness (by decide +kernel)
