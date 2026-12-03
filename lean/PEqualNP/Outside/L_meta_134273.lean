import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134273_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134273_aux

theorem PEqualNP.Outside.L_meta_134273 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293312460741079554 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134273_aux.witness (by decide +kernel)
