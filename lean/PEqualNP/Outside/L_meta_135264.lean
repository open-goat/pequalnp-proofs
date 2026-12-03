import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135264_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [6, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135264_aux

theorem PEqualNP.Outside.L_meta_135264 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18381723148872118480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135264_aux.witness (by decide +kernel)
