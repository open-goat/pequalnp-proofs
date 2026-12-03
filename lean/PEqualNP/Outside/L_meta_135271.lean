import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135271_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [13, 6]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135271_aux

theorem PEqualNP.Outside.L_meta_135271 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746714536529887236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135271_aux.witness (by decide +kernel)
