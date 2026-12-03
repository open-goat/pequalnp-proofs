import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 3]⟩,
    ⟨.or, [13, 1]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132428_aux

theorem PEqualNP.Outside.L_meta_132428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18407599557081294663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132428_aux.witness (by decide +kernel)
