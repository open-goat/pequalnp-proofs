import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132478_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132478_aux

theorem PEqualNP.Outside.L_meta_132478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3037724300655751264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132478_aux.witness (by decide +kernel)
