import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132399_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132399_aux

theorem PEqualNP.Outside.L_meta_132399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369629823691163903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132399_aux.witness (by decide +kernel)
