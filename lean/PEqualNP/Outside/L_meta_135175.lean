import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135175_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135175_aux

theorem PEqualNP.Outside.L_meta_135175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229498682043048096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135175_aux.witness (by decide +kernel)
