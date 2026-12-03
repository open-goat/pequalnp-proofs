import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135515_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135515_aux

theorem PEqualNP.Outside.L_meta_135515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12158311621956931343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135515_aux.witness (by decide +kernel)
