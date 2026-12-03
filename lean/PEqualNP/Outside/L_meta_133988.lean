import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133988_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133988_aux

theorem PEqualNP.Outside.L_meta_133988 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2515861730270706928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133988_aux.witness (by decide +kernel)
