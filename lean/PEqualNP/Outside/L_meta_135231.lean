import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135231_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135231_aux

theorem PEqualNP.Outside.L_meta_135231 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71209856245217328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135231_aux.witness (by decide +kernel)
