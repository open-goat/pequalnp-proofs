import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135208_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135208_aux

theorem PEqualNP.Outside.L_meta_135208 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586026042617007923 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135208_aux.witness (by decide +kernel)
