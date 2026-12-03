import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135240_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [13, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135240_aux

theorem PEqualNP.Outside.L_meta_135240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12727242009197211808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135240_aux.witness (by decide +kernel)
