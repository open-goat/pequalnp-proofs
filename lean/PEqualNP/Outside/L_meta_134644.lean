import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134644_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [3, 15]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134644_aux

theorem PEqualNP.Outside.L_meta_134644 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12306103367561707468 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134644_aux.witness (by decide +kernel)
