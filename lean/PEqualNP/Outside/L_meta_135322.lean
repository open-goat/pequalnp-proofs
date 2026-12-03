import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135322_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 10]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135322_aux

theorem PEqualNP.Outside.L_meta_135322 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757393049066816114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135322_aux.witness (by decide +kernel)
