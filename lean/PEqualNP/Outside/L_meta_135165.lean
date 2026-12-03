import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135165_aux

theorem PEqualNP.Outside.L_meta_135165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5769668282733883392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135165_aux.witness (by decide +kernel)
