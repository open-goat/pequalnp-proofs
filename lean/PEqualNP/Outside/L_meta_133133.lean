import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133133_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133133_aux

theorem PEqualNP.Outside.L_meta_133133 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899595774428147 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133133_aux.witness (by decide +kernel)
