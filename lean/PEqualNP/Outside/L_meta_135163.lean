import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135163_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135163_aux

theorem PEqualNP.Outside.L_meta_135163 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17618350576968463735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135163_aux.witness (by decide +kernel)
