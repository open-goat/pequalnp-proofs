import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135176_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135176_aux

theorem PEqualNP.Outside.L_meta_135176 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17287330706850613503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135176_aux.witness (by decide +kernel)
