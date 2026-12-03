import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134002_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134002_aux

theorem PEqualNP.Outside.L_meta_134002 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916167525451484288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134002_aux.witness (by decide +kernel)
