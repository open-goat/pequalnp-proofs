import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134006_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [11, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134006_aux

theorem PEqualNP.Outside.L_meta_134006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8495044130016862368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134006_aux.witness (by decide +kernel)
