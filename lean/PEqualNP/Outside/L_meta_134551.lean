import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134551_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134551_aux

theorem PEqualNP.Outside.L_meta_134551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8964428291019164808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134551_aux.witness (by decide +kernel)
