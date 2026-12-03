import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134104_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134104_aux

theorem PEqualNP.Outside.L_meta_134104 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9841960300361059468 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134104_aux.witness (by decide +kernel)
