import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134099_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134099_aux

theorem PEqualNP.Outside.L_meta_134099 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (76843844048619648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134099_aux.witness (by decide +kernel)
