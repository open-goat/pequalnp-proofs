import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134428_aux

theorem PEqualNP.Outside.L_meta_134428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445711995764211760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134428_aux.witness (by decide +kernel)
