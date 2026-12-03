import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134836_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 9]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134836_aux

theorem PEqualNP.Outside.L_meta_134836 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727169525805221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134836_aux.witness (by decide +kernel)
