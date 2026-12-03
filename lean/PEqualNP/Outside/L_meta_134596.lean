import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134596_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134596_aux

theorem PEqualNP.Outside.L_meta_134596 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302888670757167109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134596_aux.witness (by decide +kernel)
