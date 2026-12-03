import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134565_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [10, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134565_aux

theorem PEqualNP.Outside.L_meta_134565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15913693587374539535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134565_aux.witness (by decide +kernel)
