import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134933_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134933_aux

theorem PEqualNP.Outside.L_meta_134933 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901266282447096832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134933_aux.witness (by decide +kernel)
