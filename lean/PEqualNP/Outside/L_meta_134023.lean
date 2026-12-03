import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134023_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.or, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134023_aux

theorem PEqualNP.Outside.L_meta_134023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18028184392432667884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134023_aux.witness (by decide +kernel)
