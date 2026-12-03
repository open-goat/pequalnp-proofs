import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134874_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134874_aux

theorem PEqualNP.Outside.L_meta_134874 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682066104873402127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134874_aux.witness (by decide +kernel)
