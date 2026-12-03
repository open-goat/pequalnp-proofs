import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132467_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 7]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132467_aux

theorem PEqualNP.Outside.L_meta_132467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845557530556236366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132467_aux.witness (by decide +kernel)
