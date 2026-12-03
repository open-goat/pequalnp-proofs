import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132052_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132052_aux

theorem PEqualNP.Outside.L_meta_132052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11651094887766547729 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132052_aux.witness (by decide +kernel)
