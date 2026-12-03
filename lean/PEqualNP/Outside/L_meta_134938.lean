import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134938_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [11, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134938_aux

theorem PEqualNP.Outside.L_meta_134938 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18382514023203667120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134938_aux.witness (by decide +kernel)
