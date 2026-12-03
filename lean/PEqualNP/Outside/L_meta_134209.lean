import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134209_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [15, 8]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134209_aux

theorem PEqualNP.Outside.L_meta_134209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14675827125894731607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134209_aux.witness (by decide +kernel)
