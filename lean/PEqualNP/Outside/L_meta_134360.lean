import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134360_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134360_aux

theorem PEqualNP.Outside.L_meta_134360 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1297036692583149584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134360_aux.witness (by decide +kernel)
