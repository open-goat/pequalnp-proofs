import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135601_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [8, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135601_aux

theorem PEqualNP.Outside.L_meta_135601 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446548833089375854 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135601_aux.witness (by decide +kernel)
