import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132205_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132205_aux

theorem PEqualNP.Outside.L_meta_132205 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095232547564006058 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132205_aux.witness (by decide +kernel)
