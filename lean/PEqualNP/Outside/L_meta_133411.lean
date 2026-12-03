import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133411_aux

theorem PEqualNP.Outside.L_meta_133411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12261753673666723882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133411_aux.witness (by decide +kernel)
