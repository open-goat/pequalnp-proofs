import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133168_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133168_aux

theorem PEqualNP.Outside.L_meta_133168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573858715981120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133168_aux.witness (by decide +kernel)
