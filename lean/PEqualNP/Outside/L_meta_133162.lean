import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133162_aux

theorem PEqualNP.Outside.L_meta_133162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973061017008406456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133162_aux.witness (by decide +kernel)
