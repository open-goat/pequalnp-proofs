import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133013_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [15, 11]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_133013_aux

theorem PEqualNP.Outside.L_meta_133013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (21447607667424892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133013_aux.witness (by decide +kernel)
