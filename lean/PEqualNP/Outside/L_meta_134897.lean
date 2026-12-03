import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134897_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134897_aux

theorem PEqualNP.Outside.L_meta_134897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700013069967381845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134897_aux.witness (by decide +kernel)
