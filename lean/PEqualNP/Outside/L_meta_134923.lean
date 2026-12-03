import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134923_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134923_aux

theorem PEqualNP.Outside.L_meta_134923 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829514670473150462 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134923_aux.witness (by decide +kernel)
