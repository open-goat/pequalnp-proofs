import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134212_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134212_aux

theorem PEqualNP.Outside.L_meta_134212 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379750903006490844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134212_aux.witness (by decide +kernel)
