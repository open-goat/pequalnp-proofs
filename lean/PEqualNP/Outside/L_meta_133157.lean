import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133157_aux

theorem PEqualNP.Outside.L_meta_133157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746839184522865250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133157_aux.witness (by decide +kernel)
