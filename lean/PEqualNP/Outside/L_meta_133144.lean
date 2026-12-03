import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133144_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133144_aux

theorem PEqualNP.Outside.L_meta_133144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996654666611885484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133144_aux.witness (by decide +kernel)
