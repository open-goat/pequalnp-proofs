import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 13]⟩,
    ⟨.and, [12, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134574_aux

theorem PEqualNP.Outside.L_meta_134574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369634004623688448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134574_aux.witness (by decide +kernel)
