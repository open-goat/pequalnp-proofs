import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135202_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135202_aux

theorem PEqualNP.Outside.L_meta_135202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442503123357453551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135202_aux.witness (by decide +kernel)
