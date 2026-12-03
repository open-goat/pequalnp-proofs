import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132439_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132439_aux

theorem PEqualNP.Outside.L_meta_132439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12151837297947495552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132439_aux.witness (by decide +kernel)
