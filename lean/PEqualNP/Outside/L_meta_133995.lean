import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133995_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133995_aux

theorem PEqualNP.Outside.L_meta_133995 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996748479569297664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133995_aux.witness (by decide +kernel)
