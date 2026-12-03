import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134039_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134039_aux

theorem PEqualNP.Outside.L_meta_134039 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (143554414828585216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134039_aux.witness (by decide +kernel)
