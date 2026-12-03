import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134031_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134031_aux

theorem PEqualNP.Outside.L_meta_134031 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17873063994784870897 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134031_aux.witness (by decide +kernel)
