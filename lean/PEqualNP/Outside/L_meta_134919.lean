import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134919_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134919_aux

theorem PEqualNP.Outside.L_meta_134919 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3690606089158962862 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134919_aux.witness (by decide +kernel)
