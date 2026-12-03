import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135325_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 2]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135325_aux

theorem PEqualNP.Outside.L_meta_135325 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339967577303540967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135325_aux.witness (by decide +kernel)
