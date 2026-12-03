import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135314_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135314_aux

theorem PEqualNP.Outside.L_meta_135314 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374349814331919637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135314_aux.witness (by decide +kernel)
