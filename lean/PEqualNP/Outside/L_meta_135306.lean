import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135306_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135306_aux

theorem PEqualNP.Outside.L_meta_135306 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6190901104158097600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135306_aux.witness (by decide +kernel)
