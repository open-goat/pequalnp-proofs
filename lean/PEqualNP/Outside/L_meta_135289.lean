import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135289_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135289_aux

theorem PEqualNP.Outside.L_meta_135289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578660968922281814 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135289_aux.witness (by decide +kernel)
