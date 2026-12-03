import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135511_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135511_aux

theorem PEqualNP.Outside.L_meta_135511 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987461877519769519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135511_aux.witness (by decide +kernel)
