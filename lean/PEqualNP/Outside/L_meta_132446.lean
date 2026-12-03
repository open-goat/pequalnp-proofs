import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132446_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132446_aux

theorem PEqualNP.Outside.L_meta_132446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3672809123307061248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132446_aux.witness (by decide +kernel)
