import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132438_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [6, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132438_aux

theorem PEqualNP.Outside.L_meta_132438 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14846959131152080213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132438_aux.witness (by decide +kernel)
