import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132560_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132560_aux

theorem PEqualNP.Outside.L_meta_132560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16126368822865387359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132560_aux.witness (by decide +kernel)
