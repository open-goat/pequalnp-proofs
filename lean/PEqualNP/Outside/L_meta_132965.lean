import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132965_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132965_aux

theorem PEqualNP.Outside.L_meta_132965 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961071324991775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132965_aux.witness (by decide +kernel)
