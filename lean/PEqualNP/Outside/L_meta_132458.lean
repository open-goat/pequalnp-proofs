import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132458_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132458_aux

theorem PEqualNP.Outside.L_meta_132458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432758693810032730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132458_aux.witness (by decide +kernel)
