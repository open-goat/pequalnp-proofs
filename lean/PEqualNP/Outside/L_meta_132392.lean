import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132392_aux

theorem PEqualNP.Outside.L_meta_132392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320910632592085008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132392_aux.witness (by decide +kernel)
