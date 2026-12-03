import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132062_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132062_aux

theorem PEqualNP.Outside.L_meta_132062 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5677063067368749568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132062_aux.witness (by decide +kernel)
