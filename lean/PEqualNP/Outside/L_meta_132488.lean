import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132488_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132488_aux

theorem PEqualNP.Outside.L_meta_132488 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085041030614386807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132488_aux.witness (by decide +kernel)
