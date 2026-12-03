import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132114_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132114_aux

theorem PEqualNP.Outside.L_meta_132114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14614175292450209672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132114_aux.witness (by decide +kernel)
