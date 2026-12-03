import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132045_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132045_aux

theorem PEqualNP.Outside.L_meta_132045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16145947941516978715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132045_aux.witness (by decide +kernel)
