import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132962_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132962_aux

theorem PEqualNP.Outside.L_meta_132962 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16914324428823425907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132962_aux.witness (by decide +kernel)
