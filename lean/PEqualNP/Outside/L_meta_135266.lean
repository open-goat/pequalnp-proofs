import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135266_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.and, [14, 2]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135266_aux

theorem PEqualNP.Outside.L_meta_135266 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216137555781414992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135266_aux.witness (by decide +kernel)
