import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135247_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135247_aux

theorem PEqualNP.Outside.L_meta_135247 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935640414646962312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135247_aux.witness (by decide +kernel)
