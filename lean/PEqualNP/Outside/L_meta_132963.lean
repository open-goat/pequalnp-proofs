import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132963_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132963_aux

theorem PEqualNP.Outside.L_meta_132963 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374311181108423423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132963_aux.witness (by decide +kernel)
