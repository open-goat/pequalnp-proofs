import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134460_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134460_aux

theorem PEqualNP.Outside.L_meta_134460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738539468634263301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134460_aux.witness (by decide +kernel)
