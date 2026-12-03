import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135118_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [14, 1]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135118_aux

theorem PEqualNP.Outside.L_meta_135118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6347925160438856908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135118_aux.witness (by decide +kernel)
