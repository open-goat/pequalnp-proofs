import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135315_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135315_aux

theorem PEqualNP.Outside.L_meta_135315 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867530172485992450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135315_aux.witness (by decide +kernel)
