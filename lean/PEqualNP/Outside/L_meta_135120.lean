import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135120_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [16, 10]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135120_aux

theorem PEqualNP.Outside.L_meta_135120 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370742476970782735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135120_aux.witness (by decide +kernel)
