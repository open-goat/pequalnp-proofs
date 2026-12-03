import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133123_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133123_aux

theorem PEqualNP.Outside.L_meta_133123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14986302783101219378 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133123_aux.witness (by decide +kernel)
