import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132418_aux

theorem PEqualNP.Outside.L_meta_132418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2016235748619590400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132418_aux.witness (by decide +kernel)
