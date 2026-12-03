import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133102_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [16, 10]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133102_aux

theorem PEqualNP.Outside.L_meta_133102 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17627181300622784375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133102_aux.witness (by decide +kernel)
