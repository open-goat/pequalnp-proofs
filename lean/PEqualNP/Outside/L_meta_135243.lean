import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135243_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [14, 2]⟩,
    ⟨.and, [16, 4]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135243_aux

theorem PEqualNP.Outside.L_meta_135243 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4528420590609533064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135243_aux.witness (by decide +kernel)
