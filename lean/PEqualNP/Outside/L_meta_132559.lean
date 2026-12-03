import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132559_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [11, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132559_aux

theorem PEqualNP.Outside.L_meta_132559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221482333181378288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132559_aux.witness (by decide +kernel)
