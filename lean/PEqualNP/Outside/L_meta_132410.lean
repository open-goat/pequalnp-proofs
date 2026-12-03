import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132410_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132410_aux

theorem PEqualNP.Outside.L_meta_132410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16933309420935356576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132410_aux.witness (by decide +kernel)
