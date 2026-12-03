import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132500_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.and, [13, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132500_aux

theorem PEqualNP.Outside.L_meta_132500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373747496742354949 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132500_aux.witness (by decide +kernel)
