import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132380_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132380_aux

theorem PEqualNP.Outside.L_meta_132380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2373362846621748428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132380_aux.witness (by decide +kernel)
